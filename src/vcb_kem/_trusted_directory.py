from __future__ import annotations

import ctypes
from ctypes import wintypes
import errno
import os
from pathlib import Path
import stat
import struct
import sys


class TrustedDirectoryError(RuntimeError):
    pass


class UnsupportedPlatformError(TrustedDirectoryError):
    pass


def _absolute(path: str | os.PathLike[str]) -> Path:
    return Path(os.path.abspath(os.fspath(path)))


def create_trusted_directory(path: str | os.PathLike[str]) -> Path:
    """Create one isolated directory below an existing, verified parent chain."""
    if os.name == "nt":
        return _windows_create(_absolute(path))
    if os.name == "posix" and (sys.platform.startswith("linux") or sys.platform == "darwin"):
        return _posix_create(_absolute(path))
    raise UnsupportedPlatformError(
        f"trusted directories are unsupported on {os.name}/{sys.platform}"
    )


def verify_trusted_directory(path: str | os.PathLike[str]) -> Path:
    """Verify an isolated directory and every component of its absolute path."""
    if os.name == "nt":
        return _windows_verify(_absolute(path))
    if os.name == "posix" and (sys.platform.startswith("linux") or sys.platform == "darwin"):
        return _posix_verify(_absolute(path), isolated_leaf=True)
    raise UnsupportedPlatformError(
        f"trusted directories are unsupported on {os.name}/{sys.platform}"
    )


def verify_trusted_file(path: str | os.PathLike[str]) -> Path:
    """Verify a single-link regular file below an isolated trusted directory."""
    if os.name == "nt":
        return _windows_verify_file(_absolute(path))
    if os.name == "posix" and (sys.platform.startswith("linux") or sys.platform == "darwin"):
        return _posix_verify_file(_absolute(path))
    raise UnsupportedPlatformError(
        f"trusted files are unsupported on {os.name}/{sys.platform}"
    )


def _darwin_acl(descriptor: int, path: Path) -> None:
    """Check the same open object as fstat. Reject all extended allow entries."""
    if sys.platform != "darwin":
        return
    try:
        lib = ctypes.CDLL("/usr/lib/libSystem.B.dylib", use_errno=True)
        lib.acl_get_fd.argtypes = [ctypes.c_int]
        lib.acl_get_fd.restype = ctypes.c_void_p
        lib.acl_free.argtypes = [ctypes.c_void_p]
        lib.acl_get_entry.argtypes = [ctypes.c_void_p, ctypes.c_int, ctypes.POINTER(ctypes.c_void_p)]
        lib.acl_get_tag_type.argtypes = [ctypes.c_void_p, ctypes.POINTER(ctypes.c_int)]
        lib.acl_valid.argtypes = [ctypes.c_void_p]
    except (AttributeError, OSError) as error:
        raise UnsupportedPlatformError("Darwin ACL verification unavailable") from error
    ctypes.set_errno(0)
    acl = lib.acl_get_fd(descriptor)
    if not acl:
        if ctypes.get_errno() == errno.ENOENT:  # FILESEC_ACL not present on the open object
            return
        raise TrustedDirectoryError(f"cannot inspect Darwin ACL: {path}")
    try:
        if lib.acl_valid(acl) != 0:
            raise TrustedDirectoryError(f"invalid Darwin ACL: {path}")
        entry = ctypes.c_void_p()
        tag = ctypes.c_int()
        cursor = 0  # ACL_FIRST_ENTRY
        while True:
            ctypes.set_errno(0)
            status = lib.acl_get_entry(acl, cursor, ctypes.byref(entry))
            if status == -1 and ctypes.get_errno() == errno.EINVAL:
                return  # end of the previously validated ACL on Darwin
            if status != 0 or not entry or lib.acl_get_tag_type(entry, ctypes.byref(tag)) != 0:
                raise TrustedDirectoryError(f"cannot read Darwin ACL entry: {path}")
            if tag.value != 2:  # ACL_EXTENDED_DENY
                raise TrustedDirectoryError(f"unexpected Darwin ACL grant: {path}")
            cursor = -1  # ACL_NEXT_ENTRY
    finally:
        lib.acl_free(acl)


def _posix_verify(path: Path, *, isolated_leaf: bool) -> Path:
    if not hasattr(os, "O_NOFOLLOW") or not hasattr(os, "O_DIRECTORY"):
        raise UnsupportedPlatformError("this POSIX platform cannot reject directory symlinks")
    flags = os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW
    flags |= getattr(os, "O_CLOEXEC", 0)
    current_uid = os.geteuid()
    components = path.parts[1:]
    descriptor: int | None = None
    try:
        try:
            descriptor = os.open(os.sep, flags)
        except OSError as error:
            raise TrustedDirectoryError("cannot open filesystem root without following links") from error
        _darwin_acl(descriptor, Path(path.anchor))
        _check_posix_directory(
            os.fstat(descriptor),
            Path(path.anchor),
            current_uid=current_uid,
            leaf=isolated_leaf and not components,
        )
        for index, name in enumerate(components):
            target = Path(*path.parts[: index + 2])
            try:
                next_descriptor = os.open(name, flags, dir_fd=descriptor)
            except OSError as error:
                raise TrustedDirectoryError(
                    f"cannot open directory without following links: {target}"
                ) from error
            os.close(descriptor)
            descriptor = next_descriptor
            _darwin_acl(descriptor, target)
            _check_posix_directory(
                os.fstat(descriptor),
                target,
                current_uid=current_uid,
                leaf=isolated_leaf and index == len(components) - 1,
            )
        return path
    finally:
        if descriptor is not None:
            os.close(descriptor)


def _check_posix_directory(
    info: os.stat_result, path: Path, *, current_uid: int, leaf: bool
) -> None:
    if not stat.S_ISDIR(info.st_mode):
        raise TrustedDirectoryError(f"not a directory: {path}")
    allowed_owners = {current_uid} if leaf else {current_uid, 0}
    if info.st_uid not in allowed_owners:
        raise TrustedDirectoryError(f"unexpected directory owner: {path}")
    mode = stat.S_IMODE(info.st_mode)
    if leaf:
        if mode & 0o077:
            raise TrustedDirectoryError(f"isolated directory grants group/other access: {path}")
        if mode & (stat.S_IRUSR | stat.S_IXUSR) != (stat.S_IRUSR | stat.S_IXUSR):
            raise TrustedDirectoryError(f"trusted directory is not readable/searchable: {path}")
    elif mode & (stat.S_IWGRP | stat.S_IWOTH) and not mode & stat.S_ISVTX:
        raise TrustedDirectoryError(f"untrusted users can replace path components: {path}")


def _posix_create(path: Path) -> Path:
    if path == path.parent:
        raise TrustedDirectoryError("a filesystem root cannot be an isolated directory")
    _posix_verify(path.parent, isolated_leaf=False)
    try:
        os.mkdir(path, 0o700)
    except OSError as error:
        raise TrustedDirectoryError(f"cannot create trusted directory: {path}") from error
    flags = os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW
    flags |= getattr(os, "O_CLOEXEC", 0)
    try:
        descriptor = os.open(path, flags)
        try:
            os.fchmod(descriptor, 0o700)
        finally:
            os.close(descriptor)
    except OSError as error:
        raise TrustedDirectoryError(f"cannot protect trusted directory: {path}") from error
    return _posix_verify(path, isolated_leaf=True)


def _check_posix_file(info: os.stat_result, path: Path, *, current_uid: int) -> None:
    if not stat.S_ISREG(info.st_mode):
        raise TrustedDirectoryError(f"not a regular file: {path}")
    if info.st_nlink != 1:
        raise TrustedDirectoryError(f"trusted file must have exactly one link: {path}")
    if info.st_uid != current_uid:
        raise TrustedDirectoryError(f"unexpected file owner: {path}")
    if stat.S_IMODE(info.st_mode) & (stat.S_IWGRP | stat.S_IWOTH):
        raise TrustedDirectoryError(f"untrusted users can modify trusted file: {path}")


def _posix_verify_file(path: Path) -> Path:
    _posix_verify(path.parent, isolated_leaf=True)
    flags = os.O_RDONLY | os.O_NOFOLLOW
    flags |= getattr(os, "O_CLOEXEC", 0) | getattr(os, "O_NONBLOCK", 0)
    try:
        descriptor = os.open(path, flags)
    except OSError as error:
        raise TrustedDirectoryError(f"cannot open trusted file without following links: {path}") from error
    try:
        _darwin_acl(descriptor, path)
        _check_posix_file(os.fstat(descriptor), path, current_uid=os.geteuid())
    finally:
        os.close(descriptor)
    return path


_ULONG_PTR = ctypes.c_size_t


class _SID_AND_ATTRIBUTES(ctypes.Structure):
    _fields_ = [("Sid", ctypes.c_void_p), ("Attributes", wintypes.DWORD)]


class _ACL_SIZE_INFORMATION(ctypes.Structure):
    _fields_ = [
        ("AceCount", wintypes.DWORD),
        ("AclBytesInUse", wintypes.DWORD),
        ("AclBytesFree", wintypes.DWORD),
    ]


class _BY_HANDLE_FILE_INFORMATION(ctypes.Structure):
    _fields_ = [
        ("FileAttributes", wintypes.DWORD),
        ("CreationTime", wintypes.FILETIME),
        ("LastAccessTime", wintypes.FILETIME),
        ("LastWriteTime", wintypes.FILETIME),
        ("VolumeSerialNumber", wintypes.DWORD),
        ("FileSizeHigh", wintypes.DWORD),
        ("FileSizeLow", wintypes.DWORD),
        ("NumberOfLinks", wintypes.DWORD),
        ("FileIndexHigh", wintypes.DWORD),
        ("FileIndexLow", wintypes.DWORD),
    ]


class _SECURITY_ATTRIBUTES(ctypes.Structure):
    _fields_ = [
        ("Length", wintypes.DWORD),
        ("SecurityDescriptor", ctypes.c_void_p),
        ("InheritHandle", wintypes.BOOL),
    ]


def _winapi(library, name: str, result, *arguments):
    function = getattr(library, name)
    function.restype = result
    function.argtypes = list(arguments)
    return function


class _WindowsSecurity:
    OWNER_SECURITY_INFORMATION = 0x0001
    DACL_SECURITY_INFORMATION = 0x0004
    SE_FILE_OBJECT = 1
    SE_DACL_PRESENT = 0x0004
    SE_DACL_PROTECTED = 0x1000
    TOKEN_QUERY = 0x0008
    TOKEN_USER = 1
    ERROR_INSUFFICIENT_BUFFER = 122
    READ_CONTROL = 0x00020000
    FILE_SHARE_READ = 0x0001
    FILE_SHARE_WRITE = 0x0002
    FILE_SHARE_DELETE = 0x0004
    OPEN_EXISTING = 3
    FILE_FLAG_BACKUP_SEMANTICS = 0x02000000
    FILE_FLAG_OPEN_REPARSE_POINT = 0x00200000
    FILE_ATTRIBUTE_DEVICE = 0x40
    FILE_ATTRIBUTE_DIRECTORY = 0x10
    FILE_ATTRIBUTE_REPARSE_POINT = 0x400
    FILE_TYPE_DISK = 1
    DRIVE_FIXED = 3
    ACL_SIZE_INFORMATION = 2
    ACCESS_ALLOWED_ACE_TYPE = 0
    ACCESS_DENIED_ACE_TYPE = 1
    INHERIT_ONLY_ACE = 0x08
    INHERITED_ACE = 0x10
    FILE_ADD_FILE = 0x0002
    FILE_ADD_SUBDIRECTORY = 0x0004
    FILE_WRITE_EA = 0x0010
    FILE_DELETE_CHILD = 0x0040
    FILE_WRITE_ATTRIBUTES = 0x0100
    DELETE = 0x00010000
    WRITE_DAC = 0x00040000
    WRITE_OWNER = 0x00080000
    GENERIC_ALL = 0x10000000
    GENERIC_WRITE = 0x40000000
    LEAF_WRITE_MASK = (
        FILE_ADD_FILE
        | FILE_ADD_SUBDIRECTORY
        | FILE_WRITE_EA
        | FILE_DELETE_CHILD
        | FILE_WRITE_ATTRIBUTES
        | DELETE
        | WRITE_DAC
        | WRITE_OWNER
        | GENERIC_ALL
        | GENERIC_WRITE
    )
    PARENT_REPLACE_MASK = LEAF_WRITE_MASK & ~(FILE_ADD_FILE | FILE_ADD_SUBDIRECTORY)

    def __init__(self):
        try:
            self.advapi = ctypes.WinDLL("advapi32", use_last_error=True)
            self.kernel = ctypes.WinDLL("kernel32", use_last_error=True)
        except (AttributeError, OSError) as error:
            raise UnsupportedPlatformError("Windows security APIs are unavailable") from error
        pointer = ctypes.c_void_p
        dword = wintypes.DWORD
        handle = wintypes.HANDLE
        self.open_process_token = _winapi(
            self.advapi, "OpenProcessToken", wintypes.BOOL, handle, dword, ctypes.POINTER(handle)
        )
        self.get_token_information = _winapi(
            self.advapi,
            "GetTokenInformation",
            wintypes.BOOL,
            handle,
            dword,
            pointer,
            dword,
            ctypes.POINTER(dword),
        )
        self.create_file = _winapi(
            self.kernel,
            "CreateFileW",
            handle,
            wintypes.LPCWSTR,
            dword,
            dword,
            pointer,
            dword,
            dword,
            handle,
        )
        self.close_handle = _winapi(self.kernel, "CloseHandle", wintypes.BOOL, handle)
        self.get_file_type = _winapi(self.kernel, "GetFileType", dword, handle)
        self.get_file_information = _winapi(
            self.kernel,
            "GetFileInformationByHandle",
            wintypes.BOOL,
            handle,
            ctypes.POINTER(_BY_HANDLE_FILE_INFORMATION),
        )
        self.get_final_path = _winapi(
            self.kernel,
            "GetFinalPathNameByHandleW",
            dword,
            handle,
            wintypes.LPWSTR,
            dword,
            dword,
        )
        self.get_drive_type = _winapi(self.kernel, "GetDriveTypeW", wintypes.UINT, wintypes.LPCWSTR)
        self.get_security_info = _winapi(
            self.advapi,
            "GetSecurityInfo",
            dword,
            handle,
            dword,
            dword,
            ctypes.POINTER(pointer),
            ctypes.POINTER(pointer),
            ctypes.POINTER(pointer),
            ctypes.POINTER(pointer),
            ctypes.POINTER(pointer),
        )
        self.get_security_descriptor_control = _winapi(
            self.advapi,
            "GetSecurityDescriptorControl",
            wintypes.BOOL,
            pointer,
            ctypes.POINTER(wintypes.WORD),
            ctypes.POINTER(dword),
        )
        self.get_acl_information = _winapi(
            self.advapi,
            "GetAclInformation",
            wintypes.BOOL,
            pointer,
            pointer,
            dword,
            dword,
        )
        self.get_ace = _winapi(
            self.advapi, "GetAce", wintypes.BOOL, pointer, dword, ctypes.POINTER(pointer)
        )
        self.get_length_sid = _winapi(self.advapi, "GetLengthSid", dword, pointer)
        self.is_valid_sid = _winapi(self.advapi, "IsValidSid", wintypes.BOOL, pointer)
        self.convert_sid_to_string = _winapi(
            self.advapi,
            "ConvertSidToStringSidW",
            wintypes.BOOL,
            pointer,
            ctypes.POINTER(wintypes.LPWSTR),
        )
        self.convert_string_to_sid = _winapi(
            self.advapi,
            "ConvertStringSidToSidW",
            wintypes.BOOL,
            wintypes.LPCWSTR,
            ctypes.POINTER(pointer),
        )
        self.convert_sddl = _winapi(
            self.advapi,
            "ConvertStringSecurityDescriptorToSecurityDescriptorW",
            wintypes.BOOL,
            wintypes.LPCWSTR,
            dword,
            ctypes.POINTER(pointer),
            ctypes.POINTER(_ULONG_PTR),
        )
        self.create_directory = _winapi(
            self.kernel,
            "CreateDirectoryW",
            wintypes.BOOL,
            wintypes.LPCWSTR,
            ctypes.POINTER(_SECURITY_ATTRIBUTES),
        )
        self.local_free = _winapi(self.kernel, "LocalFree", pointer, pointer)
        self.get_current_process = _winapi(self.kernel, "GetCurrentProcess", handle)
        self.current_user = self._current_user()
        system = self._sid_from_string("S-1-5-18")
        administrators = self._sid_from_string("S-1-5-32-544")
        trusted_installer = self._sid_from_string(
            "S-1-5-80-956008885-3418522649-1831038044-1853292631-2271478464"
        )
        owner_rights = self._sid_from_string("S-1-3-4")
        self.trusted_owners = {system, administrators, trusted_installer}
        self.privileged = self.trusted_owners | {owner_rights}
        self.isolated_principals = {self.current_user, system, administrators, owner_rights}

    def _error(self, operation: str, path: Path | None = None, code: int | None = None):
        if code is None:
            code = ctypes.get_last_error()
        error = ctypes.WinError(code)
        detail = f"{operation} failed"
        if path is not None:
            detail += f": {path}"
        return TrustedDirectoryError(detail, error)

    def _current_user(self) -> bytes:
        token = wintypes.HANDLE()
        if not self.open_process_token(self.get_current_process(), self.TOKEN_QUERY, ctypes.byref(token)):
            raise self._error("OpenProcessToken")
        try:
            length = wintypes.DWORD()
            self.get_token_information(token, self.TOKEN_USER, None, 0, ctypes.byref(length))
            if ctypes.get_last_error() != self.ERROR_INSUFFICIENT_BUFFER:
                raise self._error("GetTokenInformation")
            buffer = ctypes.create_string_buffer(length.value)
            if not self.get_token_information(
                token, self.TOKEN_USER, buffer, length, ctypes.byref(length)
            ):
                raise self._error("GetTokenInformation")
            sid = ctypes.cast(buffer, ctypes.POINTER(_SID_AND_ATTRIBUTES)).contents.Sid
            return self._sid_bytes(sid)
        finally:
            self.close_handle(token)

    def _sid_bytes(self, sid) -> bytes:
        if not sid or not self.is_valid_sid(sid):
            raise TrustedDirectoryError("Windows returned an invalid SID")
        return ctypes.string_at(sid, self.get_length_sid(sid))

    def _sid_from_string(self, value: str) -> bytes:
        sid = ctypes.c_void_p()
        if not self.convert_string_to_sid(value, ctypes.byref(sid)):
            raise self._error("ConvertStringSidToSidW")
        try:
            return self._sid_bytes(sid)
        finally:
            self.local_free(sid)

    def _sid_string(self, sid: bytes) -> str:
        buffer = ctypes.create_string_buffer(sid)
        value = wintypes.LPWSTR()
        if not self.convert_sid_to_string(buffer, ctypes.byref(value)):
            raise self._error("ConvertSidToStringSidW")
        try:
            return value.value
        finally:
            self.local_free(value)

    @staticmethod
    def _api_path(path: Path) -> str:
        value = str(path)
        if value.startswith("\\\\"):
            raise TrustedDirectoryError(f"UNC and device paths are unsupported: {path}")
        return "\\\\?\\" + value

    def _components(self, path: Path) -> list[Path]:
        if len(path.drive) != 2 or path.drive[1] != ":" or not path.drive[0].isalpha():
            raise TrustedDirectoryError(f"a local absolute drive path is required: {path}")
        if self.get_drive_type(str(path.anchor)) != self.DRIVE_FIXED:
            raise TrustedDirectoryError(f"trusted directories require a fixed local volume: {path}")
        result = [Path(path.anchor)]
        current = result[0]
        for component in path.parts[1:]:
            current = current / component
            result.append(current)
        return result

    def _open(self, path: Path):
        handle = self.create_file(
            self._api_path(path),
            self.READ_CONTROL,
            self.FILE_SHARE_READ | self.FILE_SHARE_WRITE | self.FILE_SHARE_DELETE,
            None,
            self.OPEN_EXISTING,
            self.FILE_FLAG_BACKUP_SEMANTICS | self.FILE_FLAG_OPEN_REPARSE_POINT,
            None,
        )
        invalid = wintypes.HANDLE(-1).value
        if not handle or handle == invalid:
            raise self._error("CreateFileW", path)
        return handle

    def _final_path(self, handle, path: Path) -> None:
        size = 1024
        while True:
            buffer = ctypes.create_unicode_buffer(size)
            length = self.get_final_path(handle, buffer, size, 0)
            if not length:
                raise self._error("GetFinalPathNameByHandleW", path)
            if length < size:
                final = buffer.value
                break
            size = length + 1
        if final.startswith("\\\\?\\UNC\\"):
            raise TrustedDirectoryError(f"UNC trusted directories are unsupported: {path}")
        if not final.startswith("\\\\?\\"):
            raise TrustedDirectoryError(f"unexpected Windows canonical path: {path}")
        final = final[4:]
        if os.path.normcase(os.path.normpath(final)) != os.path.normcase(os.path.normpath(str(path))):
            raise TrustedDirectoryError(f"path alias or canonicalization mismatch: {path}")

    def _information(self, handle, path: Path):
        info = _BY_HANDLE_FILE_INFORMATION()
        if not self.get_file_information(handle, ctypes.byref(info)):
            raise self._error("GetFileInformationByHandle", path)
        if info.FileAttributes & self.FILE_ATTRIBUTE_REPARSE_POINT:
            raise TrustedDirectoryError(f"reparse points and links are not trusted: {path}")
        return info

    def _security(self, handle, path: Path):
        owner = ctypes.c_void_p()
        dacl = ctypes.c_void_p()
        descriptor = ctypes.c_void_p()
        result = self.get_security_info(
            handle,
            self.SE_FILE_OBJECT,
            self.OWNER_SECURITY_INFORMATION | self.DACL_SECURITY_INFORMATION,
            ctypes.byref(owner),
            None,
            ctypes.byref(dacl),
            None,
            ctypes.byref(descriptor),
        )
        if result:
            raise self._error("GetSecurityInfo", path, result)
        try:
            owner_sid = self._sid_bytes(owner)
            if not dacl:
                raise TrustedDirectoryError(f"a null or missing DACL is not trusted: {path}")
            control = wintypes.WORD()
            revision = wintypes.DWORD()
            if not self.get_security_descriptor_control(
                descriptor, ctypes.byref(control), ctypes.byref(revision)
            ):
                raise self._error("GetSecurityDescriptorControl", path)
            if not control.value & self.SE_DACL_PRESENT:
                raise TrustedDirectoryError(f"object has no DACL: {path}")
            return owner_sid, dacl, control.value, descriptor
        except BaseException:
            self.local_free(descriptor)
            raise

    def _inspect(self, handle, path: Path, *, leaf: bool) -> None:
        info = self._information(handle, path)
        if not info.FileAttributes & self.FILE_ATTRIBUTE_DIRECTORY:
            raise TrustedDirectoryError(f"not a directory: {path}")
        self._final_path(handle, path)
        owner_sid, dacl, control, descriptor = self._security(handle, path)
        try:
            expected_owners = {self.current_user} if leaf else self.trusted_owners | {self.current_user}
            if owner_sid not in expected_owners:
                raise TrustedDirectoryError(f"unexpected directory owner: {path}")
            if leaf and not control & self.SE_DACL_PROTECTED:
                raise TrustedDirectoryError(f"isolated directory DACL inherits from its parent: {path}")
            self._check_dacl(dacl, path, leaf=leaf)
        finally:
            self.local_free(descriptor)

    def _inspect_file(self, handle, path: Path) -> None:
        if self.get_file_type(handle) != self.FILE_TYPE_DISK:
            raise TrustedDirectoryError(f"not a regular disk file: {path}")
        info = self._information(handle, path)
        if info.FileAttributes & (self.FILE_ATTRIBUTE_DIRECTORY | self.FILE_ATTRIBUTE_DEVICE):
            raise TrustedDirectoryError(f"not a regular file: {path}")
        if info.NumberOfLinks != 1:
            raise TrustedDirectoryError(f"trusted file must have exactly one link: {path}")
        self._final_path(handle, path)
        owner_sid, dacl, _, descriptor = self._security(handle, path)
        try:
            if owner_sid != self.current_user:
                raise TrustedDirectoryError(f"unexpected file owner: {path}")
            self._check_file_dacl(dacl, path)
        finally:
            self.local_free(descriptor)

    def _aces(self, dacl, path: Path):
        info = _ACL_SIZE_INFORMATION()
        if not self.get_acl_information(
            dacl, ctypes.byref(info), ctypes.sizeof(info), self.ACL_SIZE_INFORMATION
        ):
            raise self._error("GetAclInformation", path)
        for index in range(info.AceCount):
            ace = ctypes.c_void_p()
            if not self.get_ace(dacl, index, ctypes.byref(ace)):
                raise self._error("GetAce", path)
            raw = ctypes.string_at(ace, 12)
            ace_type, flags, ace_size = struct.unpack_from("<BBH", raw)
            if ace_size < 12:
                raise TrustedDirectoryError(f"malformed ACE in object DACL: {path}")
            if ace_type == self.ACCESS_DENIED_ACE_TYPE:
                continue
            if ace_type != self.ACCESS_ALLOWED_ACE_TYPE:
                raise TrustedDirectoryError(f"unsupported ACE type {ace_type} in DACL: {path}")
            mask = struct.unpack_from("<I", raw, 4)[0]
            sid = self._sid_bytes(ctypes.c_void_p(ace.value + 8))
            yield flags, mask, sid

    def _check_dacl(self, dacl, path: Path, *, leaf: bool) -> None:
        for flags, mask, sid in self._aces(dacl, path):
            if leaf:
                if flags & self.INHERITED_ACE:
                    raise TrustedDirectoryError(f"isolated directory has an inherited ACE: {path}")
                if sid != self.current_user and sid not in self.isolated_principals:
                    raise TrustedDirectoryError(
                        f"isolated directory grants access to {self._sid_string(sid)}: {path}"
                    )
            elif not flags & self.INHERIT_ONLY_ACE and mask & self.PARENT_REPLACE_MASK:
                if sid != self.current_user and sid not in self.privileged:
                    raise TrustedDirectoryError(
                        f"untrusted principal {self._sid_string(sid)} has mask "
                        f"0x{mask:08x} and can replace path components: {path}"
                    )

    def _check_file_dacl(self, dacl, path: Path) -> None:
        for _, mask, sid in self._aces(dacl, path):
            if mask & self.LEAF_WRITE_MASK and sid != self.current_user and sid not in self.privileged:
                raise TrustedDirectoryError(
                    f"untrusted principal {self._sid_string(sid)} can modify trusted file: {path}"
                )

    def verify(self, path: Path) -> Path:
        components = self._components(path)
        for index, component in enumerate(components):
            handle = self._open(component)
            try:
                self._inspect(handle, component, leaf=index == len(components) - 1)
            finally:
                self.close_handle(handle)
        return path

    def verify_parent(self, path: Path) -> None:
        for component in self._components(path):
            handle = self._open(component)
            try:
                self._inspect(handle, component, leaf=False)
            finally:
                self.close_handle(handle)

    def verify_file(self, path: Path) -> Path:
        self.verify(path.parent)
        handle = self._open(path)
        try:
            self._inspect_file(handle, path)
        finally:
            self.close_handle(handle)
        return path

    def create(self, path: Path) -> Path:
        if path == path.parent:
            raise TrustedDirectoryError("a drive root cannot be an isolated directory")
        self.verify_parent(path.parent)
        user = self._sid_string(self.current_user)
        sddl = f"O:{user}D:P(A;;FA;;;{user})"
        descriptor = ctypes.c_void_p()
        if not self.convert_sddl(sddl, 1, ctypes.byref(descriptor), None):
            raise self._error("ConvertStringSecurityDescriptorToSecurityDescriptorW", path)
        try:
            attributes = _SECURITY_ATTRIBUTES(
                ctypes.sizeof(_SECURITY_ATTRIBUTES), descriptor.value, False
            )
            if not self.create_directory(self._api_path(path), ctypes.byref(attributes)):
                raise self._error("CreateDirectoryW", path)
        finally:
            self.local_free(descriptor)
        return self.verify(path)


def _windows_verify(path: Path) -> Path:
    return _WindowsSecurity().verify(path)


def _windows_create(path: Path) -> Path:
    return _WindowsSecurity().create(path)


def _windows_verify_file(path: Path) -> Path:
    return _WindowsSecurity().verify_file(path)
