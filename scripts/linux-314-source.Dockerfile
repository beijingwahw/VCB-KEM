ARG BASE_IMAGE=localhost/vcb-sage:verified
FROM ${BASE_IMAGE}

ARG SOURCE_TARBALL=Python-3.14.8.tgz
ARG SOURCE_SHA256
ARG SOURCE_URL=https://www.python.org/ftp/python/3.14.8/Python-3.14.8.tgz
ARG PYTHON_CONFIGURE_FLAGS=""
LABEL org.opencontainers.image.source="${SOURCE_URL}" \
    org.opencontainers.image.version="3.14.8" \
    org.vcbkem.cpython.source_sha256="${SOURCE_SHA256}"

USER root
SHELL ["/bin/bash", "-o", "pipefail", "-c"]
COPY ["${SOURCE_TARBALL}", "/tmp/Python-3.14.8.tgz"]
RUN printf '%s  %s\n' "${SOURCE_SHA256}" "/tmp/Python-3.14.8.tgz" | sha256sum -c - \
    && tar -xzf /tmp/Python-3.14.8.tgz -C /tmp

RUN apt-get update \
    && DEBIAN_FRONTEND=noninteractive apt-get install -y --no-install-recommends \
        binutils \
        build-essential \
        clang \
        git \
        libbz2-dev \
        libffi-dev \
        libgdbm-dev \
        liblzma-dev \
        libmpdec-dev \
        libncursesw5-dev \
        libnss3-dev \
        libreadline-dev \
        libsqlite3-dev \
        libssl-dev \
        libzstd-dev \
        pkg-config \
        tk-dev \
        uuid-dev \
        zlib1g-dev \
    && rm -rf /var/lib/apt/lists/*

WORKDIR /tmp/Python-3.14.8
RUN if [ "${PYTHON_CONFIGURE_FLAGS}" != "" ] && [ "${PYTHON_CONFIGURE_FLAGS}" != "--disable-gil" ]; then \
        printf 'unsupported PYTHON_CONFIGURE_FLAGS: %s\n' "${PYTHON_CONFIGURE_FLAGS}" >&2; \
        exit 2; \
    fi \
    && ./configure --prefix=/opt/python --enable-shared --with-ensurepip=no \
        ${PYTHON_CONFIGURE_FLAGS} \
    && make -j2 \
    && make install \
    && ln -sf python3.14 /opt/python/bin/python

ENV PATH="/opt/python/bin:${PATH}" \
    LD_LIBRARY_PATH="/opt/python/lib" \
    PYTHONDONTWRITEBYTECODE=1
RUN python -c 'import json, sys, sysconfig; assert sys.version_info[:3] == (3, 14, 8); print(json.dumps({"CONFIG_ARGS": sysconfig.get_config_var("CONFIG_ARGS"), "CC": sysconfig.get_config_var("CC"), "Py_ENABLE_SHARED": sysconfig.get_config_var("Py_ENABLE_SHARED")}, sort_keys=True))' \
    && gcc --version \
    && clang --version

ENTRYPOINT []
CMD ["python"]
