# 本地跨平台复验

## 本次结果

三套运行发现相同的 633 项测试。按测试名去重，有 633 项至少在一套环境中通过，未覆盖项为 0。此前 Windows 跳过的 6 项在两套 Linux 环境分别全部通过。Linux 跳过的 28 项覆盖 Windows 安全 API、Windows 机器码审计、MSVC 和旧版常规 GIL 发布兼容性，均已在 Windows 通过。

| 目标 | 通过 | 按平台跳过 | 失败或错误 |
|---|---:|---:|---:|
| windows-msvc | 627 | 6 | 0 |
| linux-gcc | 605 | 28 | 0 |
| linux-clang | 605 | 28 | 0 |

每个目标都从公开的种子与消息重算 C 和 Python 输出，再与 [Lean 回放](pke-formal.md#纯公钥游戏回放)记录逐字段核对。各编译器还会独立编译提取的 C 矩阵循环，在同一组可控字节流上核对 4,096 个系数、C 读取次数与 Python 扩容顺序。固定 SHAKE 交叉核对器另外使用四组公开种子，覆盖 64 个矩阵位置和 16,384 个系数，并比较第一次填满的三字节组，三端的 `record_sha256` 与 [Lean 双循环回放](../formal/V5Packed.lean) 输出的 32,896 字节摘要相同。每个目标都编译实际的 C 海绵函数并核对 883 个游戏哈希与 55 个边界输出。合并时还会比对三份平台报告、Lean 报告、外层契约和 PKE 证书中的回放摘要。Lean 完整构建在 Windows 上执行一次。两套 Linux 使用 WSL2 的 Debian 和自由线程 CPython。

三个目标还分别运行[密钥编解码核对器](../analysis/v5_key_codec.py)，对 C 和 Python 分批穷举全部 24 位输入，并核对 43,008 个 Python 系数对位置和 672 个 C 整表拒绝用例。每个目标都要复现与 Lean 相同的 388,936 字节记录。合并时还检查打包函数源文件、驱动程序、Lean 模型摘要及覆盖计数。[字节语义说明](pke-formal.md#任意字节输入与密钥校验)区分模型证明和编译后执行。 Lean 还在[两个独立读取循环](pke-formal.md#独立密钥读取循环)中分别重新读取全部公钥和私钥，验证重新编码的字节及四种非法输入。新测试同时覆盖多个非法系数、位累加器的边界和片段来源。

三套原生扩展均与各自计时报告中的二进制摘要一致。本轮重放已有计时数据，未重新采样。完整测试日志保存在本机 `.cache/windows-msvc-full.log`、`.cache/linux-gcc-full.log` 和 `.cache/linux-clang-full.log`。独立研究套件通过 226 项，ACVP 对照向量通过 240 项。Lean 重新编译 70 个模块并核对 693 项声明，PKE 证书完整重放匹配。

上轮曾独立执行补充差分检查，本机脚本为 `.cache/v5-mixed-sampler.py`。它使用固定测试种子 `0x56434205` 生成 32 组矩阵，将拒绝值散布在每个多项式的接受值之间。MSVC、GCC 和 Clang 下分别核对了 512 个多项式的 131,072 个系数及读取进度。这项本机补充检查不计入上表，也不扩大 Lean 定理的范围。

Windows 中的测试环境恢复可能使空值配置在子进程中消失。版本核对现在与源文件清单共用显式的环境传递逻辑，保留空值。该行为有专门回归用例。 外部依赖的版本记录只对源码摘要统一 CRLF 和 LF。Git 提交号、工作树状态和其他字节仍须匹配。项目自身的证明输入和计时记录继续按原始字节核对。

## 额外的构建和机器码审计

Linux 容器使用运行器的用户和组标识写入挂载目录，让运行器能读取权限受限的构建和诊断报告。macOS 15 构建先核对运行器与解释器架构。遇到 `universal2` 解释器时，只为当前架构构建扩展，仍按单架构 Mach-O 核对产物。GitHub 上的这些构建不计入上表。

Linux GCC 自由线程目标另从已加载的 PKE 扩展提取[一个密钥校验函数](pke-formal.md#linux-gcc-密钥校验函数的机器码)，按完整的 90 字节核对。该记录不适用于 Clang、MSVC 或其他二进制文件。

三个目标还分别直接调用已加载原生扩展的 `encrypt` 和 `decrypt`。全零表和全部系数为 3328 的表必须成功。随后在 86,016 个位置依次将一个 3328 提高到 3329，其余系数不变，要求两个入口都以系数越界为由拒绝。每个目标共检查 172,032 次单点拒绝，结果记录在 `native_table`。这些用例不涉及实际密钥，也不等价于穷举全部表。

在独立的 Debian x86-64 常规 GIL 环境中，使用 CPython 3.14.8 和同一份源码复核 `analysis/native_audit.py`。GCC 14.2.0 默认优化下，调试信息未将 BCH 的一次清零映射到 `_bch_native.c` 第 478 行。禁用相同尾部代码合并（`-fno-crossjumping`）后，四条指令映射到该行，BCH 和 PKE 均通过原审计。该选项仅传给 Linux 基线容器中的 GCC。原有计时二进制未重编译，计时记录不覆盖这个新构建。 在同一独立环境，使用 `python -m analysis.small_stack` 从项目根目录载入诊断模块，清除 `PYTHONPATH` 后对新 GCC 归档分别复验 52 KiB 和 64 KiB 栈，两项都通过。

**发布验收仍未通过。** 在上述独立环境中，Clang 19.1.7 构建的 BCH 和 PKE 分别有 15 项和 11 项机器码审计报告待核实。这些计数可能包含同一原因引起的多条记录。macOS Intel 的 [GitHub 构建记录](https://github.com/beijingwahw/VCB-KEM/actions/runs/51561585267)显示，扩展编译后，项目的[受信目录策略](../src/vcb_kem/_trusted_directory.py)在 Darwin 上拒绝加载，部分临时路径比较也失败。保留原有平台保护和审计要求。

## 环境与范围

| 目标 | 解释器 | 原生扩展 | 测试环境 |
|---|---|---|---|
| windows-msvc | CPython 3.14.8，常规 GIL | MSVC | Windows 11 x64 |
| linux-gcc | CPython 3.14.8，自由线程 | GCC 14.2.0 | WSL2 Debian 13 x86-64，GNU objdump 2.44 |
| linux-clang | 同一自由线程解释器 | Clang 19.1.7 | 同一 Debian，独立源码与扩展目录 |

两套 Linux 构建在 WSL2 的 Linux 文件系统中执行。它们共享虚拟化宿主和内核，不能代表独立物理主机。构建解释器用的 GCC 与构建扩展用的编译器分开记录。没有使用 `PYTHON_GIL` 覆盖。冷启动测试并行加载两个模块，随后用八个工作线程对共享输入进行功能复验，前后均要求 GIL 关闭。

[覆盖报告](../analysis/results/platform-coverage.json)按完整测试名去重。每套 Linux 都必须独立通过目录权限、符号链接、硬链接、文件权限相关的四项测试、自由线程测试及真实编译器集成测试。编译器集成仅使用合成 C 程序，除数为公开的运行时参数 `width`。GCC 可能将常量除法编译成乘法和移位，即使使用 `-O0`。实际测试用 `cc` 的临时符号链接选定具体编译器，再用 GNU objdump 读取 ELF。平台限定的跳过项保留原因，未在任何平台通过的测试会使汇总失败。

## 复用本机环境

本次自由线程解释器位于 `/opt/vcb-3148/free/bin/python3.14t`。源码来自项目工作流固定的 Python 3.14.8，归档 SHA-256 为 `a65b20a728f169f4e66ae143f40b1bd3d33c38d770251663f627c9767b79b210`。本次构建使用 `--disable-gil --without-ensurepip --with-system-expat`。本机解释器缺少可选模块 `_dbm` 和 `_zstd`，本轮测试未使用它们。Linux 内的两个工作目录位于本机 `.cache/wsl-check-root.txt` 所记录目录的 `gcc`、`clang` 子目录。更新源文件后要同步三份工作目录，保留各自的原生二进制和清单。

在相应源码目录下设置 `PYTHONPATH=src:.` 和 `PYTHONNOUSERSITE=1`。新目录需要带上测试向量及项目原有的 `.cache/lattice-estimator` 固定版本工作树，用于清单核对。以下命令在 Linux 运行，Clang 目录改用 `cc=clang`。已构建的目录可直接执行测试。若重新构建改变了二进制摘要，需重新采集相应计时记录并重建证书。

```bash
set -e
py=/opt/vcb-3148/free/bin/python3.14t
cc=gcc
export PYTHONPATH=src:. PYTHONNOUSERSITE=1 PYTHONDONTWRITEBYTECODE=1
export VCB_TEST_TEMP="$PWD/.cache/test-temp"
mkdir -p "$VCB_TEST_TEMP"
"$py" -B scripts/build_native.py --compiler "$cc"
"$py" -B scripts/verify_platform.py "linux-$cc"
```

Windows PowerShell 下使用当前解释器对应的 MSVC 扩展。Arm64 证据临时目录放在工作区内，系统临时目录使用用户本地目录。若系统路径未提供 OpenSSL，可将 Git 的 `ucrt64\bin` 加入当前终端路径。

```powershell
$env:PYTHONPATH = 'src;.'
$env:PYTHONNOUSERSITE = '1'
$env:VCB_TEST_TEMP = Join-Path (Get-Location) '.cache\test-temp-v05-side-channel-formal'
$env:TEMP = Join-Path $env:LOCALAPPDATA 'vcb-kem\test-temp-v05-system'
$env:TMP = $env:TEMP
New-Item -ItemType Directory -Force -Path $env:VCB_TEST_TEMP,$env:TEMP | Out-Null
python -B scripts/verify_platform.py windows-msvc
```

将两份 Linux 输出 `.cache/platform/linux-*.json` 复制到 Windows 项目的 `.cache/platform/`，在 Windows 执行 `python -B scripts/verify_platform.py merge`。汇总要求三个运行使用相同源码、向量和证书，同一平台测试与计时的扩展 SHA-256 也必须一致。

## 计时与证明

公开向量来自 [v0.4 已知答案](../tests/vectors/kem.json)。每套环境执行 128 轮，记录 1,024 次独立解码调用和 896 次解封装调用。这里的次数是重复测量次数。时间源是 `perf_counter_ns`。本轮重放既有 v0.4 与 v0.5 包装层记录。未采集硬件核心周期，未执行签名发布验收。统计范围见[计时说明](side-channel.md)。

日常复验使用已保存的原始记录，不需要重新采样。先在运行 Lean 的机器上构建原生扩展，再按顺序执行以下命令。工具链要求见 [QROM 复验说明](qrom.md)。

```text
python -B analysis/side_channel_contract.py --check
python -B analysis/v5_path_contract.py
python -B scripts/verify_qrom.py --output analysis/results/qrom-lean.json
python -B analysis/pke_core_contract.py --check analysis/results/pke-core-semantics.json
python -B scripts/verify_research.py
```

重新采集 v0.5 时，在三个目录分别运行 `python -B analysis/v5_paths.py windows-msvc`、`"$py" -B analysis/v5_paths.py linux-gcc` 和 `"$py" -B analysis/v5_paths.py linux-clang`。采集器只使用固定的公开测试密钥。将 Linux 各自的 `analysis/results/linux-*/pure-public-v5-paths.csv` 和同名 JSON 同步回主目录，保留子目录结构。在主目录运行 `python -B analysis/v5_path_contract.py --refresh-witness` 更新 Lean 的读数与契约。新一轮随机封装会产生不同密文和计时，复验已存档数据时不要加此参数。

v0.4 重新采样会更新有时间戳的文件。分别在三份目录中依次运行 `python -B analysis/bch_native_timing.py` 与 `python -B analysis/pke_native_timing.py`。Linux 请使用上述自由线程解释器。保留 Windows 输出在 `analysis/results/`，将每套 Linux 的两份 JSON 和两份 CSV 复制到 `analysis/results/linux-gcc/` 或 `analysis/results/linux-clang/`。报告里的原始路径相对于各自的采样目录。

仅当重新采集 v0.4 时执行 `python -B analysis/side_channel_contract.py --refresh-witness`。任一组数据变更后，重新生成 Lean 报告、[独立功能记录](pure-public-v5.md#复验)和外层证书 `python -B analysis/implementation_contract.py --output analysis/results/pure-public-v5-contract.json`，随后用 `python -B analysis/pke_core_contract.py --exhaustive --output analysis/results/pke-core-semantics.json` 更新 PKE 证书，再执行只读核对和跨平台测试。完成汇总后以 `python -B analysis/source_manifest.py` 更新清单。

Python 负责重建公开输入、核对参考输出、计时顺序、源码与二进制摘要，并重放统计。Lean 验证导出的有限整数关系。原始运行环境和数据采集过程仍是信任边界，统计结果不改变 QROM 安全定理的前提。
