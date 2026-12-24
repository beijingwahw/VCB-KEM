# VCB-KEM 研究原型

[跨平台复验说明](docs/platform-checks.md) · [逐项覆盖报告](analysis/results/platform-coverage.json) · [v0.5 完整调用计时](analysis/results/pure-public-v5-path-contract.json) · [v0.4 公开向量计时](analysis/results/side-channel-contract.json)

**仅供研究。候选方案尚未完成独立安全评审，不得用于真实数据或生产系统。**

VCB-KEM v0.4 将两个缩短 BCH 码块的 Gray/8-PAM 符号沿 84 个秘密层排列，每层只保留环乘积的两个固定坐标。参数为 `eta=1, du=11, dv=8`，公钥 129,056 字节，密文 1,576 字节。本轮沿用 v0.4 的域分隔、线格式和 KAT。有效共享密钥为 `H(m,c)`，与 v0.2 不兼容。[算法规格](docs/spec.md)给出了构造和接口。

## 本轮研究结果

| 方向 | 可核验结果 | 证据 |
|---|---|---|
| 10,000 个逻辑量子比特情景 | **仅限可选 PSK512/v1 模式**。双方另有独立均匀 64 字节秘密，在指定查询上限和理想预言机下，单挑战优势小于 \(2^{-145}\) | [前提与证明](docs/psk.md) · [可选模块](src/vcb_kem/psk.py) · [精确复算](analysis/results/qrom-psk.json) |
| 纯公钥 v0.5 | 解封装私钥使用 512 位隐式拒绝种子，不依赖发送方预共享秘密。早期数值示例在 10,000 逻辑量子比特、最多 4,096 查询层、经典调用与解封装预算及联合 MLWE 假设下，条件界小于 \(2^{-64}\)。该示例不提供下方新定理所需的实际差距上界 | [纯公钥证明](docs/pure-public-v5.md) · [实现](src/vcb_kem/pure_public_v5.py) · [精确复算](analysis/results/qrom-pure-public-v5.json) |
| QROM 下的 IND-CCA | 允许挑战前的自适应经典解封装，挑战后禁止查询挑战密文。Lean 在 71 个模块中核对 720 项声明。两个解码模型已有[条件数值界](docs/pure-public-v5.md#实际字节游戏的条件数值界)。MLWE、固定函数差距和理想失败率的阈值仍是前提 | [证明范围与计数](docs/qrom.md) · [公理报告](analysis/results/qrom-lean.json) |
| 纯公钥 v0.5 游戏 | 固定 SHAKE256 对全部矩阵种子在模型中终止。统一前缀 `blockSize 1607` 只能说明有限性。C 整表校验与 Python 位累加器模型对任意字节列表给出相同解码结果，均匀的紧凑种子接入自适应游戏。联合固定函数差距、理想表失败率与查询质量差仍待定量约束 | [两条条件界](docs/pure-public-v5.md#两阶段共用一次失败计费) · [全种子证明](formal/V5Uniform.lean) · [字节语义](docs/pke-formal.md#独立密钥读取循环) · [游戏定理](formal/V5DecodedGame.lean) · [功能记录](analysis/results/pure-public-v5-functional.json) |
| PKE 核心语义 | Lean 证明任意 256 项规范多项式对经缓冲区 NTT 乘法后等于模 \(X^{256}+1\) 的负循环卷积。另覆盖全 32 位 Barrett 商余数与 11 位打包往返。重放 24,576 条算术事件和 11,394 条编解码事件 | [形式化说明](docs/pke-formal.md) · [算术](formal/PKE.lean) · [NTT 证明](formal/NTT.lean) · [证书](analysis/results/pke-core-semantics.json) · [脚本](analysis/pke_core_contract.py) |
| 原生指令语义 | GCC 的 90 字节校验函数已覆盖 43,008 轮和正常返回。GCC、Clang 和 MSVC 的 10 个算术片段已核对 191 条指令，覆盖正向 NTT 蝶形、BCH 域乘法等。整套原生扩展的等价性仍待证明 | [边界与复验](docs/pke-formal.md#三种编译器的算术指令) · [Lean](formal/V5Kernels.lean) |
| BCH 解码语义 | Lean 已证明任意 16 字节消息在 252 个传输位中至多有 16 位出错时，两种解码模型均逐字节恢复原消息并验收。两个 C 入口、Python 和 Lean 逐条核对 57,776 条记录，含全部 65,536 对字节乘法 | [恢复证明](formal/BCHRecovery.lean) · [内存模型](formal/BCHMemory.lean) · [重放](analysis/bch_trace.py) |
| 解密正确性 | 理想采样下，对每把密钥先取最坏消息再求密钥平均，失败概率上界从约 \(2^{-159.98}\) 收紧到 \(2^{-342}\) | [证明](docs/correctness.md) · [有理数证书](analysis/results/correctness-v04.json) · [独立算术复算](tests/test_correctness.py) |
| 原生实现 | 保留两个坐标直接计算，BCH 校验使用掩码异或。Windows x64 本地封装中位数 1.350 → 0.631 ms，解封装 9.900 → 4.244 ms | [测量方法与样本](docs/performance.md) |
| 私钥表示 | 可用 64 字节种子重新生成 258,144 字节展开私钥。逐次展开的解封装中位数为 7.154 ms | [接口和限制](docs/spec.md#71-紧凑密钥接口) |
| 标准对照 | [FIPS 203](https://csrc.nist.gov/pubs/fips/203/final) 的 ML-KEM-512、768、1024 各通过 80 个固定版本的 NIST ACVP 样例。另保留原有 1024 参数集的 80 个回归用例 | [240 例报告](analysis/results/acvp.json) |

表中 PSK512/v1 情景假定量子查询层数、额外经典掩码查询数和挑战前解封装次数各至多 \(2^{96}\)。这些是研究上限。尚未证明固定 SHAKE256 达到该界，也没有实机验证。默认公钥模式无法从这项结果推出同等保证。

正确性推导按发生错误的层数分解事件，保留共享随机量造成的依赖，使用量化映射的条件分布和整数单点概率。两个本地程序分别用有理数和整数幂复算，尚待独立同行评审。**更紧的正确性上界不代表方案获得了 342 位抗量子安全性。** [条件 IND-CCA 归约](docs/qrom.md)依赖可编程 QROM、两类 MLWE 判定优势见证和固定 SHAKE 到理想 XOF 的距离见证。类型化 PKE 接口、固定 SHAKE 域和运行时向量已经纳入可重放契约。完整程序语义、MLWE 硬度来源和固定 XOF 距离仍未从代码自动推出，尚无具体无条件安全位数。基线一致性测试也不构成 NIST 认证。安全边界见[安全说明](docs/security.md)和[审计记录](docs/audit.md)。

## 复算与测试

使用 CPython 3.14，在项目根目录执行。前六条命令只需要 Python。原生构建还需要 C11 编译器，形式化检查和完整重放需要[固定版本的 Lean 和 mathlib](docs/qrom.md)。纯公钥的两个分析入口默认只输出符号式，[复验说明](docs/pure-public-v5.md)列出带显式前提的数值示例。

```sh
python analysis/correctness.py --verify analysis/results/correctness-v04.json
python analysis/verify_mlkem_acvp.py
python analysis/qrom.py --q-g 1 --q-h 1 --q-j 1 --q-d 1 --q-rs 1 --q-x 1
python analysis/psk_profile.py
python analysis/pure_public_v5.py
python analysis/mlwe_reduction.py
python scripts/build_native.py
python scripts/verify_qrom.py --output analysis/results/qrom-lean.json
python analysis/pke_core_contract.py --check analysis/results/pke-core-semantics.json
python scripts/verify_research.py
```

`verify_research.py` 覆盖正确性证书、QROM 小表与预算、可选预共享秘密模式、纯公钥 v0.5、显式全种子前缀上界、MLWE 归约计数、Python/C/Lean 外层契约、NTT 表和 BCH 循环变更检查、KAT、密钥配对、原生与 Python 参考差分以及 FIPS 203。本机 228 项研究测试通过。Windows MSVC、Linux GCC 和 Linux Clang 三套环境合并覆盖 637 项测试，详细结果见[验证记录](docs/audit.md)。下文各平台的旧发布记录仅对应各自的历史快照。

Lean 复验单独运行 `python scripts/verify_qrom.py`。首次准备依赖见[复验说明](docs/qrom.md#8-复验)。[默认公钥模式计算样例](analysis/results/qrom.json)对各类外部查询各计一次，使用平凡的判定优势上界，最终为 \(1/2\)。

设置 `PYTHONPATH=src` 后可试用紧凑密钥接口。种子必须和展开私钥同等保密，不能跨算法复用。

```python
import vcb_kem as kem

ek, seed = kem.keygen_compact()
ct, shared = kem.encaps(ek)
assert kem.decaps_from_seed(seed, ct) == shared
_, dk = kem.expand_seed(seed)
kem.check_keypair(ek, dk, seed=seed)
assert kem.decaps(dk, ct) == shared
```

## 环境与支持边界

运行时只支持 **CPython 3.14**，无第三方 Python 运行时依赖。BCH 与 PKE/FO 原生扩展必须使用 C11 工具链构建，运行时再次核对解释器版本、ABI、架构、指针宽度和字节序。未知目标、错误编译器 target、混用扩展以及缺失清单都会明确失败，不会回退到 Python 秘密路径。free-threaded CPython 只在 Windows x64、CPython 3.14.10 上完成本地原生发布验证；Linux x86-64、CPython 3.14.8 仅完成下述功能基线和扩展诊断，不是完整发布。其他 Python 实现和未列出的 ABI 不默认放行。macOS 仅实现 build-only 支持，完整发布验收尚未覆盖。

| 目标 | 工具链选择 | 验证边界 |
|---|---|---|
| Windows `win-amd64` | 按解释器选择 `vcvars64.bat` 和 x64 `cl` | 当前主机的实测目标 |
| Windows `win-amd64` free-threaded | x64 `cl`，显式 `Py_GIL_DISABLED` 和 `python314t.lib` | CPython 3.14.10 的完整本地发布、273 项测试、冷进程并发、机器审计、周期及 52/64 KiB 小栈通过；见 `.cache/runtime-development/freethreaded-release-v2/current-cpython-314t-win-amd64.json` |
| Windows `win32` | 选择 `vcvars32.bat` 和 x86 `cl`，检查 Python 库及编译宏 | CPython 3.14.10 的完整本地发布、277 项测试、`014c:x86` 机器审计、2032 条核心周期及 52/64 KiB 小栈通过；见 `.cache/runtime-development/win32-release-v1/current-cpython-314-win32.json` |
| Windows `win-arm64` | 选择 ARM64 工具链，并检查 Python 库及编译宏 | 需要对应解释器和工具链；未在本机实测 |
| Linux `linux-x86_64` | `CC` 或 `--compiler gcc/clang`，核对编译器 target triple | CPython 3.14.8 当前 GCC/Clang 基线各 274 项测试通过，原生审计和 52/64 KiB 小栈通过；完整发布仍受 PMU 权限阻断 |
| Linux `linux-x86_64` free-threaded | 独立 `--disable-gil` 源码工具链，GCC/Clang 显式 `Py_GIL_DISABLED` | CPython 3.14.8 基线各 291 项测试（4 项按平台跳过）及冷进程并发通过；两套原生审计和 64 KiB 小栈通过，52 KiB 未覆盖；LSan 292 项测试及归档 self-test 完成；完整发布受 PMU 权限阻断 |
| Linux `linux-aarch64` | 核对解释器、编译器、镜像清单和 Python 均为 AArch64 | CPython 3.14.9 的 GCC/Clang 仿真 build-only 各 281 项测试及独立归档 self-test 通过；补充 128/192 KiB 小栈通过，52/64 KiB 配置不支持；sanitizer 仅有 ASan/UBSan 正控通过，完整 sanitizer 未通过且 LSan 未覆盖；不用于原生时序、微架构或完整发布验收 |
| macOS `x86_64` / `arm64` | Apple Clang，`-bundle -undefined dynamic_lookup`，目标专用薄 `MH_BUNDLE` | build-only 实现和 Intel/Arm64 CI 已配置，Actions 固定完整 SHA；CPU type/subtype 等检查仅有合成头证据，真实 macOS/远程运行未覆盖；原生审计、周期、小栈和完整发布未覆盖 |

Windows 根据解释器选择 Python import library、debug `_d` 库及相应 CRT。所有 free-threaded 构建均显式定义 `Py_GIL_DISABLED`，Windows 另选择 `python314t[_d].lib`；单阶段模块使用 `PyUnstable_Module_SetGIL`。项目加载锁串行化冷加载，free-threaded 目标 ID 与普通 GIL 隔离；任何当前签名发布都必须使用匹配目标及外部 trust anchor 验证，历史发布不能继承本轮验收结论。Linux free-threaded 基线使用独立 `--disable-gil` 镜像并核验实际 GIL 状态和 SOABI。并发测试确认没有自动重新启用 GIL，但不据此声明 subinterpreter、未测平台或生产安全支持。`CPPFLAGS/CFLAGS/LDFLAGS` 会进入实际命令和清单；`CL/_CL_/LINK/_LINK_`、`CCC_OVERRIDE_OPTIONS` 和 `GCC_SPECS` 的隐式注入明确拒绝。Clang 另显式使用 `--no-default-config`，避免默认配置文件改变有效选项。

## 开发构建与测试

```bash
export PYTHONDONTWRITEBYTECODE=1
python scripts/build_native.py
PYTHONPATH=src python -m unittest discover -s tests -v
```

`build_native.py` 在 `src/vcb_kem` 生成扩展及 `_bch_native.json`、`_pke_native.json`。每个清单记录解释器目标、编译器及 target probe、完整实际 argv、相关继承环境、Python/C 源哈希、原生文件哈希和调试符号哈希。扩展内也嵌入 Python/C 源标识；加载器使用哈希绑定且经可信目录检查的每用户副本（`verified-per-user-copy`），复核真实加载路径、内容和构建身份，不能只复制一个同 ABI 后缀的扩展来混版。每用户目录及其父目录 ACL、伴随原生依赖的搜索策略仍是信任边界，不声称抵御可修改这些位置的同用户或管理员攻击者。两个 C 模块的 `PyModuleDef` 均显式初始化全部成员，不使用的槽、遍历、清理及释放回调置为 `NULL`。

## 基线与发布

仅做功能基线，不发布：

```bash
python scripts/build.py --build-only --output-root .cache/local-baseline
```

该模式仍构建两个扩展、执行全部测试、冷进程原生加载和归档 self-test，但结果标为 `build-only-not-a-release`，不生成当前发布指针，也不声称已执行污点、周期和小栈验收。

### 完整本地签名发布（仅本地技术验收）

非 build-only 发布强制要求签名配置。私钥和 trust anchor 都必须位于发布根之外，trust anchor 文件及其父目录必须通过可信目录/ACL 检查，其中的 key ID 和 RSA 公钥必须与签名身份匹配。OpenSSL 只用于创建签名；验证绑定 manifest 和 pointer 的精确字节及长度，不从发布目录内回退读取信任根。以下路径仅为占位示例，不对应真实私钥，也不是生产身份配置：

```bash
# 构建环境：本地临时技术身份，不是生产签名根
export PYTHONDONTWRITEBYTECODE=1
export VCB_RELEASE_SIGNING_KEY=/c/protected/vcb-local/signing-key.pem
export VCB_RELEASE_SIGNING_KEY_ID=local-technical-identity
export VCB_RELEASE_TRUST_ANCHOR=/c/protected/vcb-local/release-keys.json
# 如 openssl 不在 PATH，可另设 VCB_RELEASE_OPENSSL
python scripts/build.py --output-root .cache/local-signed-release

# 运行环境只需外部 trust anchor，不向应用传递私钥路径
unset VCB_RELEASE_SIGNING_KEY VCB_RELEASE_SIGNING_KEY_ID VCB_RELEASE_OPENSSL
export VCB_RELEASE_TRUST_ANCHOR=/c/protected/vcb-local/release-keys.json
python .cache/local-signed-release/vcb-kem.pyz self-test
python scripts/run_release.py --output-root .cache/local-signed-release self-test
```

完整构建必须在当前目标上完成全部测试、原生污点/反汇编审计、目标 CPU 核心周期测量及 64 KiB 小栈场景，才能签名提交。候选发布先在与最终布局一致的隔离目录中通过签名验证和启动器 self-test，然后才原子提交当前指针。根启动器再次认证 manifest+pointer，并从每用户 ACL 保护的快照执行应用；原生扩展使用 `verified-per-user-copy`。`run_release.py` 只能运行当前指针，不能用 `--pointer` 切换到其他保留发布。

省略 `--output-root` 才会写入默认 `dist`。默认 release ID 必须由当前 `dist/current-<target-id>.json` 回读，不能预填；使用默认发布时还必须验证其 `release-manifest.sig.json`、manifest、文件清单和 `evidence/source-snapshot.json`。历史发布 `531a7d0c5a31089323d094e2fcc80030` 不得代表本轮。失败时保留实际候选、原生清单、证据哈希及 `failure.json`，并核对原指针是否保持不变。小栈检查先于 Linux PMU 测量，使 `EPERM` 时仍能保留独立完成的栈场景证据；这不放宽发布门槛。

已完成的隔离本地技术验收位于 `.cache/release-orchestration-full-release-v1/`，release ID 为 `3c45a0d3d29ef9317d729c05f549e501`，签名文件 SHA-256 为 `aa5c6745e193aa1f5087e688cd65a61148056def1c603c524b2106f3509d58a6`。其 440 项测试结果为 `OK (skipped=5)`，原生审计、2032 条真实核心周期、52/64 KiB 小栈、根 launcher 和 `run_release.py` self-test 均通过。该临时 RSA 身份和隔离 release ID 只用于本地技术验收，不是生产信任根，也不是后续默认 `dist` 的预定 ID；详见 `docs/audit.md`。

发布签名密钥可使用 `vcb-release-trust-v2` 记录单调代次及 `active`/`revoked` 状态，`scripts/key_lifecycle.py` 提供受控激活和认证发布指针回滚原语。以下命令真实演练保管、轮换、撤销及回滚，并拒绝 stale 信任恢复、同代次重新启用、撤销钥认证和篡改回滚目标：

```bash
PYTHONDONTWRITEBYTECODE=1 PYTHONPATH=src \
python scripts/key_lifecycle.py local-acceptance \
  --output-root .cache/key-lifecycle-acceptance-next
```

该演练只覆盖临时文件密钥的本地技术边界，不是 HSM/KMS 或生产验收。生产保管、独立信任分发、双人审批、KEM 解封装私钥持久化生命周期及真实部署证据仍未通过；完整策略和验收矩阵见 [docs/production-key-lifecycle.md](docs/production-key-lifecycle.md)。

Linux CPython 3.14 双编译器基线优先使用正常 Docker 路径：

```bash
python scripts/linux_baseline.py --output-root .cache/linux-314-baseline
```

registry 不可达但已有官方 CPython 源包时，可显式使用源码模式：

```bash
python scripts/linux_baseline.py \
  --output-root .cache/linux-314-source-baseline \
  --source-tarball .cache/cpython-3.14.8/Python-3.14.8.tgz \
  --source-sha256 a65b20a728f169f4e66ae143f40b1bd3d33c38d770251663f627c9767b79b210
```

源码模式固定官方源包 URL、字节数和 SHA-256，默认使用本地已准备的构建基础镜像。也可通过 `--source-base-image` 与 `--source-base-digest` 显式选择其他基础镜像：替代镜像必须按摘要拉取并核对实际 RepoDigest 和 Linux/amd64 平台，不能配合 `--skip-docker-pull`，且使用独立工具链标签而不替换现有本地镜像。它不是 Docker 官方 Python 镜像，也不声称完成独立签名或 registry 真实性验证。两个编译器分别记录原始日志和机器可读摘要，不能把一次 GCC 构建外推为 Clang 或其他 CPU 的验证。

当前 Linux x86-64 基线使用源码构建的 CPython 3.14.8、GCC 13.3.0 和 Clang 18.1.3，两者均通过 274 项测试及归档自测，保留 `-Werror`；结果位于 `.cache/linux-314-source-baseline-v3/summary.json`。这只是功能基线，不等于完整发布。当前容器的 `perf_event_open` 权限不足时，完整 Linux 发布仍明确失败且不生成发布指针。GitHub Actions 工作流已提供并将 Action 引用固定到具体完整 release commit SHA，但不将未实际运行的远程 CI 记为通过。

扩展诊断复用上述精确基线和镜像 ID，并要求全新的空输出目录：

```bash
python scripts/linux_diagnostics.py \
  --baseline-root .cache/linux-314-source-baseline-v3 \
  --output-root .cache/linux-314-extended-diagnostics-next \
  --toolchain-image sha256:2a75dbbe2446269be349df357432dacfda590d4dd6a79d6ac0b6749db3ef1434
```

这里的 `--toolchain-image` 是该旧基线已绑定的镜像 ID；其他基线应使用自身 ID，或省略此参数以使用基线记录的引用。镜像 ID 不一致仍会失败，不能借此绕过绑定检查。

该入口分别核验普通 GCC/Clang 的审计和 52/64 KiB 小栈，单独记录 PMU 环境阻断，并为独立 build-only 消毒构建启用 ASan/UBSan/LSan 和已知泄漏正向控制；不生成发布指针，也不把诊断当作完整发布。本轮真实结果 `.cache/linux-314-extended-diagnostics-v6/summary.json` 为 `completed`：两套审计和 52/64 KiB 场景通过，GCC ASan/UBSan/LSan 的 293 项测试和归档 self-test 通过，正向控制返回 23。只有 GCC 驱动构建阶段使用 `detect_leaks=0`，产品测试、冷加载和归档 self-test 均为 `detect_leaks=1`，没有 suppression。完整 GCC 发布仍因 `EPERM` 返回 1，未产生发布指针或周期 JSON；已通过的小栈和审计保留在 `.cache/linux-314-release-gcc-v1/gcc/failures/515e4bcfc38b45488fef099843bae93b/`。扩展诊断和证据上传已配置到 `.github/workflows/native-linux.yml`，但远程 CI 尚未实跑。

free-threaded Linux 仅允许显式源码模式，并额外传入 `--free-threaded`；基线和诊断都要求匹配的 GIL 状态与原生 ABI。请使用未占用的新输出目录，不覆盖已有证据：

```bash
python scripts/linux_baseline.py \
  --output-root .cache/linux-314-free-threaded-source-baseline-next \
  --source-tarball .cache/cpython-3.14.8/Python-3.14.8.tgz \
  --source-sha256 a65b20a728f169f4e66ae143f40b1bd3d33c38d770251663f627c9767b79b210 \
  --free-threaded

python scripts/linux_diagnostics.py \
  --baseline-root .cache/linux-314-free-threaded-source-baseline-next \
  --output-root .cache/linux-314-free-threaded-extended-diagnostics-next \
  --free-threaded
```

实测基线见 `.cache/linux-314-free-threaded-source-baseline/summary.json`，扩展诊断见 `.cache/linux-314-free-threaded-extended-diagnostics-v2/summary.json`，完整发布负向核验见 `.cache/linux-314-free-threaded-release-gcc-v1/gcc-release-negative-verification.json`；这些结果不代表 Linux 发布成功。

没有本地 Sage 基础镜像时，可使用显式固定的通用构建基础镜像：

```bash
python scripts/linux_baseline.py \
  --output-root .cache/linux-314-free-threaded-debian-source-baseline-next \
  --source-tarball .cache/cpython-3.14.8/Python-3.14.8.tgz \
  --source-sha256 a65b20a728f169f4e66ae143f40b1bd3d33c38d770251663f627c9767b79b210 \
  --source-base-image public.ecr.aws/docker/library/debian:trixie \
  --source-base-digest sha256:4c25275446ca371766b8b093c696782eabce06263fccacb8d5d813b3dc44b308 \
  --free-threaded
```

该命令使用独立工具链标签，不替换已有本地镜像。相同参数在本地完成 CPython 3.14.8、GCC 14.2、Clang 19.1.7、glibc 2.41 的各 295 项测试和归档 self-test，见 `.cache/linux-314-free-threaded-debian-source-baseline/summary.json`。其扩展诊断 `.cache/linux-314-free-threaded-debian-extended-diagnostics/summary.json` 为 `completed`：两套原生审计和 52/64 KiB 场景通过，LSan 295 项测试及归档 self-test 完成，PMU 仍为 `EPERM`，没有发布或核心周期结果。

`.github/workflows/native-linux.yml` 的 `cpython-314-free-threaded-source-build-baseline` 作业使用同一固定输入，只执行 build-only 并上传证据；源包下载和哈希检查已在本地实测，远程作业尚未执行。APT 仓库、软件包版本和时间戳不固定，因此这里只声称来源输入绑定，不声称字节级可复现或独立供应链认证。

Arm64 可用以下显式仿真配置复现 build-only 功能基线，不能用于原生时序或微架构验收：

```bash
python scripts/linux_baseline.py \
  --output-root .cache/linux-314-arm64-v2 \
  --platform linux/arm64 \
  --base-image public.ecr.aws/docker/library/python:3.14-trixie
```

当前 GCC/Clang 各完成 281 项测试，独立归档 self-test 均返回 0；18 个清单文件及 AArch64 ELF 均已核验。父编排在 1800 秒超时，原始 `running` 摘要未改写，完成证据为 `.cache/linux-314-arm64-trixie-baseline-completion.json`。QEMU 机器审计独立摘要见 `.cache/linux-314-arm64-native-audit-verification-v2/summary.json`：两套两个模块的源码和机器违规均为 0，命令、镜像、工具、归档、ABI 和输出文件哈希均经回读验证。可用 `PYTHONPATH=src python scripts/arm64_native_audit.py --output-root <新的空目录>` 重现。Clang 的 7 个清理缺口另由 `analysis/native_dwarf.py` 通过 DWARF 类型、最近函数归属、栈位置、零来源、逐字节覆盖和受限路径核验；`valid` 的非连续字节和 `sum` 的固定 512 次单字节循环单独验证，错误与正常返回路径均到达清理块。补充证据不证明精确调用行、abort 时清理、所有秘密副本或恒定时间。历史失败记录未改写；原生周期、微架构和完整发布未覆盖；`ubuntu-24.04-arm` build-only 作业已配置，远程 CI 尚未实跑。

独立小栈诊断可用 `PYTHONPATH=src python scripts/arm64_small_stack.py --output-root <新的空目录>` 复跑，证据为 `.cache/linux-314-arm64-small-stack-verification-v1/summary.json`。当前 glibc 2.41/AArch64 运行时的 pthread 最小配置值为 131072 字节，52/64 KiB 在创建线程前返回 `EINVAL`，原 64 KiB 门槛未满足。GCC/Clang 的独立 128/192 KiB 场景均完成九项操作，并核验回调、精确栈范围、guard、输出一致性和实际原生哈希。该范围不是原门槛的替代、最小安全栈或高水位证明。x86 Linux 的 GCC/Clang 52/64 KiB 回归也均通过，见 `.cache/linux-314-x86-small-stack-regression-v1/summary.json`。

Arm64 的完整 LSan 实测在 ptrace 环境下失败，未得到正常泄漏报告。以下显式 no-LSan 入口不会自动降级；它要求并核验该失败证据，只覆盖 ASan/UBSan 功能诊断，且需要可用的 Docker/QEMU 和新的空输出目录：

```bash
PYTHONDONTWRITEBYTECODE=1 PYTHONPATH=src python scripts/arm64_sanitizer.py \
  --no-lsan \
  --lsan-failure-evidence .cache/linux-314-arm64-sanitizer-verification-v1/summary.json \
  --output-root <新的空目录>
```

目前 v1/v2 的 sanitized 构建返回 137；v3 的 ASan/UBSan 正控均返回 23 且标记齐全，外层构建命令中断而没有终态返回码。原 `interrupted.json` 保留该时点状态；后续失败记录显示测试返回 1，运行 318 项，记录 4 个失败、334 个错误、4 个跳过，归档 self-test 未完成。后续证据 `.cache/linux-314-arm64-asan-ubsan-no-lsan-verification-v3/post-interruption-failure.json` 核验 116 个候选文件哈希：320 个 ABI 拒绝对应已复现的导入遮蔽，13 个是只读临时目录错误；发布/脚本子进程 `-4` 的原因未确定，不能解释为 KEM 崩溃或安全结论。

已针对导入隔离和只读测试设施修复：构建辅助模块不再向 `sys.path` 注入根源码，并按固定目录保持 Python 源哈希绑定；13 个测试改用可写 `VCB_TEST_TEMP`，没有删减覆盖。构建和归档 self-test 前会原子保存 `running` 检查点，两个模拟硬中断回归确认不伪造终态或返回码。真实 Windows x64 build-only 的 349 项测试、归档 self-test 和冷加载均通过，见 `.cache/sanitizer-checkpoint-build-v1/build-summary.json`，但不替代 Arm64 实跑。Docker 健康检查仍超时，修复后的完整 Arm64 sanitizer 尚未重跑；`lsan_covered=false`，没有泄漏检测、发布或周期结论。

缺少 `.cache/lattice-estimator` 时，基线会在输出目录克隆并检出 `f31b86fe490ab11abb4a69efa13007583791e10a`，核验规范化 Python 源码后只读挂载到测试容器；重复运行复用依赖。已有工作区不会被重置或覆盖，commit 或内容不匹配会明确失败。源码清单同时保留原始 Git 状态与原始字节哈希，并单独记录仅行尾归一化后的 Git blob 比对，不能把文本差异掩盖成内容变更。

## 其他分析与限制

```bash
python analysis/dfr.py
python analysis/ind_cca_bound.py --output analysis/results/ind-cca.json
PYTHONPATH=src python -m analysis.kem_profile --output .cache/my-profile.json
```

`analysis/dfr.py` 是启发式模型，严格正确性上界使用 `analysis/correctness.py`。性能测试要求一个尚未使用的输出路径。 `analysis/ind_cca_bound.py` 仅用于历史对照，当前归约使用 `analysis/qrom.py`。

封装的 coins 与共享密钥 KDF 均使用原生派生；Python `randomness.py` 保留独立参考实现。原生 `select/finish` 的 `match` 仅接受整数 0/1，正常 FO 路径仍计算有效 KDF 和隐式拒绝后掩码选择。受控 C 临时缓冲区和 Sponge 使用后清理，但寄存器、CPython 临时对象和不可变 `bytes` 副本不因此获得完整擦除保证。

Windows 周期使用 `QueryThreadCycleTime`，Linux 使用逐线程 `perf_event_open(PERF_COUNT_HW_CPU_CYCLES)`；不把 RDTSC 的 TSC ticks 改称核心周期。无法取得真实核心周期、发生迁移或 Linux 计数器复用时明确失败。小栈覆盖 BCH、KeyGen、封装、解密、原生派生、有效/篡改解封装和拒绝路径，使用原生线程并核验 OS 栈属性；只声称实际测得的栈配置，不测高水位或其他编译器的最坏情况。Windows 52/64 KiB、Linux 普通及 free-threaded GCC/Clang 的 64 KiB 已通过；历史 Linux 32 KiB 未返回 Python 回调结果，不支持该测试配置，不能解释为算法安全或算法崩溃。

新版小栈诊断默认请求 52/64 KiB，记录回调进入、场景返回、结果入队及结构化失败；Linux 还在 join 前由父线程记录实际栈地址、大小和 guard。隔离签名发布的 Windows 52/64 KiB 两个真实 worker 均完成九项操作并通过 OS 栈及输出一致性核验，见 `.cache/release-orchestration-full-release-v1/releases/cpython-314-win-amd64/3c45a0d3d29ef9317d729c05f549e501/evidence/small-stack.json`。当前普通 Linux GCC/Clang 的 52/64 KiB 均已实测通过，见 `.cache/linux-314-extended-diagnostics-v6/{gcc,clang}/small-stack.json`。原 free-threaded 工具链的 64 KiB 通过、52 KiB 为 `callback-no-result-indeterminate`，保持未覆盖，见 `.cache/linux-314-free-threaded-extended-diagnostics-v2/{gcc,clang}/small-stack.json`；Debian free-threaded 的 52/64 KiB 均通过，见 `.cache/linux-314-free-threaded-debian-extended-diagnostics/{gcc,clang}/small-stack.json`。这些结果都不是栈高水位证明。

VCB 测试向量是项目生成的确定性 KAT，不冒充 NIST 向量；ML-KEM 基线使用保存并固定版本的 NIST ACVP 样例。历史 before/after 计时字节保持只读，新发布证据不覆盖旧结果。历史 CSV 路径只接受规定的 POSIX/Windows 相对写法，拒绝绝对路径、驱动器和 `..`；历史源码哈希守卫防止用当前实现覆盖旧基准。源码污点检查、有限周期统计、ASan/UBSan 诊断和本地发布均不构成独立安全审计或生产可用证明。

## 未覆盖与限制

- Linux 的 `perf_event_open` 实测仍返回 `EPERM`，完整 GCC 发布返回 1，未产生发布指针或周期 JSON；未增加权限，也未用 TSC 替代。普通 GIL 失败证据见 `.cache/linux-314-release-gcc-v1/gcc/failures/515e4bcfc38b45488fef099843bae93b/failure.json`，PMU 探针见 `.cache/linux-314-extended-diagnostics-v6/pmu-probe.json`。free-threaded 完整 GCC 发布也因 `EPERM` 返回 1，未产生 `current-cpython-314t-linux-x86_64.json` 或核心周期文件；117 个失败绑定文件已核验，见 `.cache/linux-314-free-threaded-release-gcc-v1/gcc-release-negative-verification.json`。
- 历史 Linux 32 KiB 未返回 Python 回调结果，属于不支持的测试配置，不宣称算法崩溃或安全。普通 x86-64 GCC/Clang 的 52/64 KiB 已通过；原 free-threaded 工具链只有 64 KiB 通过，52 KiB 未覆盖；Debian free-threaded 的 52/64 KiB 通过。AArch64/glibc 2.41 的 52/64 KiB 被 pthread 以 `EINVAL` 拒绝，原 64 KiB 门槛未满足；独立 128/192 KiB 场景通过不等于原门槛或最小安全栈通过。不能互相外推更小栈安全、算法崩溃或高水位。
- 普通 GCC ASan/UBSan/LSan 的 293 项测试及归档 self-test 已通过；原 free-threaded 工具链对应 292 项、Debian 对应 295 项测试及归档 self-test 也完成，正向控制均返回 23。仅 GCC 驱动构建阶段为 `detect_leaks=0`，测试与 self-test 为 `detect_leaks=1`，无 suppression。原生清理仍不覆盖寄存器、CPython 临时对象和不可变 `bytes` 的所有副本，LSan 不等于完整内存安全证明。Arm64 的完整 LSan 因 ptrace 运行时失败而未覆盖；ASan/UBSan 仅两个正控通过，完整构建、测试和归档 self-test 尚无通过结果。
- macOS 目前只有 build-only 实现、合成 Mach-O 头/负向测试和固定完整 SHA 的 CI 配置，真实 macOS/远程 CI 实跑未覆盖；其他微架构未覆盖。Arm64 具有 QEMU 功能证据和双编译器局部机器审计通过记录，仍不证明原生时序、恒定时间、完整内存安全或完整发布。Windows x86、CPython 3.14.10 已完成本地完整发布，其他 32 位平台未覆盖；free-threaded 完整本地原生发布只覆盖 Windows x64、CPython 3.14.10，Linux x86-64、CPython 3.14.8 仅完成功能基线、扩展诊断和 PMU 拒绝核验，其他平台 free-threaded 未覆盖。
- 局部污点审计、有限周期统计和内存诊断不是恒定时间、完整内存安全或生产安全认证。
