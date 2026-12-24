# VCB-KEM-1024 v0.4 与纯公钥 v0.5 本地技术评估记录

## 当前研究版本的验证状态

**本次没有签名发布，不得用于真实业务或生产系统。** 本轮包括 Windows 11 x64 和 WSL2 的 Debian 13 x86-64，均使用 CPython 3.14.8。旧发布、旧审查摘要和跨平台数据只覆盖各自历史快照。

| 本次检查 | 结果 |
|---|---|
| `python scripts/verify_research.py` | 228 项通过，包括计时记录复验、QROM 模型、PSK512/v1、纯公钥 v0.5、MLWE 混合计数、源码提取变更测试、契约、KAT、差分和标准对照。日志为 `.cache/research-platform.log` |
| `python scripts/verify_qrom.py` | Lean 4.24.0 从源码重编 71 个模块，检查 720 项声明。其中 63 项覆盖 C 校验与寻址、Python 位累加器、私钥切片、游戏等价和源码片段匹配。另有 5 项核对[实际字节游戏的条件数值界](pure-public-v5.md#实际字节游戏的条件数值界)，没有将数值前提列为已证事实。18 项对应[一段完整的密钥校验机器码](pke-formal.md#linux-gcc-密钥校验函数的机器码)。新增 27 项覆盖[三种编译器的算术指令](pke-formal.md#三种编译器的算术指令)。传递公理限于 `propext`、`Classical.choice`、`Quot.sound`。见[分项计数](qrom.md)和[报告](../analysis/results/qrom-lean.json) |
| BCH 纠错保证 | [`recover_bytes`](../formal/BCHRecovery.lean) 覆盖任意 16 字节消息的任意至多 16 位翻转。[`from_received`](../formal/BCHMemory.lean) 覆盖根标志写入、接收区复制和校正缓冲区。两项定理都针对 Lean 模型 |
| 源码提取 | [`scan_sound`](../formal/BCHSource.lean) 证明限定 GF 语法的扫描和解释结果。用原文件及其内存副本测试，原文件通过，变更约简常数、反向下标、根标志写入、Python 移位和重复定义均被拒绝 |
| C 子集内存契约 | [`CMemory.lean`](../formal/CMemory.lean) 证明带来源标识和固定边界的字节读取、写入帧、合法逐字节复制及写入循环性质。该模块明确限制在对象地址子集，未声称覆盖完整 C 语言或编译器语义 |
| 固定 XOF 契约 | [`xof_contract.py`](../analysis/xof_contract.py) 对 SHAKE256 域、输出长度和确定性向量做源码与运行时核验。`real_sampler_crosscheck.py` 与 Lean 在三端核对四组种子、64 个位置和 16,384 个系数，记录摘要为 `a3643b38b7cc98dc2e6c306e685f084089b6c72066c7b35cf3d81d01254e4202`。`XOFContract.lean` 和 [`xof_bridge.py`](../analysis/xof_bridge.py) 以显式 `epsilon_xof` 把固定实现连接到理想 XOF |
| MLWE 数值见证 | [`mlwe_bound_certificate.py`](../analysis/mlwe_bound_certificate.py) 固定 estimator 提交并重放 (84\alpha_4+\alpha_{88}=85\cdot2^{-256}) 的有理数边界。Estimator 输出仍是外部启发式见证，不自动成为 MLWE 证明 |
| v0.5 游戏与字节回放 | [具体界](pure-public-v5.md#直接从游戏计算损失)包含 84 个列转换、一次 88 行联合转换、三步 SHAKE 和单独计入的 SHA3 项。[公开回放](pke-formal.md#纯公钥游戏回放)核对 20 个字段共 264,832 字节。另以可控流核对 16 个矩阵位置的 4,096 个系数。[固定实例](../formal/V5Fixed.lean)采用已证明终止的矩阵采样，保留经典查询前缀和理想表换行界。938 个哈希输出共 75,267 字节，逐字核对 C 和 Lean 的轮表达式。[联合界](pure-public-v5.md#两阶段共用一次失败计费)对整张耦合表最多计费一次，不再另加固定实现的解码失败率。[字节入口回放](pke-formal.md#任意字节输入与密钥校验)另核对 7 个字段共 388,936 字节和 6 项校验失败。[条件乘积公式](pure-public-v5.md#从字节输入到条件失败率)给出理想表失败项的精确分解。[两种独立读取器](pke-formal.md#独立密钥读取循环)分别重编码完整公私钥，并执行四项错误输入核验。完整源码与机器码等价性仍待证明 |
| 纯公钥表游戏 | `imperfect_bound`、`planted_bound`、`joint_law`、`rejection_bound`、`ind_cca` 和 `adaptive` 从固定表复振幅执行、随机表交换和参考侧查询质量导出整体界。类型化 PKE 接口方程已接入抽象模型，MLWE 硬度和固定 XOF 距离仍是外部见证 |
| `python analysis/qrom.py` | [单次查询样例](../analysis/results/qrom.json)逐项复算，在平凡判定差输入下得到 \(1/2\) |
| `python analysis/psk_profile.py` | [可选 PSK512/v1 资源情景](psk.md)在独立秘密及理想预言机前提下通过数值复算。未作实机验证 |
| `python -B analysis/pure_public_v5.py --alpha4 2^-256 --alpha88 2^-256` | [纯公钥 v0.5](pure-public-v5.md)在显式 MLWE 见证下计入挑战前损失，结果仍是条件安全界 |
| `python -B analysis/mlwe_reduction.py --alpha4 2^-256 --alpha88 2^-256` | [84+1 MLWE 混合](../analysis/results/mlwe-pure-public-v5.json)和资源说明通过精确复算。`mlwe_bound_certificate.py` 另外固定 estimator 提交并记录外部数值见证 |
| `python -B analysis/implementation_contract.py` | [跨层外层契约](../analysis/results/pure-public-v5-contract.json)的 Python 调用点源码顺序、C 入口注册、运行时常量、源哈希及 Lean 声明和公理依赖通过核对 |
| `python -B analysis/implementation_contract.py --functional-only` | [独立功能记录](../analysis/results/pure-public-v5-functional.json)可在四份旧数值报告缺失时复验。完整核对仍会拒绝缺失报告 |
| `python -B analysis/pke_core_contract.py --check analysis/results/pke-core-semantics.json` | [PKE 核心语义证书](../analysis/results/pke-core-semantics.json)v3 绑定算术提取、128 个旋转因子和有限域乘法循环。独立重放 24,576 条算术事件、11,394 条编解码事件、57,776 条 BCH 记录，另核验原生扩展 KAT |
| `python analysis/verify_mlkem_acvp.py` | 240/240，四份原始文件的 SHA-256 与固定版本一致 |
| 此前归档 | 隔离构建 `.cache/research-checks-v1/vcb-kem.pyz`，自测通过，包内 Python 源码与添加 PSK 模块前的源码逐文件一致 |
| 此前原生代码 | `.cache/research-checks-v1/native-audit.json` 中两个模块的源码及机器代码检查均通过，仅限此次构建和工具覆盖范围 |
| 此前小栈 | `.cache/research-checks-v1/small-stack.json` 中 52、64 KiB 均通过 |
| 跨平台全套测试 | 637 项均有通过记录。Windows 631 项通过、6 项跳过。两套 Linux 分别 609 项通过、28 项跳过。见[运行说明](platform-checks.md)和[覆盖报告](../analysis/results/platform-coverage.json)。分别记录成功与跳过，按完整测试名取并集 |
| v0.5 完整调用 | 三套环境每套 128 轮，每轮四次公开测试调用。共 1,536 条计时，详见[v0.5 契约](../analysis/results/pure-public-v5-path-contract.json)。解封装拒绝只核对功能 |
| v0.4 公开向量重放 | Windows MSVC、Linux GCC、Linux Clang 各 128 轮，共 5,760 条。CSV、输出摘要、统计重放与 Lean 有限算术通过[契约](../analysis/results/side-channel-contract.json)关联 |
| 未覆盖 | 远程 CI、全套发布验收、独立安全评审、固定 SHAKE 的具体安全性以及生产环境 |

Windows 重放全仓发现时，进程内设置 `PYTHONPATH=src;.`、`PYTHONNOUSERSITE=1` 和 `PYTHONDONTWRITEBYTECODE=1`。`VCB_TEST_TEMP` 使用工作区内的 `.cache/test-temp-v05-side-channel-formal`，`TEMP`、`TMP` 使用已通过目录校验的 `%LOCALAPPDATA%\vcb-kem\test-temp-v05-system`。本次仅在测试进程的 `PATH` 末尾追加 `C:\Program Files\Git\ucrt64\bin`，签名测试使用临时测试身份。完整 PKE 证书比对日志为 `.cache/v5-ops-pke.log`。

`.cache` 路径只标识本机数据。[正确性证明](correctness.md)、[整数证书](../analysis/results/correctness-v04.json)和[性能样本](performance.md)可从项目文件直接查阅。下文所称的隔离完整签名发布及其工作目录均为历史记录。

## 1. 范围与验收边界

工作仅限 `D:\10`，不部署服务、不接入真实业务。目标是评估候选构造和参考实现，而不是证明其生产可用。审计记录严格区分四种状态：**源码中可见的实现变更**、**当前工作区的局部回归**、**绑定具体二进制的发布证据**、**真实远程平台或生产环境验收**。前一种状态不能自动推出后一种状态。

历史默认发布 `531a7d0c5a31089323d094e2fcc80030` 不得代表本轮源码。当前 `dist/current-<target-id>.json`、根启动器及其选择的发布必须在实际使用时回读：核对外部 trust anchor 下的 manifest+pointer 精确字节签名、清单文件哈希和 `evidence/source-snapshot.json`，不能仅凭路径、旧 release ID 或本文记录放行。本文不预填后续默认构建尚未产生的 release ID；隔离发布证据也不能自动转移给默认 `dist`。历史失败、日志、CSV、JSON 和发布目录均不得为取得“通过”而覆盖。

v0.4 用 32 字节 `G(a||m)` 导出 coins，使用 `H(m,c)` 作为有效密钥，用独立 `J(z,c)` 处理拒绝。[当前证明](qrom.md)逐项说明模拟器、查询预算及实现对应的证明义务。条件定理仍缺少非平凡的判定优势上界，未提供固定 SHA3/SHAKE 的安全证明。

### 1.1 本轮生产阻断修复的记录口径

本轮复核覆盖启动器应用完整性、原生加载路径竞争、小栈 worker 导入、清理长度审计、压缩噪声模型表述、Mach-O CPU subtype 和 CI Action 固定性。源码实现、负向回归和绑定候选二进制的隔离发布分别记录；任何一项都不自动构成真实远程平台或生产验收。

| 复核项 | 工程语义与证据边界 |
|---|---|
| 签名发布与根启动器 | 非 build-only 发布必须配置签名私钥、key ID 和外部 trust anchor；签名绑定 manifest 与 pointer 的精确字节及长度。启动器先认证发布，再从每用户 ACL 保护的快照执行应用，不能只靠同目录哈希建立信任。 |
| 原生扩展加载 | 原生加载使用哈希绑定的每用户受保护副本并复核实际加载身份。每用户目录及父目录 ACL、依赖 DLL 搜索策略和平台可信目录能力仍是信任边界，进程内加载锁本身不能阻止外部替换。 |
| 小栈 worker | 父进程辅助导入不得成为隔离 worker 顶层依赖，worker 必须从候选归档加载 KEM。真实 52/64 KiB 场景通过只覆盖本次 OS 核验的栈配置，不是栈高水位或其他平台证明。 |
| 清理审计 | 清理长度必须证明覆盖完整目标对象，机器证据还需核验零来源、逐字节覆盖和受限路径。局部源码/DWARF/反汇编检查不覆盖寄存器、CPython 对象副本、所有异常/abort 路径或完整内存安全。 |
| 压缩噪声模型 | 单变量支持集、均值和标准差可用于明确的敏感性模型，但不能据此声称已知实际联合环分布，也不能把 CBD 与量化误差当作无条件独立。估算器输出不是 MLWE 判定优势，严格 correctness 仍使用 `docs/ind-cca.md` 的消息无关确定性包络。 |
| macOS 与 CI 供应链 | Mach-O 检查包括 CPU type、base subtype 和 `MH_BUNDLE`；当前证据仅为合成头及负向测试。CI Action 必须固定完整提交 SHA，但配置固定不等于远程运行通过。 |

### 1.2 当前源码可见变更

| 项目 | 当前源码复核结论 |
|---|---|
| 签名与发布选择 | `scripts/build.py` 对非 build-only 强制 `VCB_RELEASE_SIGNING_KEY`、`VCB_RELEASE_SIGNING_KEY_ID`、`VCB_RELEASE_TRUST_ANCHOR`。`scripts/release_signing.py` 使用外部受保护 trust anchor 验证 RSA-PKCS1v15-SHA256，并绑定 manifest+pointer 的精确字节。根启动器从每用户 ACL 保护快照执行；`run_release.py` 拒绝用 `--pointer` 切换到非当前发布。 |
| 原生加载 | `src/vcb_kem/_native.py` 使用 `verified-per-user-copy`，核验可信目录、常规文件身份、内容哈希、实际加载路径和嵌入构建身份。可修改每用户目录或其父目录的同用户/管理员攻击者不在已证明防御范围内，伴随原生依赖也需独立受信搜索策略。 |
| 小栈 worker | `analysis/small_stack.py` 将 `analysis.platform_metadata` 延迟到父进程评估路径，worker 顶层不再依赖该包导入；隔离 worker 显式插入指定归档。 |
| 清理长度与 DWARF | `analysis/native_audit.py` 已检查 `sizeof` 或整数常量是否精确覆盖完整对象，并把源长度证明纳入机器审计；`analysis/native_dwarf.py` 的限定证据继续核验类型、栈位置、零来源、逐字节覆盖和路径。 |
| 压缩噪声模型 | `analysis/modern_attacks.py` 把原卷积标为人工独立均匀输入的标量敏感性实验，并另列固定线性项及零公钥固定消息的条件特例。条件特例不能外推到一般非零密钥，既有 Sage 结果不视为新模型重新估算。 |
| Mach-O CPU subtype | `scripts/build_native.py` 屏蔽 capability 位并检查目标允许的 base subtype；当前只有合成 Mach-O 头测试，不是实际 macOS 二进制或 runner 验收。 |
| CI Action 固定性 | 两个 `.github/workflows/` 工作流中的 Actions 均固定到具体完整 release commit SHA，版本标签仅为注释；未因此推断提交来源真实性或远程 CI 已通过。 |

### 1.3 已完成的隔离完整签名发布证据

本次可回读的本地技术验收位于 `.cache/release-orchestration-full-release-v1/`，目标为 Windows x64、CPython 3.14.8，release ID 为 `3c45a0d3d29ef9317d729c05f549e501`。结果摘要为 `.cache/release-orchestration-full-release-v1-output.json`，签名清单为 `release-manifest.sig.json`，其 SHA-256 为 `aa5c6745e193aa1f5087e688cd65a61148056def1c603c524b2106f3509d58a6`。该 release ID 只属于此隔离输出，不是后续默认 `dist` 的预定 ID。

| 检查 | 实际证据与边界 |
|---|---|
| 完整 unittest | `logs/unit-tests.txt` 记录 `Ran 440 tests`、`OK (skipped=5)`。 |
| 原生审计与源快照 | manifest 的 `native_audit` 和 `source_snapshot` 均通过，分别绑定 `evidence/native-audit.json` 与 `evidence/source-snapshot.json`；这是限定对象的局部诊断，不是完整机器安全证明。 |
| 真实核心周期 | `evidence/cpu-cycles.json` 通过，包含 2032 条记录，使用 `QueryThreadCycleTime` 的当前线程核心周期并核验目标 CPU；不是 TSC 替代或恒定时间认证。 |
| 小栈 | `evidence/small-stack.json` 的 52/64 KiB 两个真实 worker 均完成九项操作、回调三阶段和 OS 栈核验，输出一致；不是栈高水位证明。 |
| 启动与运行 | 候选根 launcher 和 `run_release.py` 的 self-test 均通过，冷加载记录两个原生模块均为 `verified-per-user-copy`。根 launcher 日志为 `launcher-self-test-3c45a0d3d29ef9317d729c05f549e501.txt`。 |

该证据绑定其 staging 时的源快照和二进制。后续文档或源码变化必须生成新的快照与签名，不能沿用本次 ID 冒充新默认发布。

### 1.4 本地签名、可信目录与生产信任根

本次 RSA 身份是为本地技术验收生成的临时身份，**不是生产信任根**。即使签名验证、可信目录、受保护快照和原生副本检查均通过局部验收，其结论也仅限于：在测试所选密钥、路径权限和威胁模型下，这些检查按代码执行。本地生成的密钥、自签名测试签名、测试 trust anchor 或 ACL 单元测试都不是生产供应链根已配置的证明。

生产供应链结论还需要独立确认信任根的生成与保管、私钥访问控制、公钥/证书的独立分发、密钥轮换与撤销、发布和回滚策略、各级目录及祖先目录的所有权/ACL、更新通道和 CI 来源证明，并验证攻击者不能同时替换验证器与其信任配置。缺少这些部署证据时，状态必须保持为**生产信任根未配置/未验收**。不得把本地签名或可信目录测试写成外部供应链认证。

当前新增 `vcb-release-trust-v2` 和 `scripts/key_lifecycle.py`，以代次、`active`/`revoked` 状态、受控激活及认证指针回滚覆盖本地技术演练。`docs/production-key-lifecycle.md` 给出保管、轮换、撤销和回滚策略及生产证据清单。该机制防止 stale 或同代次不同内容的误激活，不证明能够抵御同时改写信任配置与外部状态的攻击者；临时文件密钥演练也不是 HSM/KMS 验收。KEM 解封装私钥的持久化、版本化轮换、撤销、恢复和销毁仍未实现，不能由发布签名密钥演练替代。

本轮独立报告为 `.cache/key-lifecycle-acceptance-v1/key-lifecycle-acceptance.json`，SHA-256 为 `c5c2e94897f34ebd36d61c4259ae66ebca6f8e90fb141d909b79631860a37566`。14 项本地检查全部通过，临时私钥未保留，报告明确记录 `production_acceptance.status=blocked`。完整套件日志 `.cache/key-lifecycle-full-tests-v1.log` 记录 544 项测试、1 个失败和 38 个错误（6 项跳过）；新增的 4 项生命周期回归均通过，但整体套件不得记为通过。失败集中于同期引入的完整 v2 发布证据上下文及 Arm64 摘要校验，不能用此局部演练掩盖。

## 2. 源码和工具来源

| 项目 | 固定版本/摘要 | 核验状态 |
|---|---|---|
| VCB 参数 | `eta=1,du=11,dv=8` | 线格式及 KAT 保持该版本 |
| lattice-estimator | `f31b86fe490ab11abb4a69efa13007583791e10a` | 原始 Git 状态按宿主保留；规范化源码内容与 HEAD 一致 |
| 估算器 Python 源码聚合 SHA-256 | `11e545d87411c2a059921405decc097cc0cb78dd93400c72e01b8c119a117ff6` | 对 `estimator/*.py` 原始字节逐文件绑定 |
| 规范化 Python 源码聚合 SHA-256 | `89b0fe626e3732210c3b7dac482566e228e7022f6bc7bf1d162c9f0b0c590695` | 仅归一 CRLF 行尾后与 HEAD blob 逐文件一致 |
| Sage 平台镜像清单 | `sha256:4562582e9da21605ce1507932effb548d44888ed9e35ec768616049e6776391d` | 两个可访问镜像返回相同索引；逐层哈希校验 |
| Sage 镜像索引 SHA-256 | `310dfe23fc786f3a5a06a7b0387c60201ec79b32c0db941b7624505ee5edb565` | 两个镜像的索引字节一致 |
| 实际运行环境 | Sage 10.10；Python 3.12.3；SciPy 1.17.1 | 真实调用记录 `analysis/results/estimator-smoke.txt` |
| Linux CPython 源包 | 3.14.8；31,525,240 字节；SHA-256 `a65b20a728f169f4e66ae143f40b1bd3d33c38d770251663f627c9767b79b210` | 固定官方源包 URL 并核对哈希；未做独立签名验证，不是 Docker 官方 Python 镜像 |
| Linux CI 等效源码构建基础镜像 | Debian trixie；清单 SHA-256 `4c25275446ca371766b8b093c696782eabce06263fccacb8d5d813b3dc44b308` | `public.ecr.aws/docker/library/debian:trixie` 按摘要拉取并核验实际 RepoDigest、镜像 ID 和 amd64 平台；不是独立 registry 真实性证明，APT 内容不固定，非字节级可复现 |
| Linux 原生基线工具链 | GCC 13.3.0；Clang 18.1.3；x86-64 | 镜像 `vcb-kem-linux-314-source-baseline:local`，ID `sha256:d82d394d475a7335101c5507006b2d9d960d6f641c7d07180462f73849d51b2e`；摘要见 `.cache/linux-314-source-baseline/summary.json` |

上游镜像名为 `sagemath/sagemath:latest`，但执行材料固定平台摘要而不是浮动标签。官方 registry 在本机网络不可达，使用镜像获取内容；这不等于独立验证了官方签名或发布链。镜像、源码和运行命令的版本必须在结果文件中同时记录。

项目源码、测试、文档和向量由 `analysis/source_manifest.py` 生成哈希清单，输出到 `analysis/results/source-manifest.json`。最终验收时重新生成，不能以早期清单代表后续修改。

## 3. 参数、样本和正确性边界

- 一个公钥秘密列对应 `n=1024,m=1024` 的标量展平模型；84 列有不同秘密，不能合并为同秘密的 84 倍样本。
- 密文实际传输 1024 个 `u` 坐标和 168 个保留的 `v` 坐标，uncompressed 敏感性模型为 `m=1192`；ML-KEM 全 `v` 的 1280 对照不能赋给 VCB。
- 88 环样本联合 MLWE 只描述归约中的未压缩中间向量，含 22528 个系数，不等于实际传输量。
- 旧 22784 只保留为人工假想敏感性输入，不再称为实际归约可用样本。历史 Core-SVP 已按 1192 上限重算，最优参数和数值不变。
- 历史范数方法的消息无关包络给出 \(\delta_*=\mathbb E_K[\max_m p_{K,m}]\le D_{env}\approx2^{-159.981819457622}\)，覆盖逐密钥最坏消息及任意完整密钥 selector；旧固定消息参考值 `2^-142.993144704755` 不再作为 FO 输入。数值不是形式区间算术证书。

相关文件：`docs/spec.md`、`docs/security.md`、`docs/ind-cca.md`、`analysis/results/deterministic-correlation.json`、`analysis/results/core-svp-eta1.json`。

新的[正确性证书](correctness.md)给出同量词下的 \(2^{-342}\) 上界。两套本地整数计算逐项一致，尚未经独立同行评审。原审查摘要仅覆盖历史范数推导。

## 4. IND-CCA 归约审查

[QROM 主证明](qrom.md)覆盖单密钥、单挑战、挑战前后经典解封装的模型。[旧推导](ind-cca.md)第 6 至 10 节保留历史公式，未为量子匹配模拟充分计算反计算开销。

当前结论：

- 84+1 混合是条件式底层 IND-CPA 归约，不是额外的 FO 因子，也不是直接多目标攻击成本的扣减。MLWE 使用分布区分优势；不能与半中心猜比特优势混用而遗漏因子 2。
- 隐式拒绝路线不需要额外 γ-spread 条件；不能把其他定理的查询项混入。
- v0.4 使用 32 字节 `G(a||m)` 导出 coins，有效密钥直接为 `H(m,c)`，与 Jiang KEM-I 字面一致，不再使用 `Kbar`、独立 `H_c` 或组合 KDF。
- 先分离独立拒绝 `J`，再通过随机表置换匹配真实解封装。整个挑战列保持原样。公开模拟的每次 `H` 查询预留两次 `G` 和 184 条私有流访问。
- 三类种子放在同一个带标签的查询上处理，允许种子值相同。直接约束提取成功概率的平方根，最终种子项为 \(4TL\,2^{-128}\)。
- `analysis/qrom.py` 使用有理数和向上取整的平方根。`analysis/ind_cca_bound.py` 仅用于旧结果对照。
- 历史审查记录只覆盖旧公式。Lean 核验了条件组合，尚未构造实际游戏满足全部前提的机器证明，详见[范围表](qrom.md#7-机器证明的边界)。

## 5. 侧信道证据与修复

未修改实现的原始证据：

- `analysis/results/side-channel-before.csv`：1920 条计时记录，无样本剔除。
- `analysis/results/side-channel-before.json`：构造、环境、分支清单、统计和源码哈希。
- `analysis/results/side-channel-before-src/`：旧实现快照；其中 8 个受测源文件的 SHA-256 已全部与基线元数据匹配。

基线包括有效、等长伪随机无效、`u/v` 单比特篡改及可控 BCH1/16/17 的真实解封装路径，以及 BCH0/1/16/17 解码微基准。每个 KEM 类别 128 次、每个解码类别每块 128 次，随机交错执行；每次输出语义和摘要均通过。逐类计数、均值、中位数及 CSV 哈希已另行复核一致。

BCH16 微基准平均约 1.889 ms，BCH0 约 0.910 ms，差约 0.979 ms；标签置换检验达到 `1/4001` 的分辨率下限。完整解封装受约数百毫秒重加密和系统噪声影响，没有据此宣称恒定时间。秘密相关分支、提前返回和查表路径构成生产阻断信号，不要求先证明远程密钥恢复才可阻断。

历史 Python 修复保持线格式、消息及 `valid` 语义和 KAT 不变。GF 乘法、BM、Chien 搜索、编码和 PAM 使用固定工作量及掩码，不同解码路径的 Python GF 乘法调用数均为 27359，但调用数相等不等于恒定时间。该阶段数据保存在 `analysis/results/side-channel-after.csv` 和 `side-channel-after.json`，不覆盖旧证据；BCH0/BCH16/BCH17 均值分别为 30.854/31.906/32.448 ms，BCH16/BCH17 仍有显著残余差异。

当前原生修复将公开 BCH 编码、syndrome 和解码下沉到 `src/vcb_kem/_bch_native.c`：秘密核心使用固定宽度整数、公开循环界、固定大小数组和掩码，合法输入不在 Python 中按比特值短路。`scripts/build_native.py` 按解释器选择 ABI/架构并生成 Python/C 源与实际扩展的绑定清单；发布采用按目标暂存的不可变目录和原子指针，扩展放在真实 `.pyz` 旁并验证实际加载。缺失、过期或混版扩展明确失败而不回退，Python 固定工作量实现仅保留为私有测试参照。

历史 BCH 独立复测当时保存为 `analysis/results/bch-native-timing.csv` 和 `bch-native-timing.json`，这两个文件现已由本轮采样更新。以下数值仅对应旧快照。128 轮、每块每类 128 次，共 1024 条记录且语义全部正确；BCH0/1/16/17 均值为 0.280704/0.280094/0.280054/0.280049 ms，BCH1/16/17 相对 BCH0 的置换检验 p 分别约 0.8060/0.8293/0.8220，本轮未复现旧的显著差异。该结果与当时源码及实际二进制哈希绑定，但统计不显著不是恒定时间认证。

当前非 BCH 修复进一步将 PKE KeyGen、Encrypt/重加密、Decrypt、SHAKE 派生、采样、环运算、PAM/Gray、解密失败选择和 FO 最终选择下沉到必需的 `_pke_native` 扩展；封装的 `G(a||m)` 与 `H(m,c)` 也使用原生派生。`select/finish` 仅接受整数 0/1，不再使用 `PyObject_IsTrue`。Python 私有实现只作差分参照，缺失扩展明确失败。受控 Sponge 和秘密临时缓冲用后清理，但不据此宣称寄存器或 Python 对象副本被完整擦除。完整真实 `decaps` 复测使用 `analysis/pke_native_timing.py`，发布生命周期与核心周期证据由 `analysis/release_timing.py` 单独绑定。Python/原生边界、编译器与微架构、缓存、GC、内存安全和独立审计仍需生产审查。完整修复、统计和限制见 `docs/side-channel.md`。

`src/vcb_kem/randomness.py:1` 的延迟类型标注求值用于 Linux 可移植性。v0.4 另有消息绑定 KDF 和版本域变化；历史兼容守卫固定当时 KEM、randomness、params 的源码哈希，并逐类核对消息、接收码字、解码结果、有效标志、错误重量及测量语义，不再声称全部夹具摘要与 v0.2 相同。v0.2 计时记录保持只读；BCH 与完整非 BCH 路径分别复测，这些兼容性变化不混入历史 BCH 修复效果判断。

## 6. 攻击评估材料

维护版估算器使用独立 Sage 环境，不以历史 Core-SVP 脚本代替。原生 Windows 构建失败的必要日志保留在 `.cache/native-build-logs/`；失败的兼容头和不匹配库没有继续作为运行方案。镜像内容按固定清单逐文件校验后本地加载，不使用未验证镜像。

最终实际完成 7 个场景、115 次原生接口调用，覆盖 primal、dual、dual-hybrid、小秘密、BKW、Arora–Ge 和 Core-SVP 对照。原始记录为 `analysis/results/modern-attacks.txt`，结构化结果为 `modern-attacks.json`，解释见 `docs/attacks.md`。其中 2 项 dual-hybrid 输出因返回 `m=1024` 超过给定 `m=168` 被标为模型拒绝；压缩 BKW 的非零均值兼容性、均值中心化结果和样本不足异常链均单列。没有把这些输出换算成 MLWE 判定优势或 NIST 类别。

历史快照中的 `docs/mlwe-advantage.md`（当前工作区缺失）与 `analysis/mlwe_advantage.py` 另行给出精确 top-\(G\) 攻击优势下界，适用于 \(\alpha_4\) 和共享 \(r\) 的 \(\alpha_{88}\)，并覆盖 real 命中、uniform 误报及至多 \(4G\) 次环乘法的记账；精确结果位于 `analysis/results/mlwe-advantage.json`。这不是完整实现成本模型或非平凡安全上界，不能代入 \(84\alpha_4+\alpha_{88}\) 得出安全结论。

通用 LWE 展平模型不能声称已覆盖模格专用攻击、全部相关噪声攻击、最优批量多目标、失败增强攻击或物理量子门成本。上述未覆盖部分仍是安全评估限制，不以有限模型结果冒充完整密码分析。

`analysis/module_structure.py` 实际验证当前环的 128 个二次不可约因子及零因子示例，结果在 `analysis/results/module-structure.json`。这支持“当前环不是有限域”的审查，不是模格攻击成本估算。

## 7. 历史验收命令（依赖原工作区的分析工具）

在项目根目录使用 Python 环境；无第三方 Python 运行时依赖，构建两个必需原生扩展需要 C11 编译器。

```bash
export PYTHONDONTWRITEBYTECODE=1
python scripts/build_native.py
PYTHONPATH=src python -m unittest discover -s tests -v
python analysis/mlwe_advantage.py
python analysis/core_svp.py --sigma 0.7071067811865476 --output analysis/results/core-svp-eta1.json
python analysis/deterministic_correlation.py
python analysis/module_structure.py
python analysis/ind_cca_bound.py --output analysis/results/ind-cca.json
python analysis/verify_mlkem_acvp.py
python analysis/source_manifest.py
# 非 build-only 的本地技术签名示例；路径仅为占位，不是生产身份
export VCB_RELEASE_SIGNING_KEY=/c/protected/vcb-local/signing-key.pem
export VCB_RELEASE_SIGNING_KEY_ID=local-technical-identity
export VCB_RELEASE_TRUST_ANCHOR=/c/protected/vcb-local/release-keys.json
python scripts/build.py --output-root .cache/local-signed-release
python scripts/run_release.py --output-root .cache/local-signed-release self-test

VCB_SOURCE_ROOT=analysis/results/side-channel-before-src PYTHONPATH=src python analysis/side_channel.py --smoke
PYTHONPATH=src python analysis/bch_native_timing.py --smoke
PYTHONPATH=src python analysis/bch_native_timing.py
PYTHONPATH=src python analysis/pke_native_timing.py --smoke
PYTHONPATH=src python analysis/pke_native_timing.py

MSYS2_ARG_CONV_EXCL="*" docker run --rm --network none --volume "D:\10:/work:ro" --workdir /work localhost/vcb-sage:verified sage -python /work/analysis/verify_estimator.py
```

历史基线的 `--smoke` 不写入文件；当前原生完整复测分别只重写对应的 `bch-native-timing` 或 `pke-native-timing` 结果。旧 before/after 证据保持独立，历史 `side_channel_after.py` 拒绝在当前原生源码上运行。完整估算器命令和原始输出见攻击评估文档及 `analysis/results/`。修改前基线由源码快照和哈希绑定，不能用修复后的代码覆盖旧证据。

## 8. 当前限制与停止结论

- 条件归约已经闭合，精确 top-G 分析也只提供攻击优势下界；没有可用于安全归约的非平凡 MLWE 优势上界数值，仍不能给出非空的具体 IND-CCA 安全位数。
- 可编程 QROM、前缀一致理想 XOF 不是固定 SHA3/SHAKE 的标准模型证明。
- 不将参考 Python 实现或当前原生 BCH/PKE/FO 的有限本地证据称为完整恒定时间认证，也不将历史参考基准当作优化实现性能。
- 现有源码/机器审计、清理检查、小栈场景和消毒器结果不构成完整内存安全证据。
- 不将格估算器成本或压缩噪声敏感性模型当作 MLWE 判定优势或直接安全位数。
- ML-KEM 的历史 80/80 和新增 240/240 ACVP 只验证对照实现与样例的一致性。
- 本地子代理复核、脚本、mock、签名/可信目录测试和测量不等于独立生产审计或真实外部验收。

### 8.1 本轮当前源码的验收门

| 必须保留的门 | 当前可确认结论 |
|---|---|
| 当前源码与隔离候选发布 | 已在 `.cache/release-orchestration-full-release-v1` 完成 440 项测试（OK，skipped=5）、签名、原生审计、2032 条真实核心周期、52/64 KiB 小栈和启动/运行 self-test；这只是本地技术验收，详见第 1.3 节。 |
| 默认 `dist` 回读 | 不预填后续默认 release ID。每次使用默认发布都须回读当前 pointer、manifest、source-snapshot 并在外部 trust anchor 下验证精确字节签名；历史 `531a7d0c5a31089323d094e2fcc80030` 不得代表本轮。 |
| Arm64 sanitizer | 既有尝试存在 ptrace/LSan 失败、中断、构建终止及未完成 self-test 等问题；Windows 或 QEMU 的其他检查不能替代。保持**未通过/未验收**。 |
| 真实 macOS | 源码目标处理、工作流配置及 mock/负向单元测试不是 Apple 硬件或真实 macOS runner 结果。保持**未验收**。 |
| 远程 CI | 固定 Action 提交及 workflow 语法检查只说明配置变化；未取得当前修订的真实远程运行记录。保持**未验收**。 |
| Linux PMU | 既有实测为 `EPERM`，未获得目标 CPU 核心周期发布证据；不得以 TSC、模拟值或其他平台数据替代。保持**未通过**。 |
| 更多微架构与完整侧信道 | 有限 Windows/Linux/x86/AArch64 结果不能外推到其他编译器、CPU、缓存和微架构效应。保持**未覆盖/未验收**。 |
| 生产供应链信任根 | 本地哈希、签名或可信目录实现不构成生产信任根配置证明。保持**未配置/未验收**。 |
| 生产密钥保管、轮换、撤销及回滚 | v2 信任策略、激活和签名指针回滚已有本地真实 RSA 演练及负向回归；HSM/KMS、双人审批、独立分发、真实生产轮换/撤销/回滚证据未提供，KEM 解封装私钥持久化生命周期未实现。保持**生产不通过**，详见 `docs/production-key-lifecycle.md`。 |

### 8.2 历史及限定范围证据

下表保留既往工程和平台记录。每份结果只对其绑定的源码、二进制、解释器和平台有效，**不自动覆盖本轮修复，也不得拼接成当前完整发布通过**。

| 检查 | 结果与证据 |
|---|---|
| 历史完整单元测试 | 修改前 Windows x64 CPython 3.14.8 全套件执行 349/349（1 项按平台跳过），日志 `.cache/sanitizer-checkpoint-final-tests-v1.log`；历史 Windows x86 CPython 3.14.10 完整发布执行 277/277；更早普通 GIL 和 free-threaded 完整发布各执行 273/273。复现命令须另加 `PYTHONDONTWRITEBYTECODE=1`，并使用 `PYTHONPATH=src`。历史 Linux 普通 GCC/Clang 基线各 274/274（4 项按平台跳过），摘要 `.cache/linux-314-source-baseline-v3/summary.json`；历史 Linux free-threaded GCC/Clang 基线各 291/291（4 项按平台跳过），摘要 `.cache/linux-314-free-threaded-source-baseline/summary.json`；这些数字均不是本轮当前源码结果 |
| ML-KEM 基线 | 三组参数合计 240/240 ACVP 用例通过，`analysis/results/acvp.json` |
| 历史 Windows 构建与原子发布 | 历史发布 `531a7d0c5a31089323d094e2fcc80030` 不得代表本轮；当前默认指针必须按第 1 节回读验证。既有普通 GIL 独立输出 `.cache/development-windows-gil-release-v2` 的发布 `29a8ebe0667205baac22a4326ac62c5f` 在其当时源码上完成候选启动器 self-test 和 `verify_release`，根启动器及 `run_release.py` 均通过；指针失败恢复旧启动器和普通 GIL 旧发布兼容均有回归测试。完整 argv、目标 probe、源码和二进制哈希见该发布的 `release-manifest.json`；这些历史结果不替代第 1.3 节的隔离签名发布或后续默认发布验收 |
| Linux 基线与发布边界 | 复用的普通 GIL 基线使用 GCC 13.3.0、Clang 18.1.3、CPython 3.14.8，各执行 274 项测试并通过，保留 `-Werror`，见 `.cache/linux-314-source-baseline-v3/summary.json`。最新真实扩展诊断 `.cache/linux-314-extended-diagnostics-v6/summary.json` 完成两套原生审计和 52/64 KiB 小栈、GCC ASan/UBSan/LSan 293 项测试及归档 self-test；正向控制返回 23，产品测试和 self-test 均 `detect_leaks=1`，仅 GCC 驱动构建阶段为 `detect_leaks=0`，无 suppression。普通旧元数据缺少 GIL 字段时仍要求两个原生 target 为 `false`，free 模式要求显式 `true`；v6 使用基线绑定的不可变镜像 ID。PMU 实测仍为 `EPERM`，完整 GCC 发布返回 1、没有发布指针或周期 JSON；已通过的小栈和审计保留在 `.cache/linux-314-release-gcc-v1/gcc/failures/515e4bcfc38b45488fef099843bae93b/failure.json`。扩展诊断和证据上传已配置到 `.github/workflows/native-linux.yml`，远程 CI 尚未实跑；未增加权限或用 TSC 替代 |
| Linux free-threaded 基线与发布边界 | 独立 `--disable-gil` 源码工具链的 CPython 3.14.8、GCC 13.3.0、Clang 18.1.3 各执行 291 项测试（4 项按平台跳过），冷进程并发及实际 `gil_enabled=false` 已核验，SOABI 为 `cpython-314t-x86_64-linux-gnu`。`.cache/linux-314-free-threaded-extended-diagnostics-v2/summary.json` 为 `completed`：GCC/Clang 两套原生审计违规计数均为 0，64 KiB 通过，52 KiB 回调未完成而保持未覆盖，不归因于算法崩溃或安全。LSan 292 项测试及归档 self-test 完成，正向控制返回 23，仅驱动构建阶段 `detect_leaks=0`，测试与 self-test 为 `detect_leaks=1`，无 suppression。PMU 实测 `EPERM`；完整 GCC 发布返回 1，117 个失败绑定文件哈希已核验，未生成 free Linux 发布指针或核心周期文件，见 `.cache/linux-314-free-threaded-release-gcc-v1/gcc-release-negative-verification.json`。初次 Clang 审计失败保留在原目录，未改写；未提权、未使用 TSC，远程 CI 未实跑 |
| Linux free-threaded CI 等效基线与诊断 | 固定 Debian trixie 清单构建 CPython 3.14.8，实际为 glibc 2.41、GCC 14.2、Clang 19.1.7；`gil_disabled=true`，SOABI 为 `cpython-314t-x86_64-linux-gnu`，两套 build-only 各执行 295 项测试（4 项按平台跳过）并完成冷进程并发和归档 self-test，见 `.cache/linux-314-free-threaded-debian-source-baseline/summary.json`。`.cache/linux-314-free-threaded-debian-extended-diagnostics/summary.json` 为 `completed`：两套原生审计违规计数均为 0，52/64 KiB 均通过；LSan 295 项测试及归档 self-test 完成，正向控制返回 23，仅驱动构建阶段 `detect_leaks=0`，测试与 self-test 为 `detect_leaks=1`，无 suppression。PMU 为 `EPERM`，不具备发布资格，不产生核心周期结果。`.github/workflows/native-linux.yml` 已配置对应 build-only 作业，源包下载及哈希检查在本地实测；远程 CI 未实跑，APT 内容不固定，不声称字节级可复现或独立供应链认证 |
| Arm64 仿真功能与局部机器证据 | CPython 3.14.9、GCC 14.2.0、Clang 19.1.7 的 `linux/arm64` 仿真 build-only 各完成 281 项测试，独立 GCC/Clang 归档 self-test 均返回 0。两份 build-summary 和 18 个清单文件全部经哈希和 `aarch64` ELF 核验，证据为 `.cache/linux-314-arm64-trixie-baseline-completion.json`。父编排在 1800 秒超时，原始 `running` 摘要未改写，完整基线编排未完成。另在 QEMU 中执行机器审计：独立摘要 `.cache/linux-314-arm64-native-audit-verification-v2/summary.json` 的两个模块源码和机器违规均为 0，命令、镜像、工具、归档、ABI 和输出文件哈希均经回读验证；可用 `PYTHONPATH=src python scripts/arm64_native_audit.py --output-root <新的空目录>` 重现。Clang 的 7 个清理缺口由 `analysis/native_dwarf.py` 通过 DWARF 类型、最近函数归属、栈位置、零来源、逐字节覆盖及受限路径补齐；`valid` 的非连续字节和 `sum` 的固定 512 次单字节循环单独核验，错误与正常返回路径均到达清理块。补充证据不保证精确调用行、abort 时清理或所有秘密副本，不构成完整发布、恒定时间或生产认证。以上仅为局部诊断，不宣称原生时序或微架构覆盖；限定小栈结果见下行。`ubuntu-24.04-arm` build-only 作业已配置，远程 CI 尚未实跑 |
| Arm64 小栈与 x86 回归 | `analysis/small_stack.py` 将 ctypes 声明限定于 64 位小端 glibc x86-64/AArch64 并记录实际 `abi_scope`。当前 CPython 3.14.9/glibc 2.41 AArch64 镜像的 pthread 最小配置值为 131072 字节，GCC/Clang 的 52/64 KiB 均在创建回调线程前返回 `EINVAL`，原 64 KiB 门槛未满足。独立 128/192 KiB 场景均完成九项操作，父线程核验精确栈范围和 guard，并校验回调三阶段、共享/拒绝输出及实际原生哈希。`.cache/linux-314-arm64-small-stack-verification-v1/summary.json` 已回读验证，可用 `PYTHONPATH=src python scripts/arm64_small_stack.py --output-root <新的空目录>` 复跑；该独立范围不替代原门槛，不证明最小安全栈或高水位。x86 Linux GCC/Clang 52/64 KiB 回归也通过，见 `.cache/linux-314-x86-small-stack-regression-v1/summary.json`；没有发布或 PMU 结论 |
| Arm64 sanitizer、后续失败与测试隔离 | 完整 LSan 尝试的正控实际返回 23，但在 ptrace 环境下发生致命错误，未产生正常泄漏报告；`.cache/linux-314-arm64-sanitizer-verification-v1/summary.json` 为失败，不是 KEM 崩溃证明。no-LSan 的 v1/v2 构建返回 137；v3 的 ASan/UBSan 正控均返回 23 且标记齐全，外层构建命令中断而没有终态返回码。中断后又产生失败记录：318 项测试、4 个失败、334 个错误、4 个跳过，归档 self-test 未完成。`.cache/linux-314-arm64-asan-ubsan-no-lsan-verification-v3/post-interruption-failure.json` 核验 116 个候选文件哈希并保留原 `interrupted.json`；320 个 ABI 拒绝对应已复现的导入遮蔽，13 个为只读测试目录错误，发布/脚本子进程 `-4` 原因未定。日志无 ASan/UBSan 缺陷标记不等于安全。修复后构建辅助模块不再向 `sys.path` 注入根源码，直接读取纯函数契约并保持源哈希绑定；13 个测试改用可写 `VCB_TEST_TEMP`，未删减覆盖。构建和归档 self-test 前会原子保存 `running` 检查点，两个模拟硬中断回归通过，不伪造终态或返回码。真实 Windows x64 build-only 的 349 项测试、归档 self-test 和冷加载通过，见 `.cache/sanitizer-checkpoint-build-v1/build-summary.json`，但不替代 Arm64 实跑。Docker 健康检查仍超时，未重跑完整 Arm64 sanitizer，没有泄漏检测、发布或周期结论 |
| macOS build-only 实现 | 严格 `macosx-<版本>-x86_64/arm64` 目标、Apple Clang `-bundle -undefined dynamic_lookup` 和目标专用薄 `MH_BUNDLE` 已实现；CPU type/subtype、fat 文件、错误位数及类型的证据仅为合成头与负向测试。原生审计、周期、小栈和完整发布未覆盖；`.github/workflows/native-macos.yml` 已配置 Intel `macos-15-intel` 和 Arm64 `macos-15` build-only 作业，按运行器架构检查证据归属。远程状态查看 [GitHub Actions](https://github.com/beijingwahw/VCB-KEM/actions/workflows/native-macos.yml) |
| 参数完整性 | 实测 Clang `CCC_OVERRIDE_OPTIONS=+-O0` 会在显式 `-O2` 后追加 `-O0`。现于编译器探测前拒绝该变量、`GCC_SPECS` 及 MSVC 隐式选项变量，Clang 显式使用 `--no-default-config`；真实 Clang/GCC 拒绝测试通过。成功构建的完整 argv 和相关环境保存在原生清单中 |
| 原生污点与清理 | MSVC、GCC、Clang 历史报告各两个模块的源码违规和机器码违规均为 0。新增 `keccak_permute` 的 `temporary/current` 和 `decrypt_core` 的 `valid/all_valid` 必需约束后，普通 GIL 发布 `29a8ebe0667205baac22a4326ac62c5f`、free-threaded 发布 `da1a6ab9d5ce07f1221fdc7440a7f69b` 以及前述 Linux x86-64 的当前 GCC/Clang 均通过源码和实际机器审计；Linux 证据为 `.cache/linux-314-extended-diagnostics-v6/{gcc,clang}/native-audit.json`。Linux free-threaded 两套审计也为零违规，见 `.cache/linux-314-free-threaded-extended-diagnostics-v2/{gcc,clang}/native-audit.json`；其中 `public_cpython_refcount` 只识别完整受限的 free-threaded `Py_DECREF` 指令序列，不是 CPython 内部或秘密内容的安全证明。Windows x86 的 `014c:x86` 审计也通过，见 `.cache/runtime-development/win32-release-v1/releases/cpython-314-win32/1e053d15461cabf7cdd4970b599534ba/evidence/native-audit.json`。这是限定对象的局部诊断，不是完整机器污点证明 |
| 小栈与内存 | 普通 GIL 发布 `29a8ebe0667205baac22a4326ac62c5f`、free-threaded 发布 `da1a6ab9d5ce07f1221fdc7440a7f69b` 和 Windows x86 发布 `1e053d15461cabf7cdd4970b599534ba` 的 52/64 KiB 均完成九项操作并核验回调及原生哈希。当前 Linux x86-64 GCC/Clang 的 52/64 KiB 也通过，父线程实际栈地址、大小和 guard 已记录，见 `.cache/linux-314-extended-diagnostics-v6/{gcc,clang}/small-stack.json`；历史 32 KiB 不支持，不外推安全或崩溃。原 free-threaded 工具链的 64 KiB 通过、52 KiB 为 `callback-no-result-indeterminate`，保持未覆盖，见 `.cache/linux-314-free-threaded-extended-diagnostics-v2/{gcc,clang}/small-stack.json`；Debian free-threaded 的 52/64 KiB 均通过，见 `.cache/linux-314-free-threaded-debian-extended-diagnostics/{gcc,clang}/small-stack.json`。不同工具链不能互相外推更小栈安全、算法崩溃或高水位。当前普通 GCC ASan/UBSan/LSan 293 项测试及归档 self-test 通过，正向控制返回 23，见 `.cache/linux-314-extended-diagnostics-v6/sanitizer-gcc.json`；free-threaded 两套工具链分别完成 292 和 295 项消毒测试。仅 GCC 驱动构建阶段 `detect_leaks=0`，测试及 self-test 为 `detect_leaks=1`，无 suppression。不测栈高水位，不声称完整内存安全 |
| 32 位与 free-threaded 边界 | 隔离 CPython 3.14.10 x86 完整发布 `1e053d15461cabf7cdd4970b599534ba` 通过，包含 277 项测试、`014c:x86` 机器审计、2032 条真实核心周期、52/64 KiB 小栈和两种 self-test；独立指针为 `.cache/runtime-development/win32-release-v1/current-cpython-314-win32.json`。真实 CPython 3.14.10 free-threaded 完整发布 `da1a6ab9d5ce07f1221fdc7440a7f69b` 通过，包含冷进程并发首载、共享不可变输入和不重新启用 GIL 的检查，独立指针为 `.cache/runtime-development/freethreaded-release-v2/current-cpython-314t-win-amd64.json`。Linux x86-64、CPython 3.14.8 free-threaded 仅完成上述功能基线、扩展诊断和 PMU 拒绝核验，不是完整发布。早期 build-only 和拒绝证据保留，其他 32 位平台及其他平台 free-threaded 未覆盖 |
| Sage/估算器 | 真实调用通过；7 个场景、115 次原生调用、2 项模型拒绝，`analysis/results/modern-attacks.json` |
| 侧信道与周期 | v0.2 前后各 1920 条历史记录保持不变。早期原生 BCH 1024 条、PKE/FO 896 条结果仍绑定各自历史二进制。Windows 逐发布测量为 2032 条，全部输出语义正确，使用目标 CPU 当前线程核心周期，数值见 `docs/performance.md` 和发布证据。Linux 无 PMU 权限，不补造周期结果；不是恒定时间认证 |
| 历史路径与证据保护 | 历史 CSV 只接受规定的 POSIX/Windows 相对路径并核验哈希，拒绝绝对路径、驱动器及 `..`；历史源码守卫防止当前实现覆盖旧结果，原 JSON/CSV 字节未改 |
| 归约 | 当前[条件归约与验证范围](qrom.md)取代旧公式。`analysis/results/ind-cca-review.md` 仅为历史记录 |
| 源码摘要 | 文件级和聚合哈希由 `analysis/results/source-manifest.json` 记录，最终修改后重新生成 |

**停止结论：隔离完整签名发布的本地技术验收已通过，但生产结论保持不通过。** 该结论只覆盖第 1.3 节绑定的源快照、二进制和 Windows 目标；后续默认 `dist` 必须重新回读并验证，不得硬编码隔离 release ID。不得把归约闭合或 top-G 攻击下界等同于非空安全估算；缺少可用于安全归约的非平凡 MLWE 优势上界数值、固定 SHA3/SHAKE 标准模型证明、完整恒定时间、完整内存安全和独立生产审计仍是阻断项。Arm64 sanitizer 尚未验收；真实 macOS 和当前修订的远程 CI 尚未实跑，Mach-O 仍只有合成头证据；Linux PMU 仍为权限拒绝；更多微架构未覆盖。历史 Windows x86/free-threaded 发布和 QEMU 局部审计不得外推到这些缺口。本地临时 RSA 身份、可信目录或启动器快照即使通过本地技术验收，也不证明生产供应链信任根已配置；密钥代次、轮换、撤销及回滚的本地演练同样不替代 HSM/KMS、独立分发和真实生产证据。不得以 Core-SVP、测试通过、统计不显著、局部反汇编、mock 或子代理复核强行放行。本文不声称新的安全强度、独立生产审计或生产可用。
