# VCB-KEM-1024 侧信道本地评估

## v0.5 公开测试密钥的端到端耗时

本次在三套环境中分别预热 4 轮，再执行 128 轮完整调用。下表给出本地耗时中位数，单位为毫秒。测量顺序固定，各平台共享物理宿主，不能从这些数字推断不同编译器之间的因果关系。

| 目标 | 封装，含系统随机源 | 解封装 | 从种子重建后解封装 | 确定性封装 |
|---|---:|---:|---:|---:|
| windows-msvc | 0.5756 | 4.2276 | 7.1475 | 0.5753 |
| linux-gcc | 0.6293 | 4.0733 | 7.2395 | 0.6297 |
| linux-clang | 0.6176 | 4.1679 | 6.6570 | 0.6197 |

[采集器](../analysis/v5_paths.py)使用项目的公开测试密钥，调用未替换随机源的 `encaps`。每轮对其密文调用 `decaps` 和 `decaps_from_seed`。计时之外核对密文重加密与 SHA3、SHAKE 输入格式，再执行同一消息的 `encaps_deterministic`，核对密文和共享密钥。已知答案中的拒绝分支单独测试功能。这里只记录成功调用的总耗时，没有按秘密值分组，也没有进行侧信道泄漏判定。每轮内的调用共用密文，四个读数不能算四个独立输入。

[本次契约](../analysis/results/pure-public-v5-path-contract.json)绑定 384 份公开测试密文和 1,536 次调用。原始 CSV 分别来自 [Windows](../analysis/results/pure-public-v5-paths.csv)、[GCC](../analysis/results/linux-gcc/pure-public-v5-paths.csv) 和 [Clang](../analysis/results/linux-clang/pure-public-v5-paths.csv)。不得将业务密文或密钥用于这套公开记录。重放时，Python 逐轮验证对应关系和输出摘要，同时重新计算所有统计量。重放不重建随机源或历史耗时。Lean 从读数列表计算数量、极值约束与总和，并核对导出的输出不匹配次数。采样、CSV 解析和从记录到 Lean 文本的转换仍属于外部计算。[复验顺序](platform-checks.md)包含重新采集和只读检查两种流程。

## 早期版本与 v0.4 记录

状态：**历史 Python 固定工作量路径存在显著 BCH 残余时序差；当前 BCH 与 PKE/FO 核心已改为必需的固定宽度原生路径。早期原生微基准和当前逐发布核心周期结果分别与所测二进制绑定。仍不称为恒定时间实现，Python/原生边界、编译器、微架构、内存安全和独立审计仍有生产阻断风险。本文只是本地技术评估，不是独立生产审计，也不证明远程密钥恢复可行。**

第 1–5 节记录 v0.2 及历史 Python 修复阶段的测量，第 6、7 节记录早期原生复测，第 8 节记录当前跨编译器核验与发布边界。v0.4 改为 32 字节 `G` coins 和直接 `H(m,c)` 有效密钥，并改变版本域，密钥、密文和共享密钥摘要随版本改变，因此旧数字不冒充当前重新测量。历史兼容守卫固定当时源码哈希，并继续逐类比较消息、接收码字、解码结果、有效标志、错误重量及测量语义；不再声称全部摘要与 v0.2 相同。当前证据只覆盖明确记录的平台、编译器和逻辑 CPU，完整系统及未测微架构仍需独立时序评估。

## 1. 测量对象与方法

测量覆盖真实 `decaps`，包含格式检查、PKE 解密、两块 BCH、消息哈希、完整重加密、密文比较以及有效 KDF 或隐式拒绝。微基准直接测量真实 `decode_block`。使用 `time.perf_counter_ns`，预热后按轮次以固定种子随机交错各类别；不在计时区间做输出哈希、文件写入或统计。

类别：

- 有效确定性封装；等长确定性伪随机无效密文；`u` 和 `v` 的单比特篡改。
- 两块均为 1、16、17 位信道错误的端到端密文。可控构造保持合法密文的 `u`，由秘密钥计算各层内积，并搜索 `v`，使真实解调得到指定接收字。
- BCH0/1/16/17 的直接解码微基准。BCH0 不强加为有效 KEM 的假设；本次有效密文两块实际信道错误均为 0。

每个 KEM 类别 128 次，每个解码类别每块 128 次；每阶段共 1920 条原始记录。全部输出语义和摘要匹配，没有异常或样本剔除。每个比较进行 4000 次固定种子标签置换，add-one p 值分辨率为 `1/4001≈0.00024994`。Welch 尾部使用正态近似，不冒充精确 Student-t 结果；未做多重比较校正。

局限：一个确定性密钥、固定密文、一个进程和一台 Windows/CPython 机器。无法覆盖密钥群体、其他硬件、功耗/电磁、缓存攻击或远程利用条件。前后顺序运行的系统负载不同，直接比较是描述性的，不是配对的因果实验。测量不显著不等于恒定时间，显著也不自动量化可利用性。

## 2. 证据、源码和复现

| 阶段 | 原始记录 | 统计和元数据 | 源码绑定 |
|---|---|---|---|
| 修复前 | `analysis/results/side-channel-before.csv` | `analysis/results/side-channel-before.json` | `analysis/results/side-channel-before-src/` 的 8 个源文件哈希均匹配 |
| 历史 Python 修复后 | `analysis/results/side-channel-after.csv` | `analysis/results/side-channel-after.json` | 当时源码哈希和单独的可移植性记录 |
| 当前原生 BCH | `analysis/results/bch-native-timing.csv` | `analysis/results/bch-native-timing.json` | 当前包装、C 源码、构建脚本及实际加载二进制 SHA-256 |

两个历史阶段均已另行核验：各 1920 条记录的输出语义、逐类计数、均值、中位数和 CSV SHA-256 与 JSON 一致。当前原生阶段为 1024 条微基准记录。旧 CSV/JSON 没有被后续运行覆盖。

历史基线 smoke 会验证旧源码快照，且不写文件：

```bash
VCB_SOURCE_ROOT=analysis/results/side-channel-before-src PYTHONPATH=src python analysis/side_channel.py --smoke
```

当前原生 BCH smoke 与完整微基准：

```bash
python scripts/build_native.py
PYTHONPATH=src python analysis/bch_native_timing.py --smoke
PYTHONPATH=src python analysis/bch_native_timing.py
```

完整当前测量只重写 `bch-native-timing` 文件，不覆盖历史 before/after。`side_channel_after.py` 已固定为历史 Python 阶段并拒绝在当前原生源码上运行，防止生成名称和实现不一致的证据；基线脚本同样拒绝在未校验源码上伪装成旧实现。

## 3. 历史 Python 阶段的最终时序结果

### 3.1 BCH 解码微基准

下表的 before/after 来自不同顺序运行；`after−BCH0` 是同一 after 运行内的均值差，不是 before/after 配对差。时间为毫秒。

| 类别 | before 均值 | after 均值 | after−BCH0 | after 置换 p | after 正态近似 p |
|---|---:|---:|---:|---:|---:|
| BCH0 | 0.910 | 30.854 | — | — | — |
| BCH1 | 1.532 | 30.867 | +0.013 | 0.9743 | 0.9762 |
| BCH16 | 1.889 | 31.906 | +1.052 | 0.0280 | 0.0262 |
| BCH17 | 1.006 | 32.448 | +1.594 | 0.00125 | 0.00134 |

修复前 BCH16 相对 BCH0 的平均差约为 0.979 ms。最终 after 仍有 BCH16 和 BCH17 的显著残余时序差，**不能称为时序齐平或恒定时间**。BCH1 本轮不显著不构成反面证明。

固定工作量使单次解码达到约 30 ms，是明确的性能折衷，不是免费的安全改进。不同运行的负载、解释器特化和缓存状态可影响数值，因此不能把这些数字外推到其他环境。

### 3.2 完整解封装

| 类别 | after 均值 (ms) | after 中位数 (ms) | 对 valid 的置换 p |
|---|---:|---:|---:|
| valid | 316.040 | 311.145 | — |
| random-invalid | 316.089 | 313.777 | 0.9908 |
| tampered-u | 315.378 | 314.554 | 0.8313 |
| tampered-v | 314.657 | 311.849 | 0.6398 |
| BCH1 | 314.935 | 311.004 | 0.7171 |
| BCH16 | 318.269 | 318.772 | 0.4659 |
| BCH17 | 312.494 | 311.906 | 0.2542 |

本轮完整路径比较均不显著。约数百毫秒的 FO 重加密和系统噪声会掩盖较小的解码差异，**这些结果不推翻微基准和静态路径所揭示的风险**。

## 4. 历史 Python 阶段已实施的修复

- 历史 Python `bch._gf_multiply / _gf_divide`：GF 乘法使用固定 8 轮 mask/XOR；除法使用固定轮数的 `a^254` 求逆，消除零操作数提前返回和秘密 log 表索引。直接调用的零分母异常保持。
- 历史 Python `bch._encode_full`：系统编码固定执行 131×125 轮，以消息位 mask 替代消息位分支。
- 历史 Python `bch._error_locator`：BM 固定 32 步、33 系数；discrepancy、degree、shift 和 locator 更新使用掩码，不使用秘密切片或秘密目的地址。
- 历史 Python `bch._locator_roots`：Chien 搜索固定 255 个位置、33 系数，以固定 flag 数组代替按根数量增长的列表。
- 历史 Python `bch.decode_block`：每个合法长度输入均完成 BM、根搜索、校正、校正后 syndrome 和重编码，最后选择解码消息或全零，不再按错误路径提前返回。
- `src/vcb_kem/modulation.py:8`：Gray 和 PAM 电平使用公开算术；`demodulate` 固定评估 8 个候选并保持最近距离和较低索引并列决胜语义。

历史 Python 不同解码路径均为 27359 次 GF 乘法调用。测试还包括 0/1/16/17、超半径、全零/全一、系统模式、随机接收字、误纠正、degree 0..32、全部 65536 个 GF 乘积以及独立参考解码差分。这些检查的是功能和工作形状，**不是恒定时间证明**。

`src/vcb_kem/randomness.py:1` 另外延迟非公开 `hashlib._Hash` 类型标注的求值，解决 Linux 容器导入失败。此可移植性修改不改变算法、消息、KAT 或线格式，已在 after 元数据中单独记录。

## 5. 历史 Python 阶段仍未解决的生产阻断项

- 最终 BCH16/BCH17 微基准仍存在显著残余时序差；Python 整数比较、移位、分配和解释器特化仍具有数据相关成本。
- `pke.decrypt` 的 `all_valid`/全零选择、`kem.decaps` 的有效/拒绝返回选择、采样、哈希和通用环运算没有因此获得恒定时间保证。
- CPython 字节码、引用计数、垃圾回收、缓存和操作系统调度仍是侧信道来源。`hmac.compare_digest` 只保护显式比较，不能覆盖整条路径。
- 单密钥、单机器和固定密文不能证明其他密钥或设备的行为，更不能替代独立的原生实现、微架构和生产审计。

上述 BCH 残余差异是原生修复前的历史结论，不再用于描述当前公开 BCH 路径；其余非 BCH 风险不会因后续 BCH 修复自动消失。

## 6. 当前 v0.4 原生 BCH 修复与复测

### 6.1 修复边界

- `src/vcb_kem/_bch_native.c` 实现公开 BCH 编码、syndrome 和解码。秘密核心采用固定宽度整数、公开循环界、固定大小栈数组和掩码；合法输入始终执行 GF 算术、BM、Chien 搜索、校正、校正后 syndrome、重编码和最终掩码选择，没有按 syndrome、degree、根数或 `valid` 提前返回，也没有秘密索引查表。
- `src/vcb_kem/bch.py` 仅负责公开接口、合法输入转换和原生模块加载。比特类型检查与值检查分开，合法的 0/1 不再通过 `any` 或元组成员比较按值短路；私有 `_decode_block_reference` 等 Python 实现只作测试参照。
- `scripts/build_native.py` 按解释器选择 C11 工具链、ABI 和架构，并记录 Python/C 源与实际扩展哈希。`scripts/build.py` 在目标平台暂存目录完成验证，发布目录同时包含真实 `.pyz`、匹配的 `_bch_native*.pyd` 或 `.so`、构建清单及证据；根启动器只通过原子指针选择同一版本。缺失、过期或混版扩展明确失败，**不存在静默 Python 回退**。
- 原生结果已与独立参考解码、项目 KAT、0/1/16/17、超半径和随机接收字差分核对；公开入口在禁用 Python GF 运算后仍完成，打包应用已实际执行 `self-test`。

### 6.2 早期微基准结果

当前测量使用与前面相同的真实构造夹具和直接 `decode_block` 公共接口。预热 16 轮，正式 128 轮；每块每类 128 次、合并每类 256 次，共 1024 条记录，全部输出语义正确。比较进行 4000 次固定种子标签置换。`native−BCH0` 由未舍入均值计算，表中时间单位为毫秒。

| 类别 | native 均值 | native 中位数 | native−BCH0 | 置换 p | 正态近似 p |
|---|---:|---:|---:|---:|---:|
| BCH0 | 0.280704 | 0.275400 | — | — | — |
| BCH1 | 0.280094 | 0.275300 | −0.000610 | 0.8060 | 0.8054 |
| BCH16 | 0.280054 | 0.275300 | −0.000650 | 0.8293 | 0.8158 |
| BCH17 | 0.280049 | 0.275300 | −0.000654 | 0.8220 | 0.8208 |

上表是早期记录。当前原始文件和运行说明见下节。

### 6.2.1 本轮三平台统计复验

[运行说明](platform-checks.md)记录了各平台的构建与复验顺序。每个平台执行 128 轮，每轮包含 8 个解码操作和 7 个解封装操作。三次运行合计 3,072 条 BCH 记录和 2,688 条解封装记录。计时单位为纳秒。每次比较使用 4,000 次置换，按轮次配对，置信区间使用 2,000 次有放回重采样。重复调用不会增加独立输入数。

旧 64 轮报告中，三个标为 BCH 错误重量的解封装类别与同一份篡改输入重复。该报告已撤下。当前只在直接解码时标注经检查的错误重量。解封装的七个输入包括项目 KAT、等长伪随机无效输入、两种单比特变体和三种公开边界消息的有效封装。单独的多密钥发布语料使用独立消息编号，未在本轮执行发布验收。历史数据与新类别不可直接对比。

[Python 检查器](../analysis/side_channel_contract.py)从项目向量重建期望输出，校验 CSV 的哈希、顺序和每行结果，并复算统计。[Lean](../formal/SideChannel.lean)检查导出的分组记录数、最小值与最大值对总和的约束、语义错误计数、置换分母和三组 Holm 族的整数运算。[契约文件](../analysis/results/side-channel-contract.json)绑定原始文件、二进制摘要与 Lean 源文件。CSV 读取、计时器、编译器、Python 参考实现和统计重采样属于外部计算。有限记录不能证明恒定时间、无泄漏或生产安全。

### 6.3 早期结果的适用范围

旧 Python BCH 残余时序差的成因已从当前公开路径移除，不能继续把旧显著性结果当作当前实现的事实；但也**不能把本轮不显著转换为零时序差、恒定时间证明或生产认证**。当前证据仅限所测 Windows/CPython/MSVC 环境，编译器生成代码、微架构、Python/原生边界、分配、缓存、GC 和操作系统仍须审查。

`pke.decrypt` 的失败选择、`kem.decaps` 的有效/拒绝选择、PAM、采样和通用环运算不在第 6 节 BCH 修复范围内，其原生下沉与完整解封装复测见第 7 节。完整实现仍应视为**生产阻断的研究参考代码**；IND-CCA 的证明阻断另行见 `docs/ind-cca.md`，任何局部修复或统计结果都不能解除这些停止条件。

## 7. 当前原生 PKE/FO 路径

### 7.1 修复边界与功能验收

- `src/vcb_kem/_pke_native.c` 覆盖确定性 KeyGen、Encrypt/FO 重加密和 Decrypt，包括 SHA3/SHAKE 派生、矩阵扩展、CBD 采样、NTT/逆 NTT、压缩、8-PAM/Gray 和两个 BCH 码块。封装的 `G(a||m)` coins 与 `H(m,c)` 共享密钥也在原生路径派生，Python 哈希保留作独立参考。解密始终处理两个码块并掩码选择消息或全零结果。
- `kem.decaps` 始终执行完整重加密，并分别计算有效 KDF 与隐式拒绝结果，再由原生掩码选择返回值。`select/finish` 的 `match` 仅接受整数 0/1，不再调用 `PyObject_IsTrue`；公开长度、类型和无效 `dk` 哈希的异常语义不变。
- `src/vcb_kem/pke.py` 中私有 Python 实现仅用于独立差分与内部接收字夹具；公开入口缺少扩展时明确失败。构建和分发同时包含 `_bch_native` 与 `_pke_native`。受控 Sponge、秘密向量和 KDF 临时缓冲使用后清理，但这不覆盖寄存器、CPython 临时对象或不可变 `bytes` 的副本。
- 功能验收包括项目 KAT、多个消息的原生/Python 逐字节差分、有效/随机无效/`u/v` 篡改、BCH0/1/16/17 以及打包应用的真实 `self-test`。这些检查验证语义和工作边界，不是机器码恒定时间证明。
- 实际 Clang 反汇编曾显示秘密掩码被转换成条件跳转。为此，`ct_select32/ct_select8` 仅执行位运算，并分别用 `noinline` 与函数级禁优化阻止调用点合并成秘密分支；其他算法仍保留优化，常数模运算没有因此强制改为硬件除法。调用次数仍由公开循环决定，最终机器码是否保留秘密分支必须逐编译器、逐二进制验证。

### 7.2 复测命令与限制

```bash
PYTHONPATH=src python analysis/pke_native_timing.py --smoke
PYTHONPATH=src python analysis/pke_native_timing.py
```

当前运行的类别见第 6.2.1 节。下表保留早期报告中的类别与数字，仅作历史记录，不用于本轮复验。

| 类别 | 均值 (ms) | 相对 valid 的置换 p |
|---|---:|---:|
| valid | 3.010899 | — |
| random-invalid | 3.003695 | 0.2059 |
| tampered-u | 3.017063 | 0.5309 |
| tampered-v | 3.009010 | 0.8208 |
| BCH1 | 3.023133 | 0.2964 |
| BCH16 | 3.004558 | 0.3202 |
| BCH17 | 3.006580 | 0.5091 |

最终保留的早期复测未出现显著组间差异；此前同一实现的另一次运行曾出现 BCH17 置换 p=0.009498、valid−BCH17 均值差约 −16.802 µs，复测未稳定复现。**无论单次显著或不显著，都不能宣称完整 PKE/FO 时序齐平或恒定时间。** 未做多重比较校正，显著结果本身不直接量化远程利用，不显著也不证明零差异。测量限于固定夹具、一个进程和单台机器，Python 包装与对象分配、C 编译器优化、微架构、缓存、GC、操作系统、功耗/电磁和独立内存安全审计仍须分别评估。

第 6、7 节的数字保留为各自原生二进制的历史测量，不代替当前发布验收。当前逐发布结果见第 8 节和 `docs/performance.md`。

## 8. 当前跨编译器核验与发布边界

### 8.1 原生结构、派生与清理证据

- `_bch_native.c` 与 `_pke_native.c` 的 `PyModuleDef` 显式初始化全部成员；未使用的 `m_slots`、`m_traverse`、`m_clear` 和 `m_free` 为 `NULL`。
- 构建按解释器选择 ABI、架构、指针宽度和字节序，扩展内嵌 Python/C 源哈希及 ABI；加载器使用包 loader 的真实归档位置，核对实际加载文件，不依赖 `sys.path[0]`。未知 ABI/平台和混版扩展明确失败。所有 free-threaded 目标显式定义 `Py_GIL_DISABLED`；Windows 另选择 `python314t[_d].lib`，Linux 使用独立 `--disable-gil` 源码工具链。单阶段 `PyUnstable_Module_SetGIL` 和串行化冷加载保持必需；独立 `cpython-314t-*` 目标避免与普通 GIL 指针冲突，普通旧发布保持兼容。真实 Windows 和 Linux 并发检查未重新启用 GIL，但不声明 subinterpreter、未测平台或生产安全支持。
- 清单保存完整显式 argv 及影响工具链的继承环境。`CL/_CL_/LINK/_LINK_`、`CCC_OVERRIDE_OPTIONS` 和 `GCC_SPECS` 的隐式注入在编译器探测前拒绝；Clang 构建显式使用 `--no-default-config`。实测 `CCC_OVERRIDE_OPTIONS=+-O0` 能覆盖 Clang 的 `-O2`，因此不能只记录显式 argv 而忽略该环境变量。
- 封装的 coins 和共享密钥派生由原生完成；`select/finish` 只接受整数 0/1。两个选择辅助函数先计算返回值，再清理 `left/right/mask` 的局部副本。禁用优化只作用于这些辅助函数，其他算法保持优化；不把固定调用次数或源码掩码直接当作恒定时间证明。
- `analysis/native_audit.py` 将每个选择函数的上述三个参数以及 `keccak_permute` 的 `temporary/current`、`decrypt_core` 的 `valid/all_valid` 等显式对象列为必需清理目标。删除这些目标的清理调用会触发负向回归；机器报告要求实际调用已验证的 `secure_zero` 或有依据的内联零写入，而不是只检查源码中是否出现函数名。报告还绑定审计工具和归档 SHA-256。新增四项约束已对现有 MSVC 二进制复测，均取得通过的内联零写入证据，见 `.cache/development-native-audit.json`；当前 GCC/Clang 复测位于 `.cache/linux-314-extended-diagnostics-v6/{gcc,clang}/native-audit.json`，同样通过。Linux free-threaded 的 `public_cpython_refcount` 分类仅识别 CPython 3.14 free-threaded `Py_DECREF` 的完整受限指令序列，核对所有权判断、局部递减、辅助调用、共同出口及项目函数中的 `Py_DECREF`；变形序列仍拒绝。这不是 CPython 内部、秘密内容或所有对象副本的安全证明，也不覆盖所有标量、寄存器或 CPython 副本。

当前 C SHA-256 分别为 BCH `aebe43f7fd1b59c092327b76992666b5957d50600d4c102ffcdc8ae01683a1be`、PKE `ab002fdffb4224ca65794076ea18c450736d973cb57b5a01ac43ac1ae8ccf39d`。普通 GIL 发布 `29a8ebe0667205baac22a4326ac62c5f`、free-threaded 发布 `da1a6ab9d5ce07f1221fdc7440a7f69b` 以及 `.cache/linux-314-extended-diagnostics-v6` 的 GCC/Clang 均通过源码和实际二进制检查，违规计数均为 0。Linux free-threaded 的 GCC/Clang 也通过两套实际二进制审计，见 `.cache/linux-314-free-threaded-extended-diagnostics-v2/{gcc,clang}/native-audit.json`。Linux 的映射依赖内联帧和源码行证据，不是完整寄存器级机器污点证明。

AArch64 补充清理由 `analysis/native_dwarf.py` 绑定 DWARF 类型、最近函数归属、栈位置与位置表、零来源和实际字节覆盖。`valid` 的 4 个非连续字节按 `[144, 148, 152, 156]` 逐一核对，`sum` 要求从 0 开始的 512 次单字节写入及精确回边。共享清理另验证错误分支指向清理块及正常返回路径不能绕过；精确 `__assert_fail`/`__stack_chk_fail` 无返回路径被排除，不表示这些路径已擦除。部分合并清理只有 `secure_zero` 源码行而无完整内联帧，报告保留 `exact_call_line_mapping=false`。证据见 `.cache/linux-314-arm64-native-audit-verification-v2/summary.json`，不证明其他副本、寄存器、CPython 临时对象、不可变 `bytes`、abort 时清理或恒定时间。

| 平台与工具链 | 功能基线 | 证据 |
|---|---|---|
| Windows x86-64，CPython 3.14.8，MSVC 19.44.35229 | 历史发布内完整测试及 self-test | 由 `dist/current-cpython-314-win-amd64.json` 选择历史发布；`evidence/native-audit.json` |
| Windows x86-64 free-threaded，CPython 3.14.10，MSVC 19.44 | 273/273 及冷进程并发、原生审计、周期、小栈和 self-test | `.cache/runtime-development/freethreaded-release-v2/current-cpython-314t-win-amd64.json` |
| Windows x86，CPython 3.14.10，MSVC 19.44 | 完整发布 277/277、`014c:x86` 原生审计、2032 条核心周期、52/64 KiB 小栈及 self-test | `.cache/runtime-development/win32-release-v1/current-cpython-314-win32.json` |
| Linux x86-64，CPython 3.14.8，GCC 13.3.0 | 当前 274/274，`-Werror`；原生审计和 52/64 KiB 小栈通过 | `.cache/linux-314-extended-diagnostics-v6/gcc/native-audit.json` |
| Linux x86-64，CPython 3.14.8，Clang 18.1.3 | 当前 274/274，`-Werror`；原生审计和 52/64 KiB 小栈通过 | `.cache/linux-314-extended-diagnostics-v6/clang/native-audit.json` |
| Linux x86-64 free-threaded，CPython 3.14.8，GCC 13.3.0 | build-only 291/291（4 项按平台跳过）及冷进程并发；原生审计、64 KiB 小栈通过，52 KiB 未覆盖 | `.cache/linux-314-free-threaded-extended-diagnostics-v2/gcc/native-audit.json` |
| Linux x86-64 free-threaded，CPython 3.14.8，Clang 18.1.3 | build-only 291/291（4 项按平台跳过）及冷进程并发；原生审计、64 KiB 小栈通过，52 KiB 未覆盖 | `.cache/linux-314-free-threaded-extended-diagnostics-v2/clang/native-audit.json` |
| Linux x86-64 free-threaded，Debian/glibc 2.41，CPython 3.14.8，GCC 14.2 / Clang 19.1.7 | CI 等效 build-only 各 295/295（4 项按平台跳过）及冷进程并发；两套原生审计、52/64 KiB 小栈通过；不是远程 CI 实跑 | `.cache/linux-314-free-threaded-debian-extended-diagnostics/{gcc,clang}/native-audit.json` |
| Linux Arm64 仿真，CPython 3.14.9，GCC 14.2.0 / Clang 19.1.7 | build-only 各 281/281 及独立归档 self-test；QEMU GCC/Clang 机器审计两模块源码和机器违规均为 0；Clang 的 7 个清理缺口另有 DWARF 位置、覆盖与路径证据；独立 128/192 KiB 小栈通过，52/64 KiB 配置不支持，不是原 64 KiB 门槛通过、原生时序或完整发布 | `.cache/linux-314-arm64-trixie-baseline-completion.json`；`.cache/linux-314-arm64-native-audit-verification-v2/summary.json`；`.cache/linux-314-arm64-small-stack-verification-v1/summary.json` |

| macOS Intel/Arm64，Apple Clang | build-only 实现、Mach-O 与链接参数测试；原生审计、周期、小栈和完整发布未覆盖，CI 未实跑 | `.github/workflows/native-macos.yml` |

### 8.2 小栈与内存诊断

- Windows 原生 `CreateThread` 的 52/64 KiB 场景均成功，OS 报告栈范围为 64 KiB。Linux x86-64 GCC/Clang 的 `pthread_create` 64 KiB 场景均成功，`pthread_attr_getstack` 精确报告 65536 字节；这不外推到 AArch64。
- 每个通过场景均覆盖九项操作：BCH 编码/解码/syndrome、KeyGen、封装、PKE 解密、原生共享密钥派生、有效解封装、篡改解封装、独立隐式拒绝参考及 `finish` 拒绝路径。共享密钥和拒绝输出一致，实际加载二进制哈希与所测归档一致。
- 历史 Linux 32 KiB 没有返回 Python 回调结果，是不支持的测试配置；不将其归因于原生算法崩溃，也不宣称该大小安全。所有结果都不是栈高水位或最坏栈深度证明。新版夹具默认请求 52/64 KiB，记录回调各阶段和分类失败；Linux 由父线程在 join 前采集栈地址、大小及 guard，测试设施错误与原生场景失败分开。普通 GIL 发布 `29a8ebe0667205baac22a4326ac62c5f` 和 free-threaded 发布 `da1a6ab9d5ce07f1221fdc7440a7f69b` 的 52/64 KiB 均通过并核对归档及原生哈希；当前 Linux GCC/Clang 的 52/64 KiB 也全部通过，证据为 `.cache/linux-314-extended-diagnostics-v6/{gcc,clang}/small-stack.json`。原 free-threaded 工具链的 64 KiB 通过、52 KiB 为 `callback-no-result-indeterminate`，保持未覆盖，证据为 `.cache/linux-314-free-threaded-extended-diagnostics-v2/{gcc,clang}/small-stack.json`；Debian free-threaded 的 52/64 KiB 均通过，证据为 `.cache/linux-314-free-threaded-debian-extended-diagnostics/{gcc,clang}/small-stack.json`。不同工具链结果不能互相外推为更小栈安全、算法崩溃或高水位证明。
- AArch64/glibc 2.41 运行时的 pthread 最小配置值为 131072 字节，52/64 KiB 在创建回调线程前由 `pthread_attr_setstacksize` 返回 `EINVAL`，属于不支持的测试配置，不归因于 KEM 崩溃或安全。独立 128/192 KiB 的 GCC/Clang 场景均完成九项操作和全部栈、回调、输出及原生哈希核验，见 `.cache/linux-314-arm64-small-stack-verification-v1/summary.json`。该独立范围不表示原 64 KiB 门槛通过，也不证明最小安全栈、高水位或生产安全。
- 历史 GCC ASan/UBSan 的 23 项 BCH、8 项 PKE、9 项 KEM 测试及归档 self-test 使用 `detect_leaks=0`，不构成泄漏覆盖。当前 `.cache/linux-314-extended-diagnostics-v6/sanitizer-gcc.json` 的 GCC ASan/UBSan/LSan 293 项测试及归档 self-test 均通过，已知泄漏正向控制返回 23。Linux free-threaded 的 292 项消毒测试及归档 self-test 也完成，正向控制返回 23，见 `.cache/linux-314-free-threaded-extended-diagnostics-v2/sanitizer-gcc.json`。Debian free-threaded 的 295 项消毒测试及归档 self-test 也完成，正向控制返回 23，见 `.cache/linux-314-free-threaded-debian-extended-diagnostics/sanitizer-gcc.json`。只有 GCC 驱动构建阶段使用 `detect_leaks=0`，完整 Python 测试、冷加载和归档 self-test 均恢复 `detect_leaks=1`，没有 suppression。LSan 不证明 CPython 引用计数、寄存器、不可变 `bytes` 或所有秘密副本均已清理，也不构成完整内存安全证明。
- Arm64 的完整 LSan 尝试中，已知泄漏正控实际返回 23，但 LeakSanitizer 报告 ptrace 环境下发生致命错误，未产生正常泄漏报告；`.cache/linux-314-arm64-sanitizer-verification-v1/summary.json` 保留失败结果，不是 KEM 崩溃证明。显式 no-LSan 的 v3 中，刻意堆越界写和整数溢出两个正控均返回 23 且诊断标记齐全；v1/v2 的构建返回 137，v3 的构建启动后中断且没有终态返回码。`.cache/linux-314-arm64-asan-ubsan-no-lsan-verification-v3/interrupted.json` 绑定既有输出和工具哈希，保留原报告的 `running` 及 build/self-test `pending`，不把 staged 文件视为构建通过。快照时没有 build-summary、完整测试日志或归档 self-test 完成记录，测试数未知；Docker 容器清理和故障原因也未确定。以上均不构成 Arm64 泄漏覆盖或完整 sanitizer 通过记录。
- `--no-lsan` 必须显式指定并验证已有完整 LSan 失败证据，不能自动降级。该范围的实现不在编译器进程预载 libasan，而用 `VCB_TEST_LD_PRELOAD` 仅向构建后的 Python 测试进程传入 Linux 下存在的绝对库路径；已有 `LD_PRELOAD` 时必须一致，归档 self-test 显式保留预载。v3 的已打印构建命令包含这些测试专用设置，但完整链路没有完成，且全程 `detect_leaks=0`，不能宣称泄漏检查。Linux 且预载 libasan 的证据采集环境直接通过 `os.uname()` 和 `os.confstr()` 读取平台、处理器与 libc 元数据，避开此仿真环境中 `platform.platform()`、`platform.processor()` 的外部调用问题；这只是元数据来源处理，不是微架构、恒定时间、完整内存安全或所有秘密副本擦除的证明。
- 中断后，v3 又写出构建失败记录：测试进程返回 1，运行 318 项，记录 4 个失败、334 个错误、4 个跳过；没有归档 self-test 或发布。`.cache/linux-314-arm64-asan-ubsan-no-lsan-verification-v3/post-interruption-failure.json` 保留原中断快照并核验 116 个候选文件哈希。320 个 ABI 拒绝与已复现的导入遮蔽一致：构建辅助模块把含 Windows 清单的根源码置于候选之前；另有 13 个只读临时目录错误，发布/脚本子进程 `-4` 的原因仍未确定。日志未出现 ASan/UBSan 缺陷标记，但这既不能证明无缺陷，也不能解释为 KEM 崩溃或安全结论。
- 针对上述已复现原因，`scripts/build_native.py` 不再向全局 `sys.path` 注入根源码，而是按明确文件读取 `_native.py` 的纯函数契约，并按固定源码目录计算 Python 源哈希；运行时 ABI 和实际二进制校验没有放宽。构建为 `VCB_TEST_TEMP` 创建可写目录，13 个原只读场景改用该目录，未删减测试。两个导入子进程回归及两个模拟硬中断检查点回归通过；构建和归档 self-test 前原子保存 `running`，不伪造终态或返回码。Windows x64 build-only 的 349 项打包测试、归档 self-test、冷加载均通过，见 `.cache/sanitizer-checkpoint-build-v1/build-summary.json`。这些只验证宿主机修复；Docker 健康检查仍超时，Arm64 完整 sanitizer 尚未重跑，`-4` 未解释，LSan 仍未覆盖。

### 8.3 周期测量和未覆盖配置

Windows 发布使用 `QueryThreadCycleTime` 测量当前线程核心周期，固定到实际记录的逻辑 CPU，检查迁移、计数单调性并恢复亲和性；不使用 TSC 替代。每次发布包含 1024 条 BCH、896 条完整解封装和 112 条生命周期记录，共 2032 条，所有输出语义必须正确。结果与完整有效编译参数、实际二进制及分析源码绑定，数值见 `docs/performance.md` 和发布的 `evidence/cpu-cycles.json`。

本次发布 `531a7d0c5a31089323d094e2fcc80030` 测量于组 0、逻辑 CPU 4。BCH17/BCH0 的核心周期置换检验 `p=0.496876`，本轮各核心周期比较均未低于 0.05。全部比较不做多重比较校正；p 值不是效应大小，有限样本的不显著或显著都不是安全证明。

Linux 使用逐线程 `perf_event_open(PERF_COUNT_HW_CPU_CYCLES)`。最新探针仍返回 `EPERM`，完整 GCC 发布返回 1，未授予额外权限、未改用 TSC、未生成 `current-cpython-314-linux-x86_64.json` 或周期 JSON。探针见 `.cache/linux-314-extended-diagnostics-v6/pmu-probe.json`；失败候选及已通过的审计、52/64 KiB 小栈保存在 `.cache/linux-314-release-gcc-v1/gcc/failures/515e4bcfc38b45488fef099843bae93b/`。当前 274 项功能基线不等同于发布验收。Linux free-threaded 探针同样为 `EPERM`，完整 GCC 发布返回 1，没有 `current-cpython-314t-linux-x86_64.json` 或核心周期文件；117 个失败绑定文件哈希已核验，见 `.cache/linux-314-free-threaded-release-gcc-v1/gcc-release-negative-verification.json`。Debian free-threaded 的探针同样返回 `EPERM`，成功读取数为 0，见 `.cache/linux-314-free-threaded-debian-extended-diagnostics/pmu-probe.json`；扩展诊断不具备发布资格，不产生操作周期结果。

macOS 目前只有 build-only 实现和 CI 配置，真实 macOS/远程 GitHub Actions 实跑未覆盖；其他微架构未覆盖。Arm64 目前有 QEMU 功能证据和双编译器局部机器审计通过记录，仍不用于原生时序、恒定时间或完整发布验收。Windows x86、CPython 3.14.10 已完成完整本地发布，包含 277 项测试、`014c:x86` 审计、2032 条真实核心周期和 52/64 KiB 小栈，独立指针为 `.cache/runtime-development/win32-release-v1/current-cpython-314-win32.json`；其他 32 位平台未覆盖。Windows x64、CPython 3.14.10 free-threaded 已完成完整本地发布及并发验证，独立指针为 `.cache/runtime-development/freethreaded-release-v2/current-cpython-314t-win-amd64.json`。Linux x86-64、CPython 3.14.8 free-threaded 仅完成上述功能基线、扩展诊断和 PMU 拒绝核验，不是完整发布；其他平台 free-threaded 未覆盖，早期拒绝证据仅作历史记录。局部源码/反汇编诊断、有限周期统计、单逻辑 CPU、固定夹具和消毒器测试均不能证明恒定时间、所有秘密副本被擦除、内存绝对安全或生产可用；缓存、分支预测、推测执行、功耗、电磁和故障攻击不在本审计覆盖范围内。
