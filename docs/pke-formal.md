# PKE 核心算术与跨语言复验

本项目把三类证据分开记录。Lean 定理覆盖模型中的全部合法输入。运行轨迹比较选定输入的中间结果。源码清单记录当前代码中可以定位的调用点。三者的检查范围不同。

## 对任意输入成立的定理

[`formal/PKE.lean`](../formal/PKE.lean) 只依赖 Lean 的 `Std`。参数为 \(q=3329\)、\(n=256\)、\(d_u=11\) 和 \(d_v=8\)。[公理报告](../analysis/results/qrom-lean.json)收录 52 项 PKE 基础声明、14 项 NTT 声明和 64 项 BCH 相关声明。

| 对象 | 机器检查的性质 | 主要定理 |
|---|---|---|
| 无符号除法 | 对每个 32 位输入，64 位乘积右移、商估计、掩码校正和窄化产生的商和余数等于自然数除法和取模 | `pkeEstimate32_sound`、`pkeMaskSub_sound`、`pkeDiv32_sound` |
| 系数运算 | 模加减、乘法、两个一组的 NTT 基乘及 8 位和 11 位压缩满足参考公式 | `pkeMask_ops`、`pkeCMul_sound`、`pkeBaseMul_sound`、`pkeCompress_sound` |
| 变换 | 正逆变换各 7 层、每层 128 个蝶形。两个地址互异且均在 256 个槽位内，旋转因子索引在 1 到 127 之间。两次顺序写入保持其他槽位不变。对任意有限指令表及其任意前缀，缓冲区结果与函数式蝶形模型一致 | `pkeIndices`、`pkeSchedule_length`、`pkeStep_frame`、`pkeBuffer_refines`、`pkeTransform_sound` |
| 两个保留坐标 | 对第 0、1 坐标，每行最多 256 个乘积的任意前缀均可放入 32 位无符号累加器。约减后等于带符号负循环卷积相应前缀模 \(3329\) 的值 | `pkeDot_row`、`pkeDot_prefix` |
| 字节流 | 12 位系数对打包后能解回原值。11 位流以 64 位移位和按位或装入数据，每步写出或读入 1 到 2 字节。对任意 1,024 个合法系数，打包恰得 1,408 字节，解包精确消耗所有字节并恢复原序列 | `pkeUnpack12Raw_pack12`、`pkeFeed_sound`、`pkeDrain_sound`、`pkePack11_stream`、`pkeUnpack11_stream`、`pkePack11_roundtrip` |

11 位流的证明把低位在前的序列解释为一个自然数。若当前低位片段为 \(a<2^b\)、\(0\le b<8\)，剩余系数序列的基 \(2048\) 表示为 \(X\)，则输出字节序列的基 \(256\) 表示为 \(a+2^bX\)。解包证明反向保持同一等式。固定长度的基 \(2048\) 表示具有唯一性，因此往返结论不需要假设每个字节都能正确还原。

## 负循环卷积的完整证明

[`formal/NTT.lean`](../formal/NTT.lean) 直接导入 `PKE`。`VCB.NTT.buffer_convolution` 对任意 \(p,q:\mathrm{Fin}\ 256\to\mathrm{Fin}\ 3329\) 成立。其左端使用 `pkeSchedule` 和 `pkeWritePair` 运行两次正变换，在每对系数上按 `storedBase` 执行模乘加，再运行逆变换和缩放。右端第 \(k\) 项为

\[
\sum_{i=0}^{255}p_i
\begin{cases}
q_{k-i},& i\le k,\\
-q_{256+k-i},& i>k
\end{cases}
\qquad\bmod 3329.
\]

证明按如下顺序连接到实际调度。

1. `observe` 与 `layer_pair` 利用同层地址互异，把顺序存储归约为每对数据的两个结果。`source_zetas` 对照从 C 源文件读取的 128 个旋转因子，`square_tables`、`inverse_tables` 在 Lean 内核中检查分裂关系和逆关系。
2. 对长度为 \(L\) 的每个块，`shift` 把系数右移一个位置，末项乘该块的因子后移回首位。初始的 256 项大块使用 \(-1\)，对应乘以 \(X\) 且 \(X^{256}=-1\)。`layer_shift` 证明一次蝶形分裂把这种操作变成两个半长块上的相应移位。
3. `forward_unit` 和 `forward_mix` 分别处理单位元及线性组合。`base_shift` 验证末层 128 个二次因子上的基乘与移位相容。`delta` 用单位元的移位表示每一个坐标基，`expand_product` 将结论推广到任意输入。
4. `cancel_layer` 证明一层正变换与逆变换组合产生因子 2。`roundtrip` 消去七层的因子 \(128\)，使用 \(3303\cdot128\equiv1\pmod{3329}\)。`base_machine` 和 `stored_word` 把基乘结果接回存储值。

以上定理没有输入分布、随机样例或外部数值上界前提。它直接证明所定义的缓冲区模型满足乘法恒等式。原生循环的实际访存与该模型的关系仍依赖源码检查和运行重放。

## BCH 解码逐循环对应

[`formal/BCH.lean`](../formal/BCH.lean) 和 [`analysis/loop_lift.py`](../analysis/loop_lift.py) 将有限域运算、定位、求根、纠正和最终检查分开核验。

| 循环 | 已验证的性质 |
|---|---|
| 有限域乘法 | 两份 C 的 `gf_multiply`、掩码和选择器及 Python `_gf_multiply` 必须匹配受支持的语法模板。`source_round` 和 `source_prefix` 证明字节输入扩展后，两种寄存器更新路径对任意前缀产生相同累加结果。`source_product` 将八轮结果接至乘法定义。 |
| 伴随式 | `cycle`、`alpha_mul` 及 `table_horner` 证明幂表按 255 取模的加权异或与霍纳求值相等，覆盖任意二进制列表和求值幂次。 |
| 定位多项式 | `prev_index` 证明 32 位回绕后只取低 5 位的有效下标与普通下标一致。`scatter_prefix` 对每个目的槽和任意源前缀证明散写与直接读取等价。`locator_prefix` 覆盖第 0 至 32 轮，`locator_safe` 给出次数、位移、数组长度及上一非零差异值的不变量。 |
| 求根和纠正 | `root_prefix` 检查逆位置指数与反向求值前缀。`correction_prefix` 证明每个位置只在相应轮次按标志翻转，反向下标在 255 位范围内。 |
| 重编码和输出 | `encoder_row` 描述每一行 125 次写入的任意前缀。`accepted_checks` 给出接受时的重编码、剩余伴随式和根数条件，`rejected_zero` 证明拒绝时返回 16 个零字节。 |

`decode_eq` 比较两个显式解码模型。两条路径采用不同的伴随式算法、下标处理、更新聚合和求根位置公式，共享除法幂链、部分状态转移、重编码和输出定义。[恢复定理](../formal/BCHRecovery.lean)进一步给出以下保证。

### 252 位码字的纠错半径

`VCB.BCH.Radius.recover_bytes` 量化任意 16 字节消息 `m`、任意 252 位接收串 `r` 和两种解码模型。只要 `r` 与 `wire (bits m)` 的汉明距离至多为 16，结论就是 `decode native r = (m, true)`。距离直接计数传输位置的差异，不计补回的三个零位。字节按高位在前拆分，`pack_bits` 证明输出逐字节还原。该定理不要求调用方指定错误位置、提供定位多项式或保证校验成功。

1. [有限域](../formal/BCHField.lean)把现有 8 位乘法和异或装入交换环，验证非零元素、周期、除法幂链和指数互逆。[生成多项式](../formal/BCHGenerator.lean)的 32 个零点由内核计算核验。[编码消元](../formal/BCHCode.lean)证明每一行保持校验和，消去 131 位后生成的系统码字校验和全零。因此真实接收串的伴随式是差异位置的幂和。
2. [矩唯一性](../formal/BCHMoments.lean)通过逐点消元证明有限幂和能唯一确定权重，并给出非零多项式的根数上界。[更新公式](../formal/BCHUpdate.lean)和 [Berlekamp–Massey 不变量](../formal/BCHLocator.lean)连接实际的差异值、历史行、移位和主元。若有 t 个错误，每轮次数至多为 t。32 轮后至少有 t 个连续消失的矩，故每个错误位置都是根。结合常数项为 1 和根数上界，次数恰为 t，且无额外根。
3. [求根与计数](../formal/BCHWord.lean)把霍纳求值、标志数组及错误检测接回解码器。[恢复证明](../formal/BCHRecovery.lean)核对反向位置、零错误分支、残余伴随式、重编码和返回标志。超过 16 位的输入没有统一恢复或拒绝保证。定理没有给出 PKE 噪声超过该半径的概率。

### 源码片段与字节内存

[Lean 扫描器](../formal/BCHSource.lean)通过 `include_str` 独立读取两份 C 文件、`bch.py` 和 `params.py`。它规范化换行，要求指定片段唯一出现，逐条匹配有限域乘法循环的固定语法。`parse_iff` 证明接受与语法的精确对应，`scan_sound` 证明扫描成功时原行序列包含该片段，且解释四条循环指令八次的值等于 `mul`。工具链在编译期运行 `#guard` 检查当前文件，文件哈希收录于 `included_sha256`。辅助函数和校正代码采用文本检查。解析器只识别这两种写法，未解释外层作用域、宏展开或 Python 名称解析。

[内存模型](../formal/BCHMemory.lean)以对象标识和字节下标表示地址，读取越界或未初始化字节会失败。`from_received` 只需输入区表示接收串、消息长度及距离条件。它从纯定位器逐项生成并写入 255 个根标志，验证补零与复制、逆序读改写及其他对象不变，最终校正区逐字节表示完整 255 位编码。模型用不同对象表示局部数组，以纯函数计算伴随式和定位状态，按对象独立性安排写入顺序。它没有模拟完整 C 调用栈、编译器别名分析、生命周期、擦除或任意指针运算。

[`formal/CMemory.lean`](../formal/CMemory.lean) 单独给出更小的字节地址内存契约。对象带有固定边界和来源标识，越界读取返回 `none`，合法写入只改变目标对象。`copy_ok` 证明在源和目标对象分离、长度受双方边界限制且源区已初始化时，逐字节 `memcpy` 复制结果、目标区内容和其他对象帧条件同时成立。`loop_frame` 把任意合法写入序列归纳到同一帧条件，`copy_id` 排除同对象复制。该模块是可提取的 C 子集语义，仍没有覆盖预处理器、指针强制转换、分配器重用、生命周期、编译器别名分析或最终机器代码。

[`analysis/bch_trace.py`](../analysis/bch_trace.py) 从 `_bch_native.c` 和 `_pke_native.c` 分别提取解码代码，给 Python 参考函数的私有 AST 副本插入观察点，调用 Lean 执行模型。脚本同时对照未插桩的 Python 和原生 BCH 入口。57,776 条记录包含 256 行完整乘法表、两次伴随式求值、差异值、每次源系数散写后的 33 个槽、定位多项式、每步根求值、纠正、重编码、差异累计和输出。前 3 个公开输入分别无错、翻转 1 位、翻转 16 位，均被接受。指定的 17 位翻转和全 1 输入被拒绝。记录按次序逐项比较，证书保存数量和摘要。

## 从源码提取算术表达式

[提取器](../analysis/pke_lift.py)读取 `_pke_native.c` 中 `ct_lte`、`ct_mask`、`reduce_once_q`、`reduce_q`、`quotient_q`、`modular_add` 和 `modular_subtract` 的直线代码。它按运算符优先级解析局部绑定、无符号类型转换、位运算和函数调用，生成固定宽度的 Lean 位向量定义。Python 部分匹配 `ring.py` 的 `add` 和 `subtract` 列表推导式，用整数取模保留负差值的语义。

- `pkeSource_divmod` 将提取的两个 C 函数直接接到 `pkeDiv32_sound`，覆盖任意 32 位输入。
- `pkeSource_add_sub` 证明对任意合法系数对，提取的两条 C 位向量路径与 Python 整数公式分别相等。证明包括 16 位输入扩展到 32 位及结果窄化。
- `python -B analysis/pke_lift.py` 可查看生成片段。Lean 复验和 PKE 证书复验均检查该片段与证明文件逐字一致。测试会更改乘法常数、移位量、掩码运算和 Python 系数对，检查这些变更是否被拒绝。

通用算术提取仍信任 Python 提取器。使用的 C 子集假定项目目标上的常规无符号整数提升规则和当前宏定义，未对预处理器、任意 C 语法或编译结果建模。Python 证明从规范系数开始，未证明解释器、导入绑定、`_poly` 和 `zip` 的运行语义。

## v5 包装器接口

[`formal/PKEInterface.lean`](../formal/PKEInterface.lean) 把 32 字节消息、32 字节 coins、1576 字节密文、32 字节共享密钥和 64 字节拒绝种子编码为类型化接口。`Wrapper` 的两个方程把具体封装和解封装调用精确绑定到 `VCB.PKEModel`，随后由 `wrapper_roundtrip`、`wrapper_failure_subset` 和 `wrapper_reject` 直接继承外层游戏性质。`analysis/implementation_contract.py` 同时检查 Python 解封装调用顺序、原生 C 注册、运行时 KAT、接口文件哈希和 Lean 公理记录。该步骤闭合了抽象接口的组合逻辑，完整 Python/C 执行语义和编译器对应仍需单独证明。
`analysis/pke_qrom_interface.py` 进一步用当前 Python/native 实现跑过 4 个消息和 4 个篡改密文，把有效分支和拒绝分支的输出逐项重放到同一组接口方程，结果保存在 [`pke-qrom-interface.json`](../analysis/results/pke-qrom-interface.json)。这是一组带源码哈希的确定性运行见证，仍不替代对所有输入的全程序语义证明。

## 运行轨迹和穷举

[复验程序](../analysis/pke_core_contract.py)核对源码哈希和 Lean 证明记录，用实际原生扩展与 Python 参考实现交叉检查确定性密钥生成、加密和解密。`c_source_call_subsequence` 是 C 源码调用点子序列，`python_source_calls` 是 Python AST 清单。

[轨迹程序](../analysis/pke_trace.py)从当前 C 文件提取算术函数，插入写入观察点，编译成临时诊断程序。Python 用 `sys.settrace` 观察 `ring.py` 的蝶形和基乘写入。Lean 运行同一组公开输入。三方逐条比较事件顺序、索引及数值，缺失、多出或改变一项都会使检查失败。

- 4 组多项式对覆盖跨边界脉冲、零系数、高系数和稠密输入，共 24,576 条算术事件。Python 另以朴素负循环卷积核对完整乘积。`D` 事件来自 C 第一行累加器，Python 端独立计算对应前缀。`S` 事件使用 Python 逆变换返回的缩放结果。
- 11,394 条编解码事件包含全部 8 位和 11 位压缩、解压输入，另有一条完整流的 1,408 个输出字节和 1,024 个还原系数。
- 诊断 C 程序检查 2,580,336 个 32 位商区间端点，模加、模减和 12 位打包各覆盖 \(3329^2=11,082,241\) 对输入。另检查 2,048 组 11 位流往返和 4,096 种 12 位值的有效性判定。
- `python_formula_enumeration` 单独记录公式穷举。Barrett 部分覆盖 \(0\) 至 \(3328^2\) 共 11,075,585 个输入。完整 32 位范围由 Lean 定理覆盖。

[证书](../analysis/results/pke-core-semantics.json)记录输入摘要、事件数、事件摘要和源码版本。有限次观测不能推出所有输入上的程序等价。`PKECompiler.lean` 已证明受支持表达式树到栈指令的执行语义，`PKEWitness.lean` 已证明源码定位与验证器只接受唯一的受支持片段。仍需覆盖通用 C 预处理、完整 Python 运行语义、编译器和最终二进制的对应。

为让 PKE 与 BCH 在同一模块中导入，BCH 的独立入口改名为 `vcbBCHTraceMain`。[回放脚本](../analysis/pke_trace.py)在临时目录拼接标准入口，继续检查原有事件流。需要单独验证 BCH 时，在项目根目录配置好 Python 模块搜索路径后运行 `python -B -m analysis.bch_trace`。

## 纯公钥游戏回放

[Lean 字节模型](../formal/V5Wire.lean)使用 1,408 字节的 11 位编码和 168 字节的 8 位编码。[编解码器](../formal/V5Codec.lean)将每个 16 字节消息块按最高位优先输入 BCH 编码，按三位一组映射到八个电平。解密按块恢复电平，两个块都通过校验时才拼接输出。`makeKeys_eq`、`makeRows_eq` 和 `sealWire_eq` 将缓冲区运算连接到实验中的密钥列、挑战行和序列化加密。`recover_eq` 对任意密钥列与密文证明两套 BCH 模型在整条恢复路径上结果相同。

[回放检查器](../analysis/v5_game_contract.py)只使用仓库公开向量的 d、消息和 64 个固定的 0x40 字节。Python 参考 PKE 与原生 C 分别计算密钥、密文、恢复消息和重加密结果。v0.5 的两种解封装入口也必须得到相同密钥。[Lean 执行器](../formal/V5Replay.lean)接收这三个公开输入以及每条哈希输入、域标记和输出长度。它自行计算 883 个游戏哈希和 55 个边界用例，把结果按算法标记、完整输入和长度缓存。它从头生成矩阵、秘密、误差和公钥，计算密文及解封装输出。输入表中含公钥和密文的哈希前像，执行器只能按自己计算出的完整输入查询。缺失项、重复项、错误字段或多余输出都会导致验证失败。

| 回放部分 | 比较的字节数 |
|---|---:|
| 封装公钥与 PKE 私钥 | 129,056 + 129,024 |
| 公钥摘要、随机币和密文 | 32 + 32 + 1,576 |
| 每条解封装路径的恢复消息、重加密密文、有效密钥、拒绝密钥及选择结果 | 32 + 1,576 + 32 + 32 + 32 |
| 全部 20 个字段，含三条解封装路径 | 264,832 |

三条路径分别使用诚实密文、首字节最低位翻转和全零输入。第二例恢复原消息，重加密不匹配，选择拒绝密钥。对诚实密文调用解封装属于功能测试，游戏仍禁止向对手提供挑战密文的解封装结果。

[公理报告](../analysis/results/qrom-lean.json)的 `v5_game_replay` 保存输入、输出、源码及逐字段摘要。PKE 证书与外层契约引用同一条记录。三平台测试各自重算原生和 Python 输出，并与本次 Lean 回放记录核对。每个公开矩阵多项式使用 768 字节，检查器验证前缀能提供至少 256 个规范系数。`stable_prefix` 证明已有足够接受值后，追加接受值不会改变多项式。

### 固定 SHA3 与 SHAKE 的核对

[置换模型](../formal/V5Keccak.lean)和[海绵函数模型](../formal/V5Sponge.lean)直接计算 SHA3-256 与 SHAKE256。[分块定理](../formal/V5Cursor.lean)以有效缓冲区和读取游标表示增量状态。`drain_append`、`updates` 和 `finalized` 处理任意分块输入，包含空块与完整速率块。`next_correct` 允许游标等于 136，下一次读取才执行置换。`incremental_eq` 证明任意读取长度列表与一次读出总长度完全相等，`matrix_chunks` 将该等式与全部矩阵位置的 256 个系数连接。

[源码核对器](../analysis/v5_round_lift.py)限定三个 C 函数区间的版本并检查 Lean 轮定义。它在 25 个不同的符号输入字上跟踪 C 原地赋值和临时变量，逐字比对函数式轮表达式。24 个轮常数、旋转偏移和位置表也从两份源码独立核对。可信边界包括模板匹配器对 C 语句的解释。

[三语言核对器](../analysis/v5_sponge_contract.py)从原生扩展中提取海绵函数，用 71 字节分块吸收、每次最多读取 3 字节。Python 用标准库计算对照值，Lean 输入中不含预期哈希值。边界用例覆盖空输入、135、136、137 字节及第二个速率块前后的长度。三方分别核对 938 个输出共 75,267 字节。已保存的 KEM 回放只覆盖一组公开种子和三条密文路径。

### 从 C 字赋值到两个采样循环

[轮操作模型](../formal/V5CLanes.lean)把 25 个状态字、5 个列暂存字和两个独立临时变量放在同一状态中。状态下标和列下标分别属于 `Fin 25` 和 `Fin 5`，旋转量在 1 到 63 之间。对任意初始状态及暂存内容，Lean 逐段证明 θ 的 35 次赋值、ρ 与 π 的 73 次赋值、χ 的 50 次赋值和 ι 的 1 次赋值符合函数式轮定义。`resume_round` 允许在任意一步分开执行。`machine_eq` 再把 24 轮共 3,816 次字赋值与具体置换相等的结论接入海绵函数。该计数不包含循环控制、下标计算、清零或处理器指令。

[字节模型](../formal/V5CBlock.lean)按顺序更新速率区的 17 个字，每个字使用 8 个字节。`addresses` 和 `read_bounds` 给出读写范围，`lane_prefix` 刻画已更新的字和仍保留原值的字。`cInject_eq` 保留容量区的 8 个字。`cIncremental_eq` 允许任意输入分块和读取长度序列，`stream_eq` 把该实现的输出与函数式字节流连接。

设第 `k` 个三字节组第一次提供足够的候选。[C 循环](../formal/V5ScanLoop.lean)从任意初值的 256 个 `UInt16` 槽开始，`c_prefix` 在每一步同时跟踪游标和已经写入的前缀。`store16_eq` 证明第一个候选填满最后一个槽后，第二个候选不会改动结果。[Python 循环](../formal/V5PythonLoop.lean)单独记录扩容和 `continue`，扩容时不推进读指针。设 `r` 是满足 `3k ≤ 768 × 2^r` 的最小自然数。`stopped` 证明 C 的 `k` 步和 Python 的 `k+r` 步均停在偏移 `3k`，两边的 256 个系数逐项相同。`earlier` 排除 C 提前停止，`python_prefix` 给出 Python 成功前的状态。

[游戏连接](../formal/V5LoopGame.lean)使用全种子终止结论取得这个 `k`。`matrix_agree` 对每个种子和任意初始缓冲区证明两份矩阵相等，`matrix_grow` 证明任何足够长的倍增前缀也给出这份矩阵。`keys_eq` 和 `programs_eq` 将等式传到共享其余 PKE 部件的带类型接口。模型中的自然数计数器和任意长度字节列表没有机器资源上限。

[字赋值核对器](../analysis/v5_c_ops.py)从当前 C 源码展开四组循环，在转换为有限下标前检查操作数，再按顺序与 Lean 指令列表比对。另在 C 赋值后记录写入的字，使用全零、全一、每字单比特和混合四组公开状态，与 Python 解释器及 Lean 执行逐次比对，共 15,264 个字、122,112 字节。这个有限回放补充了任意状态的 Lean 等式。限定模板的提取器本身、C 编译器和 Python 运行时仍在可信边界内。

### 从掩码解封装到逐次游戏执行

[`V5ConcreteClosure.lean`](../formal/V5ConcreteClosure.lean) 的 `programWin` 从带类型程序的五个操作直接构造一次执行。挑战前，`record` 按已收到的答复决定下一条密文，逐次调用 `maskedDecaps`。挑战后，`programView` 只对挑战密文返回禁查标记，其他密文仍调用相同的掩码实现。`programOracle` 分别处理随机币、有效密钥和拒绝密钥查询。

- `program_reply` 和 `program_view` 分别证明应答函数与整个挑战视图相等。`program_win` 再对三类查询地址分类，得到固定单次抽样下的胜率等式。
- `wire_install` 和 `program_install` 把固定 SHA3、SHAKE 和密钥放入实际表。`concrete_functional_closure` 对任意初始系数缓冲区、矩阵种子、密钥种子、抽样和策略给出两种程序模型与 `preWin` 的等式。此处没有外部安全距离或失败率参数。
- `program_game` 对密钥种子和抽样取平均，`programs_bound` 才引入[两条条件安全界](pure-public-v5.md#两阶段共用一次失败计费)。两种程序仍共享部分 PKE 与编解码定义。任意原始字节串的校验、异常、运行时和编译器行为不在这个等式的量化范围内。

### 任意字节输入与密钥校验

[`V5Binary.lean`](../formal/V5Binary.lean) 为每个编解码器证明两个方向。写出的字段可从任意后缀之前读回，读成功则原始输入必定等于规范编码加上未消费的后缀。`exact_read` 进一步要求没有剩余字节。每个三字节组按小端拆成两个 12 位值，任一值达到 3329 都会被拒绝。`batch_eq` 证明向量缓存与递归读取在任意输入上的结果相等，包括中途读取失败和剩余字节。嵌套的 84 层、4 行、128 对系数给出 129,024 字节的规范编码。

[`V5ByteAPI.lean`](../formal/V5ByteAPI.lean) 定义以下字节入口。接口的输入是任意字节列表，输出类型 `Option` 区分输入校验失败与成功返回。

| 入口 | 成功时的含义 |
|---|---|
| `expand` | 96 字节种子拆为 32 字节 d 和 64 字节 z，输出 129,056 字节公钥和 258,176 字节私钥 |
| `send` | 解析公钥和 32 字节消息，按公钥内的种子重建矩阵，返回 1,576 字节密文和 32 字节共享密钥 |
| `receive` | 校验私钥内两份系数、嵌入公钥的摘要与密文长度，按重加密字节是否相等选择有效密钥或隐式拒绝密钥 |
| `fromSeed` | 重新展开紧凑种子，随后调用 `receive` |

`checked_iff` 给出私钥被接受的充要条件，不要求两个规范系数表一定由同一次密钥生成产生。`all_inputs` 证明两种带类型模型的四个入口对任意字节列表返回相同结果。错误统一为 `none`，不表示实际异常类型、检查次序或耗时相同。长度正确的密文即使重加密不匹配也会返回密钥。`compact_api` 把任意正常长度种子和密文的结果接到掩码解封装，再由[字节游戏](pure-public-v5.md#从字节输入到条件失败率)处理交互与平均。

[`runBytes`](../formal/V5ByteAPI.lean) 复用 Lean 已重算的哈希结果，从公开 d、z 和消息重新展开密钥。比对公钥、私钥、密文、封装密钥和三次解封装密钥共 388,936 字节。六项拒绝检查覆盖非规范公钥、非规范私密系数、错误的缓存摘要、私钥尾随字节、过短种子和密文尾随字节。回放只为该向量使用已检查足够的 768 字节矩阵前缀，普遍证明使用动态采样。

[`v5_key_codec.py`](../analysis/v5_key_codec.py) 在每个平台编译从 C 源码提取的打包、解包和校验函数。C 与 Python 分批覆盖全部 16,777,216 种三字节组，其中两项均规范的有 11,082,241 种。C 另在 336 个多项式的最后一对中分别设置第一个或第二个值为 3329，检查 672 次整表拒绝。Python 用互异的系数对标识 43,008 个位置，核对展开顺序。穷举范围是单个三字节组，完整密钥仍由模型定理和有限回放分别覆盖。

上述证明仍共享部分 PKE 定义。源码模板检查器、编译器、真实内存分配和 Python 解释器属于可信边界，不能由字节入口等式推出整个原生二进制与 Lean 对任意输入等价。

### 独立密钥读取循环

[`V5Validation.lean`](../formal/V5Validation.lean) 把 C 校验器的三个字节读取、32 位移位与按位或、两个范围比较及错误位累积写成循环。对任意起始偏移、组数与初始错误字，`loads_iff` 证明循环返回某个错误字，当且仅当所需的每个字节均可读取。`sticky` 证明非零错误字不可能回到零。读取失败与非规范编码分开处理。固定密钥向量需要连续的 129,024 字节，即使第一对非法也会读完全部 43,008 对。该结论涉及程序模型的内存读取，不证明实际机器恒定时间。

[`V5KeyMemory.lean`](../formal/V5KeyMemory.lean) 对任意层 l、行 r、系数 i 和后缀，证明 C 从下面的起点读取三个字节并缩窄到 16 位后得到原系数。

~~~text
offset = (4 l + r) × 384 + 3 ⌊i/2⌋
0 ≤ l < 84，0 ≤ r < 4，0 ≤ i < 256
~~~

`validated_loads` 排除接受后发生缺失读取或取模改变值。`native_read` 同时给出失败分支和未消费后缀的等式。读取模型将一个对象表示成返回可选字节的地址函数。证明覆盖这段只读访问，不涉及分配器、指针别名和对象寿命。

[`V5Accumulator.lean`](../formal/V5Accumulator.lean) 从 Python 的空位累加器开始。读两个字节得到第一项，保留四位，再读一个字节得到第二项并清空累加器。`walk_state` 和 `walk_entry` 确定任意次迭代后的剩余字节及每个位置的数值。`collect_eq` 保证可执行的尾递归版本与递归规格一致。`independent_reads` 证明两个循环对任意字节列表均返回相同的系数表和后缀，或同时拒绝。

[`V5Slices.lean`](../formal/V5Slices.lean) 用实际字段偏移分别切出私密系数、嵌入公钥、公钥摘要和拒绝种子。先对原始公钥字节计算摘要并比较，再解码系数。`decoder_equivalence` 将两套读取器接入封装和两种解封装入口。失败统一为 `none`，模型没有证明异常类型或每个检查的执行时刻相同。[`decoded_bound`](../formal/V5DecodedGame.lean) 在挑战和应答中使用这些入口，逐次执行等价后才对随机输入取平均，保留同一条件安全界。

[`V5KeySource.lean`](../formal/V5KeySource.lean) 在构建时直接读取 C、`codec.py`、`pke.py` 和 `pure_public_v5.py`。检查器核对五个固定源码片段、首行唯一性和相关 C 常数。`extract_reader_sound` 证明匹配成功时存在完整的两个读取片段，选出的模型与规范解析器一致。片段到模型的解释仍由人工指定，未证明通用前端或预处理器正确。正式回放对两种模型分别重新编码公钥和私钥，并检查首对非法、末对高位系数恰为 3329、少一个字节及非规范私密系数。

### Linux GCC 密钥校验函数的机器码

**已核对一个完整函数的可观察结果。** [V5AMD64.lean](../formal/V5AMD64.lean) 对自由线程 Linux x86-64 GCC 构建中的 `validate_packed12.constprop.0` 建模。该函数在 [PKE 原生入口](../src/vcb_kem/_pke_native.c)中校验整张公钥或私钥系数表。它只返回校验结果，后续解包另有实现。

| 对象 | 此次核对的值 |
|---|---|
| 已加载 ELF 文件 SHA-256 | `70c97a7512e5851a2bce3aea665b5a52a27c402ce1302731b502f731595885f6` |
| 符号虚拟地址和文件偏移 | 均为 `0x1dc0`，虚拟地址未加装载基址 |
| 指令区间 | 90 字节，27 条静态指令，末字节为 `RET` |
| 该区间的 SHA-256 | `66827f0674b550956b5fca33a3a6d78823b89c7d658a847e27ae1078df6f2240` |

[提取器](../analysis/amd64_validation.py)在 ELF64 小端共享对象中查找唯一的本地函数符号，并核对节区、文件范围、可执行装载段和全部字节。[平台复验](../scripts/verify_platform.py)从实际加载的模块文件读取这些字节，核对文件摘要和 Lean 中的 `image`。合并时要求 [PKE 证书](../analysis/results/pke-core-semantics.json)、[外层契约](../analysis/results/pure-public-v5-contract.json)和 [Lean 公理报告](../analysis/results/qrom-lean.json)指向同一版本。只有[平台报告](../analysis/results/platform-coverage.json)中的 `targets.linux-gcc.amd64_validator` 具有这份实物记录。仓库不分发原生扩展。持有表中指定文件时，可在项目根目录执行 `python -B analysis/amd64_validation.py 文件路径`，文件摘要或指令流不符都会失败。

| 定理 | 可复验的内容 |
|---|---|
| `decode_image` | 专用解码器读取入口 4 条、循环体 20 条、条件跳转、异或和返回。跳转位移为 −70 字节，回到函数偏移 16，未留下未解码的尾部。 |
| `one_step` | 从任意暂存寄存器开始，按偏移 1、0、2 读取字节。核对低字节写入保留高位、零扩展、无符号比较、错误位累积、指针步长和分支条件。 |
| `loop_all`、`full_scan`、`access_exact` | 由循环不变式覆盖 43,008 轮。所有 129,024 个字节都可读，当且仅当校验求值成功。非规范编码的返回值为 0，可读性失败单独用 `none` 表示。 |
| `addresses`、`window`、`region` | 在地址不回绕时，访问不越过数据区。只要求输入区内容一致，后缀和其他内存可以不同。 |
| `returned` | 在栈顶有可读的小端返回地址、地址计算有界和正常近返回的条件下，证明 EAX 的 0 或 1、返回地址和栈指针增加 8。接受结果等于 Python 位累加器模型的判断。 |
| `reader_equivalence` | 将这个函数的结果接入原有 C 表读取模型，得到的系数表及剩余字节与 `cRead`、`pyRead` 和 `columns.get` 一致。 |

**可信边界。** 指令解释器只描述实际用到的编码和后续可见的寄存器及标志，地址采用有界自然数，内存按稳定、只读映射处理。缺失字节只记录为失败，不断言硬件首先报告哪一个地址。ELF 提取器、装载后的代码一致性和指令模型对真实处理器的准确性仍需信任。异常、并发改写、CET、微架构时序、所有未观察的寄存器以及其他函数的机器码都未由此定理覆盖。`unpack_poly12` 仍使用已有的 C 模型。没有据此将整套原生模块或其他编译目标标成已验证。

### 三种编译器的算术指令

[V5Kernels.lean](../formal/V5Kernels.lean) 为 10 段 x86-64 机器码中的 191 条指令分别记录编码和对后续可见状态的影响。下表给出每段起始虚拟地址和字节数。ELF 使用未加装载基址的地址，PE 使用 RVA。

| 区间 | Linux GCC | Linux Clang | Windows MSVC |
|---|---|---|---|
| 正向 NTT 蝶形 | `0x17a0` / 114 | `0x1810` / 119 | `0x65d1` / 116 |
| BCH 有限域乘法循环体，含回跳 | `0x1630` / 61 | `0x1890` / 64 | `0x2b81` / 63 |
| BCH 选择器参数存取及结果写回 | `0x1288` / 34 | `0x29e5` / 27 | `0x1a60` / 49 |
| 独立 `reduce_q` 返回前的算术 | 内联 | 内联 | `0x6d30` / 40 |

- `ntt_bytes` 将两个写回值接到 `pkeButterfly`。对任意规范系数和旋转因子，GCC 借位掩码、Clang 负乘数与低位截断、MSVC 16 位条件移动得到相同的和与差。`msvc_reduce` 单独覆盖任意 32 位输入。
- `round` 核对两次掩码选择、移位和计数器。`gf_prefix` 对 0 到 8 轮证明循环结果及回跳条件。`bch_product` 对所有字节对连接到 `BCH.mul`。Clang 取自 `native_decode_block` 的一处内联循环。
- [实物检查](../analysis/native_kernels.py)按固定地址读取六个已加载模块对应的磁盘文件，要求只读可执行映射、文件摘要及整个区间匹配。两次相对调用都须指向该编译器的选择器入口，末条分支须回到循环首字节。平台合并再核对 Lean 报告、两份契约和计时构建。[回归测试](../tests/test_v5_games.py)单独改变每个字节，重新计算文件摘要后仍须被拒绝。

**证明边界**　程序逐条附有手写的状态转换。`execute` 校验整段编码，指令含义与硬件的一致性仍需信任。蝶形的两个有效地址抽象为可读写且互不重叠的单元，选择器使用互不重叠的栈槽并假定清零后按 ABI 正常返回。证明未覆盖完整 NTT 调度的机器码、BCH 定位与纠错的全部指令、整个 PKE、装载重定位、栈保护及异常。更换编译选项或地址布局后需要重新核对，不能仅替换摘要。

### 动态矩阵的三层核对

- **位运算与循环**。[`v5_sampler_lift.py`](../analysis/v5_sampler_lift.py) 识别限定的 C 和 Python 循环，将两种 12 位候选的表达式与 [Lean 定义](../formal/V5Dynamic.lean) 对照。`split12` 证明掩码和移位的含义。`scan_eq` 与 `scan_cap` 对任意字节列表和容量证明顺序读取等价于按顺序筛选再截取。末尾不足三字节时不再生成候选。第一个候选填满时，第二个不会越过容量。
- **扩容与输出**。对取值一致的前缀，成功后延长不会改变矩阵。[`universal_api`](../formal/V5Universal.lean) 对任意成功的带类型密钥生成、任意挑战抽样和全部带类型密文给出观察结果等式。成功的充要条件及其与优势界的关系见[动态矩阵与程序接口](pure-public-v5.md#动态矩阵与程序接口)。
- **实际执行核对**。[`v5_dynamic_contract.py`](../analysis/v5_dynamic_contract.py) 为 16 个位置分别构造公开字节流，覆盖 0 到 1,792 之间的多种拒绝次数、两种填满位置和 768、1,536、3,072 字节三档前缀。测试提取并编译原始 C 采样函数，注入字节源与清零替身。Python 使用原采样函数的代码，隔离替换其字节源。测试逐项核对 C 读取次数、Python 请求长度和 4,096 个输出系数。Lean 的 `runMatrix` 校验前两轮不足、第三轮成功，并将同一矩阵编码为 8,192 字节。

扩容测试使用可控字节流，公开向量回放使用真实哈希输出。固定模型已证明[全部矩阵种子都能成功](pure-public-v5.md#固定-shake256-的全种子终止证明)，并由 [`V5Uniform.lean`](../formal/V5Uniform.lean) 给出统一的 `blockSize 1607` 形式上界。另有 [`real_sampler_crosscheck.py`](../analysis/real_sampler_crosscheck.py) 在 Windows MSVC、Linux GCC 和 Linux Clang 下对四组公开种子逐位置重算 16 个矩阵位置，共 16,384 个系数，并核对每个位置第一次填满的三字节组。[`V5Packed.lean`](../formal/V5Packed.lean) 用 25 个已求值的字保存游标状态。`packed_prefix` 对任意分块、初始缓冲区和步数证明它与逐次 C 模型等价。回放仅把种子交给 Lean。Lean 分别执行这个模型和 Python 循环模型，比较每个系数与停止偏移，再按种子、行、列顺序输出记录。每条记录由一个停止组号与 256 个系数组成，均为小端 16 位整数。总长度 32,896 字节，64 个位置共读取 10,113 组，单个位置最少 147 组、最多 167 组。回放按这些公开输入的首个 768 字节设置检查范围，未填满就报错。全种子证明和生产循环均没有这个限制。

共同记录摘要为 `a3643b38b7cc98dc2e6c306e685f084089b6c72066c7b35cf3d81d01254e4202`。仍需独立验证提取器、底层哈希库、实际内存分配、完整 C 内存和编译语义、Python 运行时与全部原始输入的对应。

## 复验

准备 [Lean 和 mathlib](qrom.md)、Python 及 C11 编译器后，在项目根目录运行以下命令。`verify_qrom.py` 按依赖顺序将本次编译的全部模块放入独立临时目录，供后续证明优先导入。`--check` 重新编译诊断程序，穷举两套 12 位编解码实现的三字节输入，运行 PKE 和 BCH 可执行模型并重算 v3 证书字段。复验不会改写 PKE 证书。复验 NTT 定理需要前面的 `verify_qrom.py`。

~~~powershell
python -B scripts/build_native.py
python -B scripts/verify_qrom.py --output analysis/results/qrom-lean.json
python -B analysis/pke_core_contract.py --check analysis/results/pke-core-semantics.json
python -B scripts/verify_research.py
~~~

有意更新源码后，先复验 Lean，再按下面的顺序更新两份外层记录和 PKE 证书。第一份记录不读取 MLWE 与固定函数的数值场景。随后单独执行上面的 `--check` 并按[跨平台步骤](platform-checks.md)重跑各目标。

~~~powershell
python -B analysis/implementation_contract.py --functional-only --output analysis/results/pure-public-v5-functional.json
python -B analysis/implementation_contract.py --output analysis/results/pure-public-v5-contract.json
python -B analysis/pke_core_contract.py --exhaustive --output analysis/results/pke-core-semantics.json
~~~
