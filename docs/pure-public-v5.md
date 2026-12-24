# VCB-KEM v0.5 纯公钥 QROM 升级

本版本不使用发送方预共享秘密。双方只运行公钥封装和私钥解封装。变化集中在隐式拒绝路径，解封装私钥中的拒绝种子从 256 位扩展到 512 位。发送方不持有这个种子，也不需要与接收方建立额外秘密信道。

研究接口位于 [`src/vcb_kem/pure_public_v5.py`](../src/vcb_kem/pure_public_v5.py)。它保持 v0.4 的公钥、密文长度和 PKE，coins、有效密钥和拒绝哈希使用独立的 v0.5 域。v0.5 私钥多 32 字节，紧凑种子为 `d || z`，长度为 96 字节。拒绝哈希使用独立域 `VCB-KEM-1024/v0.5/J`。

本轮的[具体游戏定理](#直接从游戏计算损失)处理动态矩阵、种子表和挑战前自适应经典解封装。下面的硬件预算示例来自较早的条件定理，所需的前提与新定理不同。

## 为什么需要升级

旧纯公钥归约中的秘密前缀项为

\[
  2q_J\sqrt{2^{-256}}=2q_J2^{-128}.
\]

当量子查询数量接近 \(2^{96}\) 时，这一项会主导界。v0.5 的 512 位私有拒绝种子将它改为

\[
  2q_J\sqrt{2^{-512}}=2q_J2^{-256}.
\]

这只改善拒绝预言机项。正确性证书、XOF 种子替换和 MLWE 区分优势仍必须单独计入。它不会把操作次数自动转换成 MLWE 安全优势。

## 10,000 个逻辑量子比特的条件结论

宽度只限制同时活跃的逻辑量子比特。这里另给量子查询层数、额外经典调用和解封装总次数设定上限。模型为单密钥、单挑战、经典解封装、可编程 QROM 和理想前缀 XOF。没有发送方预共享秘密。

| 符号 | 含义 | 情景上限 |
|---|---|---:|
| \(w\) | 同时活跃的逻辑量子比特 | 10,000 |
| \(d\) | 量子查询层数 | \(2^{12}\) |
| \(c\) | 每类查询的额外经典调用 | \(2^{12}\) |
| \(q_D\) | 挑战前后合计的经典解封装次数 | \(2^{12}\) |
| \(n\) | 已计入 \(q_D\) 的挑战前解封装次数 | \(q_D\) |

[Lean](../formal/VCB.lean) 中 `ResourceSchedule.toBudget` 为每类派生查询分配 \(Q=c+wd\le 10001\cdot2^{12}\) 个槽位。解封装单独使用 \(q_D\)。令 \(A=q_G+q_D+1\)、\(B=q_G+2q_H+1\)、\(T=q_G+q_H\)、\(L=q_{RS}+q_X+184q_H\)。允许挑战前解封装时，`VCB.adaptive_ind_cca_512` 给出

\[
\begin{aligned}
|p-\tfrac12|
&\le n\,2^{-256}+2^{-342}
    +2q_J2^{-256}+2(A+B)2^{-171}\\
&\quad+2T\left(\sqrt{2^{-256}+84\alpha_4+\alpha_{88}}
 +2L2^{-128}\right).
\end{aligned}
\]

`--pre 0` 直接使用先挑战的 `VCB.conditional_ind_cca_512`，省去前两项。默认 `--pre 4096 --decaps 4096` 取挑战前次数的最大上界。指定较小的 `--decaps` 时应同时设置 `--pre`，使其不超过总次数。

### 哪些前提仍要给出

`VCB.public_margin_10k` 将两项数值限制合并为一个充分条件

\[
84\alpha_4+\alpha_{88}\le 99\cdot2^{-256}.
\]

在这个条件和上述预算下，先挑战的优势小于 \(2^{-65}\)。`VCB.public_adaptive_10k_64` 再计入挑战前损失，推出 \(|p-1/2|<2^{-64}\)。该结论要求给出 `PublicReduction512`、`Early` 对实际游戏的实例，以及覆盖两类派生区分器的 MLWE 优势上界。`PKEInterface.lean` 已闭合包装器方程到 `PKEModel`，`MLWENumeric.lean` 已核验 \(84\alpha_4+\alpha_{88}=85\cdot2^{-256}\) 满足联合不等式。两个 alpha 仍是外部密码学见证，宽度上限也不能单独保证该结论。

[混合记账程序](../analysis/mlwe_reduction.py)对 84 个单列混合和 1 个共享临时秘密的 88 行联合混合计算 \(84U_4(R_4^+(A))+U_{88}(R_{88}^+(A))\)。两个命令行入口默认保留符号式。给出 `--alpha4` 和 `--alpha88` 后，混合与资源情景使用同一对有理数。`satisfies_joint_premise` 检验充分条件，`nontrivial_under_2^-64` 比较该次计算的上界，二者分别记录。

[QROM 示例](../analysis/results/qrom-pure-public-v5.json)与[混合示例](../analysis/results/mlwe-pure-public-v5.json)显式取 \(\alpha_4=\alpha_{88}=2^{-256}\)，对应 \(85\cdot2^{-256}\)。这两个数仅用来复算条件定理。脚本按有理数向上舍入平方根，不从操作数或量子比特数推断 MLWE 优势。

## 实现对应的范围

- `v5_honest_roundtrip` 只要求当前这次底层解密成功。`v5_failure_subset` 证明诚实封装的密钥不一致事件包含在底层解密失败事件中，允许底层存在非零失败概率。`v5_reject_branch` 覆盖重加密不匹配时的拒绝密钥。
- [外层契约](../analysis/results/pure-public-v5-contract.json)检查 Python 运行时常量、解封装调用点的源码顺序、原生 C 入口注册、源码哈希和 Lean 声明的公理记录。KAT 和差分测试另外执行真实接口。
- [PKE 证明和重放](pke-formal.md)覆盖固定宽度算术、[NTT 与负循环卷积的等价性](../formal/NTT.lean)、两个保留坐标、编解码和 [BCH 恢复保证](../formal/BCHRecovery.lean)。每个 16 字节块对应 252 个传输位。在该块至多翻转 16 位时，两个解码模型都返回原始字节并验收。另核验了受限 GF 源码片段、通用栈指令提取器和校正缓冲区。通用 C 预处理、完整 Python 运行语义、编译器和最终二进制对应仍有证明义务。
- [固定表查询游戏](qrom.md#71-固定表的有限振幅游戏)已经构造 G 和 KDF 异或预言机与挑战禁查的经典解封装接口，给出允许解密失败的局部误差界和挑战行编程界。随机表联合分布、参考侧查询质量和允许解密失败的整体归约已在 `QROMMean.lean`、`QROMDraw.lean`、`QROMMass.lean`、`QROMReduction.lean`、`QROMFailure.lean` 与 `QROMFamily.lean` 中闭合。类型化 PKE 接口组合、固定 SHAKE 域分隔和确定性输出已经有可重放证据。实际全程序语义、MLWE 硬度见证和固定 SHAKE 到理想 XOF 的距离仍是条件。
- 固定 SHAKE256 与理想预言机的差距现在被单独记录为 `epsilon_xof` 桥接项，[固定 XOF 复算](../analysis/results/qrom-pure-public-v5-xof.json)把该项加到纯公钥 QROM 界。量子解封装、多用户组合、实现侧信道和实际量子硬件均未由该定理覆盖。

## v0.5 包装层与分步归约

[V5Composition.lean](../formal/V5Composition.lean) 中的 `Interface.constructed` 用带类型的 PKE 程序构建包装层。对任意位宽，`selectBits_correct` 把全零或全一掩码的选择式化简为逻辑选择。`masked_equation` 由此推出抽象解封装方程。`constructed_roundtrip` 只要求给定消息的底层解密成功。Python 检查器对照密钥生成、封装、解封装、摘要校验及其辅助函数的语法树，另以原生扩展核对两个选择位下的 131,072 个单字节组合。完整 C 与 Python 执行仍未形式化。

`XOF.framed_injective` 证明固定首字段长度时，给定域内的两字段拼接可唯一拆分。`domains_disjoint` 核对 v0.5 的 KDF、拒绝域与沿用 v0.4 的采样域的前 19 个 ASCII 字节，证明任意后缀也不能让三种输入相等。Python 核对实际 SHAKE 输入表达式和字段长度。域分隔本身不蕴含随机预言机安全性。

## 直接从游戏计算损失

固定实例 [`fixed_bound`](../formal/V5Fixed.lean) 在固定 SHA3-256 和 SHAKE256 下对带类型的 `adaptiveAPI` 给出条件界。它把[全种子终止证明](#固定-shake256-的全种子终止证明)接入通用的 [`dynamic_bound`](../formal/V5End.lean)。它使用一个公钥、均匀的 256 位密钥生成种子、私有的 512 位拒绝种子和有限工作空间。策略先按公钥和已收到的答复发出 `pre` 次经典解封装请求，再进入已有的挑战后量子游戏，查询预算为 `q`。挑战后禁查挑战密文。该模型没有挑战前的量子查询、叠加态解封装或独立开放的任意采样输入查询接口。

第一条路径 [`Loop.loop_bound`](../formal/V5LoopGame.lean) 把这个界传给两种[采样循环模型](pke-formal.md#从-c-字赋值到两个采样循环)。对任意初始系数缓冲区、策略和查询预算，采用 C 字赋值与逐组读取的游戏和采用 Python 倍增读取的游戏有相同的获胜概率。定理还给出一个对所有密钥种子都足够的共同轮次，并在该轮次使用原来的 `total5`。两条路径共享其余带类型 PKE 定义。这个等式消除了两种采样实现之间的差异项，不给出固定函数和理想随机表的距离上界。

令 μ = 2⁻²⁵⁶。按 [`total5`](../formal/V5Seeded.lean) 展开，零次查询也包含在内。

~~~text
|Pr[adaptiveAPI 获胜] − 1/2|
  ≤ pre μ + δfix + G + 2^256 δideal
    + 2 q √(2 (μ + D) + 8 q² μ + 2^−512) + E
~~~

### 挑战前的共同历史

[`pre_coupling`](../formal/V5History.lean) 让真实执行与推迟到挑战后重建的执行使用相同的密钥和随机抽样。推迟执行把禁查密文的答复填成零。只要真实历史没有请求该密文，`record_same` 就逐步证明请求集和答复列表保持相同，即使下一次请求依赖先前答复。

固定密钥后，能正确解密且命中已查询集合的消息数至多为该集合大小。其余命中计入解密失败。对均匀消息与密钥取平均，得到 `pre μ + δfix`。其中 `δfix = fixedError` 使用固定的公钥摘要和消息派生随机币，`δideal = errorRate (enc5 h) dec5` 使用理想采样实验。两项保留各自的分布。新入口无需调用者提供 `Early.couple` 或假设这两个失败率相等。

### 种子、采样表与查询质量

1. [`label_law`](../formal/V5Seeded.lean) 对任意固定哈希函数证明，从两张独立均匀表中按 ρ 和 σ 取出的矩阵与密钥采样位，和种子一起具有精确的乘积分布。哈希索引可以重合。证明只用到两张表独立，无需假定哈希输出均匀或无碰撞。
2. 临时采样保留整张由随机币索引的表，重复索引总是读同一行。[`refresh_identity`](../formal/V5Refresh.lean) 仅在隐藏挑战索引交换一行。参考路径独立于这个索引，受影响的查询质量平均至多为 `q μ`。`seed_refresh` 给出双向差界 `2 q √μ`。主定理使用 `refreshed_upper` 的单向界，把原质量限制在新鲜行质量的两倍加 `8 q² μ`，省去原接口中单独给定的种子损失。
3. `stage_change` 按 `Fin 84` 逐列更换公钥。第 85 步把共享临时向量生成的 4 + 84 行联合样本替换为均匀多项式。末次实验通过消息平移的双射和查询质量归一化得到 `last5_bound ≤ μ`，无需假定压缩后的密文字节均匀。

| 损失项 | 对应同一延迟策略的实验 |
|---|---|
| D | `diffs` 累加 `stage 0` 到 `stage 84` 的 84 个相邻查询质量绝对差，再加 `stage 84` 与 `last5` 的绝对差 |
| E | `typedCost` 累加 `labelGame → sampled → valid → fixed` 的三个胜率绝对差，依次换入实际种子扩展与采样、KDF、拒绝函数 J |
| G | `coinCost` 比较 `fixed` 与 `concrete`，把随机币表换成固定的 SHA3 派生 |

第一项 SHAKE 替换仍包含从独立理想表到实际采样流的差距。`label_law` 和换行证明没有将该差距置零。旧的 `api_adaptive` 和参数化数值示例保留用于对照，不能直接作为这里的数值证书。

### 两阶段共用一次失败计费

[`programs_bound`](../formal/V5ConcreteClosure.lean) 对上面的策略和同一组查询预算给出两条可选上界。令 `P` 为实际固定函数游戏的胜率，`I` 为保留自适应解封装前缀的理想采样与随机表游戏胜率。两者都使用同一个策略。新路径先做固定函数替换，再在理想游戏中推迟前缀。

~~~text
|P − 1/2| ≤ min(total5, Δ + pre μ + T
                         + 2 q √(2 (μ + R) + 8 q² μ + 2^−512))

Δ = |P − I|
T = E[ min(1, 一张理想表中不能正确解码的消息行数) ]
R = max(0, stage 0 − last5)
~~~

[`V5Adaptive.lean`](../formal/V5Adaptive.lean) 给出这条界的三个关键步骤。

1. **前缀只按查询数计费。** 固定公钥和完整应答表，解密前缀查询过的密文集合，至多得到 `pre` 个候选消息。交换隐藏消息坐标不会改变前缀记录。`prior_bound` 因而把候选集合含有挑战消息的概率限制在 `pre μ`。这一步无需假设每个密文都能正确解密。
2. **两段执行共用一张耦合后的表。** 若这张表没有解码错误，提前命中挑战密文必然使挑战消息进入候选集合。原表在挑战行以外与这张表一致，挑战行已由查询质量项覆盖。因此 `clean_coupled` 可以去掉其余错误标记。若存在错误，直接用两份胜率之差至多为 1。`prefix_point` 在取平均前合并这两种情形，`table_cost_le` 给出 `T ≤ min(1, 2^256 δideal)`。新路径无需另给 `δfix`。固定实现中的失败对胜率的影响仍可能包含在 Δ 中。
3. **查询质量只需单向上界。** 用于测量的策略仍是 `delayed p pre`。`mass_excess` 直接使用首尾质量之差的正部，`excess_le` 证明 `R ≤ D`。若只掌握逐步界，仍能使用 84 个公钥列变化和一次联合变化的绝对差之和。

`prefix_sampled` 把实际采样项接到共同前缀的 `realize`。从 `prefixIdeal` 出发，依次换入实际采样、有效密钥 KDF、拒绝函数 J 和 SHA3 随机币。`joint_gap_le` 证明联合差距 Δ 受这四个相邻胜率绝对差之和控制。此处每一步都保留自适应前缀，不能直接套用推迟前缀之后的 E 与 G。两条界取较小值，无需假设其中一条始终更紧。

该定理没有给出 Δ、T、R 的具体小量上界，也没有把公开向量吻合或侧信道统计用作安全前提。要从这个模型得到数值安全结论，仍需对所覆盖的策略族统一控制这些量。

### 从字节输入到条件失败率

[`V5ByteGame.lean`](../formal/V5ByteGame.lean) 把均匀的 96 字节紧凑种子和独立的 32 字节消息作为游戏输入。前者与 `(d,z)`、后者与消息字一一对应。双射保证取平均时没有改变各点的权重。它不证明操作系统实际提供的随机数服从这个分布。

挑战使用生成并重新解析的公钥。每次解封装都从紧凑种子重建私钥。对任意合规长度的种子和消息，`challenge_total` 与 `reply_total` 证明这两条路径不会解析失败，因此游戏无需为失败分支指定默认密钥。`play_eq` 在每次抽样上保留自适应记录、禁查规则和最终得分。`byte_game_eq` 再证明字节游戏的胜率与程序游戏相同，`byte_bound` 因而沿用上面的两条界。

[`V5RowFailure.lean`](../formal/V5RowFailure.lean) 进一步给出理想表失败项的精确表达式。先固定完整理想样本 k，包括由随机币索引的采样表。令 v 为一行均匀随机币，m 为消息。

~~~text
p(k,m) = E_v [ 1{ Dec_k(Enc_k(m,v)) ≠ m } ]
T      = E_k [ 1 − ∏_m (1 − p(k,m)) ]
~~~

`cap_product` 把截断的错误行数写为至少一行失败的指示量。`average_rows` 通过逐行交换和有限集合归纳，把条件成功概率化成乘积。`table_exact` 最后才对 k 平均。`row_bound` 将这个等式代入字节游戏。证明允许多行选中相同的随机币，也允许不同消息的条件失败率随 k 一起变化。提前对 k 平均再相乘通常会改变结果。[小表测试](../tests/test_v5_binary.py) 穷举两把钥匙各自的 27 种随机表来检查这一区别。

这里只有理想游戏的随机行参与交换。固定 SHA3 和 SHAKE 的实际输出没有被视为独立样本，Δ 与 R 仍需单独控制。即使已有这个乘积公式，也需要界定各行的解码失败率才能得到 T 的数值保证。

### 两种独立密钥读取方式

[`decoded_play`](../formal/V5DecodedGame.lean) 分别从 C 的整表校验与偏移读取、Python 的位累加器出发，证明两种执行在每次抽样时与 `play` 得分相同。两条路径使用相同的原始公钥字节计算摘要。[`decoder_equivalence`](../formal/V5Slices.lean) 还覆盖任意长度的错误输入，包含内嵌摘要不一致的私钥。`decoded_bound` 将前面的条件乘积公式和两条优势界引入这两个游戏。这个步骤没有新增 MLWE 或 SHA3/SHAKE 的假设，也没有为其差距给出数值证明。相关范围与源码检查见[独立密钥读取循环](pke-formal.md#独立密钥读取循环)。

### 实际字节游戏的条件数值界

[五条定理](../formal/V5DecodedGame.lean)给出同一个策略、同一组查询预算下的充分条件。结论对 C 和 Python 两个解码模型均成立。这里的优势为 `|Pr[获胜] − 1/2|`。**下表是调用定理必须提供的假设**，不表示已测得或已证明相应密码学差距足够小。

| 量 | 具体游戏中的含义 | 一组充分条件 |
|---|---|---:|
| n、q | 挑战前自适应经典解封装次数、挑战后模型中的查询预算 | n ≤ 2¹²，q ≤ 2²⁶ |
| u、v | 对推迟前缀的策略，84 个相邻公钥列实验各自的查询质量绝对差上界，以及末次 88 行联合实验的绝对差上界 | 各 ≤ 2⁻²⁵⁶ |
| s、k、j、c | 保留前缀，依次换入实际采样、有效密钥 KDF、拒绝函数 J 和 SHA3 随机币的四个相邻胜率绝对差上界 | 各 ≤ 2⁻⁶⁷ |
| δ | `errorRate (enc5 fixedHash) dec5` 的理想实验解码失败率 | ≤ 2⁻³⁴² |

**证明。** 取 μ = 2⁻²⁵⁶。`column_budget` 将首尾查询质量之差的正部 R 限制为至多 84u + v。在表中条件下，R ≤ 85μ。`prefix_budget` 用三角不等式给出 Δ ≤ c + s + k + j ≤ 2⁻⁶⁵。两项分别在各自的游戏中计费。四个固定函数差距没有用历史报告中的单个 XOF 示例数值代替。

`decoded_margin` 也可以直接接受 R ≤ 99μ 和 Δ ≤ 2⁻⁶⁵。令 T 为出错行的联合费用。[共享表的计费定理](../formal/V5Adaptive.lean)给出 T ≤ 2²⁵⁶δ ≤ 2⁻⁸⁶。`query_budget` 在较宽的 99μ 边界核验根号内的量，包含 q = 0 的情况。

~~~text
2(μ + R) + 8q²μ + μ² ≤ (2⁻¹⁰⁰)²
2q √(2(μ + R) + 8q²μ + μ²) ≤ 2⁻⁷³

|Pr[获胜] − 1/2|
  ≤ Δ + nμ + T + 2q √(2(μ + R) + 8q²μ + μ²)
  ≤ 2⁻⁶⁵ + 2⁻²⁴⁴ + 2⁻⁸⁶ + 2⁻⁷³ < 2⁻⁶⁴
~~~

`decoded_conditional64` 将表中逐项假设接到这个结论。[回归测试](../tests/test_implementation_contract.py)通过有理数独立复核边界。[功能报告](../analysis/results/pure-public-v5-functional.json)在 `conditional_scope` 中将 `numeric_premises_proved` 标为 `false`。对整个策略族的结论仍要求表中条件对每个允许的策略成立。这里直接限制 q，没有从逻辑量子比特数推出 q，也没有把早期正确性示例自动迁移到这个理想实验。

### 动态矩阵与程序接口

[`grow_terminates`](../formal/V5Dynamic.lean) 对长度正确且各次请求前缀一致的流给出充要条件。16 个多项式各自在某个有限的三字节对齐前缀内取得 256 个小于 3329 的系数，当且仅当从 768 字节开始的倍增过程能成功。`grow_c_output` 证明成功时顺序扫描和倍增取前缀给出相同系数。不同位置与种子可以在不同轮次成功。

[`key_unique` 与 `universal_api`](../formal/V5Universal.lean) 将成功轮次与公钥、挑战和所有带类型密文的答复关联起来。`realized_program` 证明带类型的加解密函数对任意消息、随机币和密文相等。`dynamic_bound` 从每个种子存在成功轮次推出存在同一个足够的轮次。`productive_bound` 可直接从每个派生矩阵满足上述条件推出公钥族存在。这里的有限最大值只用于证明，不能当作实际运行时的资源上限。

对于独立均匀的 12 位候选，[`rejection_law`](../formal/V5Rejection.lean) 还给出了任意候选数 k、目标长度 n 和测试函数 f 的精确分解。失败输出贡献零，成功输出按均匀的 n 元组取期望。

~~~text
expectation n k f = completion k n × uniformWords n f
completion k 0 = 1
completion 0 (n+1) = 0
completion (k+1) (n+1) = (3329/4096) completion k n
                       + (767/4096) completion k (n+1)
~~~

`conditional_poly` 取 n = 256。该等式在成功概率为零时也成立。只有成功概率为正时才能除以它得到条件分布。这是独立的理想采样结论，固定 SHAKE 的输出没有被假设成独立候选。

### 固定 SHAKE256 的全种子终止证明

**结论。** 对每一个 256 位矩阵种子 ρ 和 4 × 4 矩阵中的每个位置，Lean 定义的 SHAKE256 流都能提供至少 256 个规范系数。[文件中的 `all_seeds` 与 `matrix_total`](../formal/V5Termination.lean) 直接量化 ρ。它们甚至覆盖没有被密钥派生函数选中的 ρ，无需对种子分布、哈希随机性或成功概率作假设。

1. **具体置换。** [`V5Keccak.lean`](../formal/V5Keccak.lean) 使用 5 × 5 个 64 位字和 24 轮固定常数。对 θ，先从输出相同推导出两份列奇偶校验的差满足位递推关系。将递推跨度连续加倍六次，位下标在模 64 下回到原位，剩下的五列布尔关系只有零解。ρ 和 π 的下标与旋转可逆，χ 按单个位平面穷举五列关系，ι 使用同一个常数异或。`steps_eq` 把实际执行的数组更新与函数式轮定义对应起来。`permute_injective` 和 `returns` 由此给出每个初态的正返回周期，无需额外的置换公理。
2. **单块填充。** 矩阵输入的 19 字节域、标签长度、标签、32 字节种子和两个位置字节共 55 字节。按 [Keccak 规格](https://keccak.team/keccak_specs_summary.html) 的 SHAKE256 参数，速率是 136 字节，域后缀为 `0x1f`，末字节异或 `0x80`。[填充证明](../formal/V5Sponge.lean)给出首次置换前状态在偏移 64、65、66 上全为零。
3. **严格对齐。** 令 p 为该状态的任意正返回周期。第一个输出块来自第一次置换。对任意已处理的三字节组数 n，取 t = p(n+1)，k = 136t − 24。第 3t 次置换返回填充态，且从零计数的第 k 组起点满足

   ~~~text
   3k = 136(3t − 1) + 64，    k ≥ n
   ~~~

   因而第 k 组恰好读到上述三个零字节。两个 12 位候选值都是零，均小于 3329。该选择处理了 136 不能被 3 整除的情况。`good_mono` 与 `pair_growth` 保证可在任意已有前缀之后再取得两个接受值。归纳 128 次即得所需长度。
4. **接入游戏。** [`V5Fixed.lean`](../formal/V5Fixed.lean) 用 `Nat.find` 定义首个成功轮次。`least_success` 排除更早的成功，`same_key` 证明所有成功轮次生成同一公钥。`fixed_api` 把该公钥与任意挑战、禁查规则和掩码解封装连接，`fixed_bound` 将其代入上方条件界。该定理无需外部提供流、一致性、成功轮次或固定哈希函数。

5. **统一有限前缀。** [`V5Uniform.lean`](../formal/V5Uniform.lean) 把 Keccak 状态视为 1600 位有限状态。有限状态碰撞给出周期 `p ≤ 2^1600`，填充帧在周期返回后连续出现三个零字节。由此得到 `sufficient_limit`，证明 `blockSize 1607` 对所有 256 位矩阵种子都足够。`key_limit` 和 `firstRound_le` 把同一轮次传到固定公钥。这个数字是数学证明的统一前缀，不是实现的重试上限，也不是现实资源承诺。

6. **循环停止位置。** 在上述成功轮次内，[`count_first`](../formal/V5LoopGame.lean) 为每个位置选择最早能填满的三字节组。[`stopped`](../formal/V5PythonLoop.lean) 同时给出两种停止状态与最小扩容次数。即使最后一组的第一个候选已经填满，两边也恰好消耗相同的完整三字节组。

这项证明没有改变采样算法或引入备用系数。1607 只出现在形式化的统一上界定理中，程序仍按原来的倍增策略运行。它只保证数学模型能在有限步内返回。周期可能非常长，不能据此保证现实机器在时间、内存、输出长度或整数范围限制内完成。独立候选的拒绝采样分布定理也没有被用于推断固定 SHAKE 的分布。

**剩余证明义务**包括在适用资源范围内控制 Δ、T、R，或为原路径给出 D、E、G 与两项失败率上界，建立现实资源下的采样保证，以及覆盖实际 C 内存、编译器和 Python 运行时。上述界本身不能推出某一量子硬件规模下的安全位数。[三语言回放](pke-formal.md#纯公钥游戏回放)与[逐次耗时](side-channel.md)各自核对有限证据，耗时统计没有进入优势界。

## 复验

先按[工具链说明](qrom.md)准备 Lean 和 mathlib。在项目根目录运行以下命令。不带参数的纯公钥与混合分析命令显示默认符号式。带数值参数的命令只重算早期示例。修改源码后，先保留旧证书供对比，再重新生成外层契约和 PKE 证书并独立核对。

如只需核对功能对应，在 Lean 报告生成后运行 `python -B analysis/implementation_contract.py --functional-only --output analysis/results/pure-public-v5-functional.json` 即可得到[独立功能记录](../analysis/results/pure-public-v5-functional.json)。该模式不加载旧的 MLWE 参数和 XOF 数值示例。默认的完整核对仍检查两类历史证书。

~~~powershell
python -B scripts/build_native.py
python -B analysis/v5_path_contract.py
python -B scripts/verify_qrom.py --output analysis/results/qrom-lean.json
python -B analysis/implementation_contract.py --functional-only --output analysis/results/pure-public-v5-functional.json
python -B analysis/pure_public_v5.py
python -B analysis/mlwe_reduction.py
python -B analysis/pure_public_v5.py --alpha4 "2^-256" --alpha88 "2^-256"
python -B analysis/mlwe_reduction.py --alpha4 "2^-256" --alpha88 "2^-256"
python -B analysis/mlwe_bound_certificate.py --alpha4 "2^-256" --alpha88 "2^-256"
python -B analysis/xof_contract.py --epsilon-xof "2^-256"
python -B analysis/xof_bridge.py --epsilon-xof "2^-256"
python -B analysis/implementation_contract.py --output analysis/results/pure-public-v5-contract.json
python -B analysis/pke_core_contract.py --exhaustive --output analysis/results/pke-core-semantics.json
python -B analysis/pke_core_contract.py --check analysis/results/pke-core-semantics.json
python -B scripts/verify_research.py
~~~
