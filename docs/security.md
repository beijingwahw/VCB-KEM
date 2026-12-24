# 安全评估

状态：设计评估阶段的工作草案。本文尚未为任何候选参数集给出安全结论；后续必须随构造和参数变更同步更新。

## 1. 结论边界

本项目只交付研究原型。算法可运行、随机往返测试通过、已知答案测试一致，都不能证明抗经典或量子攻击，也不能证明实现没有侧信道。未经独立密码分析和审计，不得用于真实数据或生产系统。

设计目标是保留可归约到公开 Module-LWE 假设的结构，并为每个最终参数集提供可复算的攻击成本、解密失败率和性能数据。不能把 NIST 安全类别、Core-SVP 估算或仿真结果称为实际安全证明。

## 2. ML-KEM 基线

基线以 [NIST FIPS 203](https://csrc.nist.gov/pubs/fips/203/final) 为准，而不是第三轮 Kyber 提交文档。NIST 页面在 2025-11-17 添加了潜在勘误提示；实现和对比时必须同时核对该页面的勘误表。本项目在 2026-10-24 核查时该提示仍存在；已下载并读取 `fips-203-potential-updates.xlsx`，其中仅涉及 zeta 数组说明和 Algorithm 15 的注释，不改变矩阵、FO 或线格式。基线还明确采用最终版的 `G(d||k)`、共享密钥不加入密文哈希、隐式拒绝 `J(z||c)`。

| 参数集 | NIST 类别 | n | q | k | η₁ | η₂ | dᵤ | dᵥ | 公钥字节 | 密文字节 | FIPS 203 所列 DFR |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| ML-KEM-512 | 1 | 256 | 3329 | 2 | 3 | 2 | 10 | 4 | 800 | 768 | 约 2⁻¹³⁹ |
| ML-KEM-768 | 3 | 256 | 3329 | 3 | 2 | 2 | 10 | 4 | 1184 | 1088 | 约 2⁻¹⁶⁴ |
| ML-KEM-1024 | 5 | 256 | 3329 | 4 | 2 | 2 | 11 | 5 | 1568 | 1568 | 约 2⁻¹⁷⁴ |

三者的共享密钥均为 32 字节。表中的类别是相对 AES 密钥搜索资源的类别，不是实测攻击位数，也不表示 Core-SVP 指数应等于 128、192 或 256。

ML-KEM 使用 K-PKE 和带隐式拒绝的 Fujisaki–Okamoto（FO）变换。单独的 K-PKE 不是 CCA 安全 KEM；不能只实现底层格运算就声称具有 ML-KEM 的安全性。

项目基线 `src/mlkem_ref/mlkem.py` 已通过固定版本的 NIST ACVP 样例。ML-KEM-512、768、1024 各有 25 个 KeyGen、25 个 Encaps、10 个 Decaps 和 20 个密钥检查，合计 240 例。[报告](../analysis/results/acvp.json)只覆盖参考实现与样例的一致性。

## 3. 已有设计与创新性边界

以下事实限制了本项目可以诚实声明的创新范围。

| 工作 | 已有机制 | 对本项目的限制 |
|---|---|---|
| [NewHope](https://www.usenix.org/conference/usenixsecurity16/technical-sessions/presentation/alkim) 及 [NIST 版本](https://newhopecrypto.org/data/newhope.pdf) | RLWE、reconciliation、多系数编码、密文压缩 | 不能声称首次使用 reconciliation 或多系数编码。 |
| [LAC](https://eprint.iacr.org/2018/1009) | Ring-LWE、小模数、BCH 纠错 | 不能声称首次以 BCH 降低格密码解密失败率或压缩参数。 |
| [Saber](https://www.esat.kuleuven.be/cosic/pqcrypto/saber/files/saberspecround3.pdf) | Module-LWR、确定性舍入和多个 2 的幂模数 | 不能把去掉显式噪声或低位压缩本身作为创新。 |
| [HILA5](https://eprint.iacr.org/2017/424) 与 [Round5](https://eprint.iacr.org/2019/090) | 确定性 reconciliation、纠错、相关误差分析 | 不能忽略相关性而直接套用独立误码模型。 |
| [FrodoKEM](https://frodokem.org/files/FrodoKEM-specification-20200930.pdf) | 每个矩阵元素打包多个消息比特 | 多比特打包本身不是创新。 |
| [Minal / Tailorable codes](https://tches.iacr.org/index.php/TCHES/article/view/12213)，TCHES 2025 | 面向格 KEM 的可裁剪码和紧凑 ML-KEM | 必须比较具体码、密文格式及无 CLT 独立性假设的 DFR 方法。 |
| [Semi-Compressed CRYSTALS-Kyber](https://arxiv.org/abs/2407.17684) | Lloyd–Max 量化、8-PAM、Gray 映射、缩短 BCH | 这些编码技术的组合不能作为首次提出。 |
| [P-Kyber / truncated P-Kyber](https://eprint.iacr.org/2025/1583)，ASIACRYPT 2025 | 密文打包、跨层格编码、固定 256 位消息时删除冗余密文分量 | 必须排除候选格式只是该工作的特例。 |
| [BW-KEM](https://doi.org/10.1007/978-3-032-26731-3_3)，PKC 2026 | MLWE 与 Barnes–Wall 格联合调制和纠错 | 不能只凭有压缩就声称优于已有格码方案。 |

[Micciancio–Schultz, CRYPTO 2023](https://eprint.iacr.org/2023/525) 还给出了纠错与密文量化的统一理论，参数设计必须考虑速率与量化损失，不能把编码增益当作无成本收益。

因此，本项目不能把“MLWE 加纠错码”“多比特调制”“截短 v”分别或组合起来就宣称为原创。可接受的增量必须落实到明确的线格式、可复核参数点、证明或 DFR 方法；若详细对照后与已有方案等价，应改称复现，不能包装为新算法。

## 4. 候选筛选记录与当前方向

所有候选必须保留标准 LPR/MLWE 公钥和临时秘密结构，消息编码、量化及坐标选择只能是公开确定性函数。消息熵固定为 256 位，校验位和未使用的码字空间不得计入秘密熵。任何尺寸变化都必须与相同 MLWE 核心和明确成本模型下的 ML-KEM 比较。

### 4.1 已排除的 HV-256 参数点

原 HV-256 候选使用单个 ML-KEM-768 秘密向量、128 个 v 系数、384 位 BCH 和 8-PAM/Gray。判重表明它不是 truncated Pℓ-Kyber 或 Minal 的字面特例，但仍属于已有的横向 coded-Kyber 路线，不能把编码机制本身作为创新。

初步离散卷积筛选得到单系数噪声标准差约 76.51；在 dᵤ=10,dᵥ=4 时，平均原始比特误码约 7.56×10⁻⁴，最大逐电平误码约 1.17×10⁻³。即使额外采用并不成立的 384 比特独立假设，纠正 14 位错误的尾部也只有约 2⁻⁶⁸ 至 2⁻⁵⁸。dᵥ=5 的余量不足，dᵥ=6 只能进入下一步筛选，不能视为严格 DFR 结果。这些数值必须由后续项目内脚本复现。

该参数点已排除，不进入实现。原因不是功能不正确，而是无法给长横向 BCH 的相关噪声提供合理严格界，且独立模型下的初筛余量也不够。

### 4.2 当前 VCB-KEM 候选与独立性限制

当前 v0.4 候选采用两个缩短 BCH(252,128) 码块、84 个秘密层、两个固定环坐标和 8-PAM/Gray，完整构造见 `docs/spec.md`。两个码块的失败只用 union bound 合并；同一 PAM 符号的三个比特按联合错误计数处理。

[Pℓ-Kyber §3.1](https://arxiv.org/pdf/2504.17185v2) 的多秘密归约可作为安全论证起点，但不能未加审查地继承其“同列噪声无条件相互独立”结论。一个简单的标量例子是 \(N_i=e_i r-s_i e_1+e_{2,i}\)：给定共享的 r,e₁ 时，各层条件独立，但条件方差随共享值变化。因此条件独立不能自动推出无条件独立。

第 6.2 节的确定性范数分析已处理这一相关性，不再需要层间无条件独立或 u 均匀性假设。独立层 Chernoff/卷积结果仍只作为模型对照，与严格上界分开报告。

v0.4 密文为 1576 字节，比 ML-KEM-1024 多 8 字节，封装钥约为其 82.3 倍。该方案不声称密文、总通信量、密钥存储或性能优于 ML-KEM；其研究增量是特定码布局、线格式和可审查的相关噪声分析。

## 5. 经典与量子攻击成本

最终参数评估必须分别考虑公钥和密文所暴露的 MLWE 实例，至少覆盖 primal、dual 和小秘密攻击；适用时检查 dual-hybrid、BKW、Arora–Ge 及针对解密失败的攻击。还要说明模格结构、样本数量、CBD 秘密和压缩误差是否超出所引用估算器的模型。

可复核估算至少记录：参数、分布、估算器 Git 提交、调用命令、成本模型、内存模型和输出。优先使用 [lattice-estimator](https://github.com/malb/lattice-estimator)，并用 [CRYSTALS security-estimates](https://github.com/pq-crystals/security-estimates) 复算历史 Core-SVP 口径。理论基础包括 [Albrecht–Player–Scott](https://eprint.iacr.org/2015/046) 和 [MATZOV 的 dual attack 报告](https://zenodo.org/records/6412487)。

历史 Core-SVP 模型采用：

\[
\delta(\beta)=\left(\frac{(\pi\beta)^{1/\beta}\beta}{2\pi e}\right)^{1/(2\beta-2)},
\qquad T_{cl}^{core}\approx 2^{0.292\beta},\qquad T_q^{core}\approx 2^{0.265\beta}.
\]

其中筛法指数分别对应 [BDGL](https://eprint.iacr.org/2015/1128) 和历史脚本采用的量子成本模型。Core-SVP 忽略多次 SVP 调用、内存和真实门成本，不能作为唯一攻击估算。历史上的 Kyber v3.02 文档报告 primal-only Core-SVP 经典约 118/182/256、量子约 107/165/232；这些数值只属于该版本和模型，不能继承给新参数。

### 5.1 当前 Core-SVP 复算结果

复现命令为 `python analysis/core_svp.py`，完整输出位于 `analysis/results/core-svp.json`。项目脚本使用固定 CRYSTALS 提交中的公式并缓存 BKZ 形状；原始未缓存脚本也已独立运行，向下取整结果完全一致。输入为 \(n=1024,q=3329,\sigma=1\)，对应 CBD(2)。

| 攻击与成本模型 | 单目标 log₂ 成本 | 84 目标敏感性 log₂ 成本 |
|---|---:|---:|
| primal，经典筛 | 256.7985 | 250.4062 |
| primal，量子筛 | 232.8960 | 226.5036 |
| dual，经典筛 | 253.8737 | 247.4814 |
| dual，量子筛 | 230.2434 | 223.8511 |
| primal，plausible 模型 | 182.2015 | 175.8091 |
| dual，plausible 模型 | 180.1263 | 173.7340 |

最优 primal 参数为 \(m=860,\beta=878\)，dual 为 \(m=838,\beta=868\)。把样本上限从 1280 扩展到 4096 后这些参数和成本均未改变。VCB 每个公钥秘密列有 1024 个标量样本；密文实际有 1024 个 `u` 坐标和 \(2\times84=168\) 个保留的 `v` 坐标， uncompressed 模型上限是 1192，而不是 ML-KEM 的 1280。以 1192 为上限重算后，最优参数和成本不变，见 `analysis/results/core-svp-eta1.json`。

旧分析中的 22784 不能解释为实际可用样本：84 个公钥列有不同秘密，且每个密文层只传两个 `v` 坐标。它仅在独立敏感性脚本中保留为人工假想的样本上限，不得用于声称额外样本攻击优势；不能据此排除其他样本组合或攻击。

84 目标一列仅按 \(\log_2 84=6.3923\) 扣减，作为直接多目标攻击的粗略敏感性指标，不是最优多目标攻击证明。旧草案的 85 倍也只是归约敏感性参数（\(\log_2 85=6.4094\)），其成立条件和精确损失必须由具体 IND-CCA 归约确认，不得从上述数值重复扣减。压缩提示和共享临时秘密也未被简化模型完整覆盖。

维护版 `lattice-estimator` 的固定参考提交为 `f31b86fe490ab11abb4a69efa13007583791e10a`，已在本地隔离容器的 Sage 10.10 环境中真实执行。版本、命令和原始输出见 `analysis/results/estimator-smoke.txt`、`modern-attacks.txt` 和 `modern-attacks.json`；模型、异常和结果解释见 `docs/attacks.md`。这些结果没有覆盖模格专用算子、联合压缩/相关噪声、最优多目标及全部解密失败攻击，也没有给出实际内存和量子门成本，不能据此宣称 NIST 类别或完整经典/量子安全位数。

### 5.2 精确 top-G 攻击优势下界

[docs/mlwe-advantage.md](mlwe-advantage.md) 与 `analysis/mlwe_advantage.py` 按 CBD(1) 秘密的精确重量分层计算 top-\(G\) 命中概率 \(p_G\)，并对完整区分器给出
\[
L_G=p_G-\min(1,G\phi),\qquad \phi=(3/3329)^{256}.
\]
该下界同时适用于单列 \(\alpha_4\) 和共享 \(r\) 的联合 88 环样本 \(\alpha_{88}\)。real 接受率下界为 \(p_G\)，uniform 误报由保留行和 union bound 控制，顺序枚举成本至多为 \(4G\) 次环乘法；内存、系数运算和实际门成本并未因此得到完整覆盖。

这些是特定资源下的**攻击优势下界**，不是 \(\alpha_4,\alpha_{88}\) 的困难性上界，不能代入 \(84\alpha_4+\alpha_{88}\) 作为安全结论。目前仍没有可用于安全归约的非平凡 MLWE 优势上界数值，也没有由此得到非平凡的 CPA/IND-CCA 数值安全上界。复现命令为：

```bash
python analysis/mlwe_advantage.py
python -m unittest discover -s tests -p "test_mlwe_advantage.py" -v
```

### 5.3 资源显式的列表恢复困难性

[docs/mlwe-hardness.md](mlwe-hardness.md) 给出一条新的保留行归约：任意在 \(m-1\) 个环样本上输出至多 \(G\) 个候选的恢复器，都可转成 \(m\) 样本判定区分器，满足
\[
\delta_{m-1,G,j}(L)
\le\alpha_m^*(\mathcal R^+_{m,G}(L))+\min(1,G\phi),
\qquad m\in\{4,88\}.
\]
构造只调用恢复器一次，验证至多花费 \(4G\) 次环乘法；单列和联合实例分别只给恢复器 3 和 87 个带响应样本。均匀端逐候选通过概率恰为 \(\phi=(3/3329)^{256}\)，列表误报只取 union bound，不要求候选独立。这是判定困难性蕴含恢复困难性的条件定理，不是最坏情形格困难归约或判定优势数值上界；目前仍不能据此给出安全位数。

## 6. 解密失败率

对支撑集为 \([-\eta,\eta]\) 的中心二项分布 CBD(η)，单系数概率为：

\[
\Pr[X=x]=2^{-2\eta}\binom{2\eta}{x+\eta}.
\]

对 \(d\) 位压缩，应按 FIPS 203 的精确舍入规则枚举 \(x\in\mathbb Z_q\)。定义 \(\Delta_d(x)\) 为原值减解压值的中心剩余；不能用连续均匀分布替代。无公钥压缩时，单系数噪声的初始模型为：

\[
N=e^Tr-s^T(e_1-\Delta_u)+e_2-\Delta_v.
\]

其中各项含义和符号必须随最终构造核对。对独立系数乘积作精确分布乘积，再进行离散卷积，可以得到单系数分布 \(F\)。应记录尾部截断位置和高精度误差；普通 Monte Carlo 不可能测出 2⁻¹⁰⁰ 量级的失败率。

一比特调制的简单上界可对全部消息系数取 union bound，例如：

\[
\delta\le n_0\Pr[|N_0\bmod^\pm q|\ge q/4].
\]

这个上界不需要声称不同系数独立。若使用纠错码，只有证明信道比特独立时才可直接使用二项尾界；Ring/Module-LWE 的共享秘密与卷积会造成相关错误，不能擅自写成 \(\binom{N}{t+1}p^{t+1}\)。还必须区分最坏消息与随机消息，并满足所选 FO 定理的 correctness 条件。

可参考的无 CLT 独立性假设分析包括 Minal 和 truncated P-Kyber；相关错误和解密失败攻击见 [D’Anvers 等](https://eprint.iacr.org/2018/1172)、[解密失败影响](https://eprint.iacr.org/2018/1089)及 [LAC 失败攻击](https://eprint.iacr.org/2019/1308)。

### 6.1 可复现的数值结果

本小节的独立层数值包含历史 v0.1（η=2、du=10、dv=6）对照，不能当作 v0.4 的最终参数或严格上界；v0.4 的确定性结果见第 6.2 节。复现命令为 `python analysis/dfr.py`，默认输出当前参数到 `analysis/results/dfr.json`；历史参数须显式指定。脚本改编自 [CRYSTALS security-estimates 的固定提交](https://github.com/pq-crystals/security-estimates/tree/75c26949a902ca297b181375bfb7cfaf22cce784)，改用本项目实际的半向上舍入，逐层记录剪枝质量，并直接计算 Gray/8-PAM 的符号内联合误码。运行使用双精度浮点和稀疏离散卷积，不是形式化高精度证明。

| 指标 | ML-KEM-1024 基线模型 | 历史 VCB v0.1 模型 |
|---|---:|---:|
| k,dᵤ,dᵥ | 4,11,5 | 4,10,6 |
| 单系数噪声方差 | 3345.0767 | 3220.8125 |
| 2-PAM（1 比特）单系数尾部 | 7.1201×10⁻⁵⁶ | 8.3248×10⁻⁴⁹ |
| 256 系数 2-PAM union bound | 2⁻¹⁷⁵·¹⁹⁶ | 2⁻¹⁵¹·⁷¹⁷ |
| 平均原始 PAM 比特误码 | 不适用 | 2.67286×10⁻⁵ |
| 最大逐电平/平面误码 | 不适用 | 1.25052×10⁻⁴ |
| 独立层模型码块/双块上界 | 不适用 | 约 2⁻¹⁴¹·⁴¹ |
| 不使用层间独立假设的 Markov 界 | 不适用 | 仅约 2⁻⁸·⁶⁶ |

ML-KEM 基线的约 2⁻¹⁷⁵·²⁰ 与 FIPS 203 的约 2⁻¹⁷⁴ 接近，是对卷积实现的 sanity check，不是对 VCB 的安全认证。VCB 的 2-PAM union bound 仅作参考，并不描述其实际 BCH 解码。

VCB 模型使用 \(\theta=6.92244\)，对 84 个符号取逐电平最大 MGF，并对两个码块取 union bound。其约 2⁻¹⁴¹·⁴¹ 结果保留同一 PAM 符号内三比特的相关性，但假设不同层噪声独立。剪枝阈值 2⁻²⁰⁰、2⁻²⁵⁰、2⁻³⁰⁰ 下结果至少稳定到小数点后 8 位；2⁻³⁰⁰ 运行时累计剪枝质量约 2.12×10⁻⁸⁹，最终保留质量和约为 0.999999999989。

共享随机数的简化标量模型给出 \(E[N_1^2N_2^2]-E[N_1^2]^2=3\)，再次说明不能自动假设无条件独立。Markov 界只使用上述单系数边缘模型和 \(W\ge17\) 的失败事件，虽然不需要层间独立，但过于宽松，不能用来证明目标 DFR。因而，**独立层 Chernoff/卷积结果只能作为模型对照，不能单独作为严格相关噪声上界**。第 6.2 节的确定性范数分析和消息无关包络给出逐密钥最坏消息意义下的上界，满足 `docs/ind-cca.md` 的 FO correctness 量词；这不等于 NIST 类别、实际抗量子安全性或生产可用性。

### 6.2 条件界审查与参数迁移

后续独立审查确认，条件层独立、CBD 矩母函数的凹性、PAM 决策区域扩张和 BCH Chernoff 公式可以保留，但当前 \(X^{256}+1\) 商环不是有限域。非零临时多项式也可能是零因子，因此“非零 r 就有 1024 个独立均匀的 u 系数”不成立。`analysis/results/correlation.json` 中的 `-172.21` 等结果只是这一额外理想化假设下的模型，**不是当前环上的严格 DFR 上界**。

尝试不可约商环可以恢复均匀性，但会改变乘法权重、噪声和具体代数攻击假设，当前不采用该路线。`analysis/field_check.py` 只作为不可约性测试工具保留，不表示换环方案已获接受。

较简单的替代路线是保留原环并采用 CBD(1)，使用确定性量化误差上界，完全取消 u 均匀性假设。令 \(B=\max_x|\Delta_u(x)|\)、\(C=2048B^2\)、\(U=\|r\|^2+2\|e_1\|^2+C\)，则
\[
\|e_1-\Delta_u\|^2\le2\|e_1\|^2+2\|\Delta_u\|^2.
\]
`analysis/deterministic_correlation.py` 保留条件层独立、2049 项 CBD 矩母函数、PAM 决策包含、范数 Chernoff 和两码块 union bound，并新增消息无关包络。令 \(N^0\) 不含消息和 \(\Delta_v\)，对 Gray/Hamming 重量至少为 w 的所有符号对取最小扩张决策距离 \(\tau_w\)，再定义 \(\bar W=\max\{w:|N^0|_q\ge\tau_w\}\)。任意消息及任意完整密钥 selector 的实际错误权重都逐点不超过 \(\bar W\)，因此可在取最坏消息前消去 selector。

正式参数为 `eta=1,du=11,dv=8`。精确枚举给出 du=11 的误差计数 `{-1:641,0:2048,1:640}`，所以 B=1、C=2048；dv=8 的最大误差为 7。取 T=4148 时范数尾部实际阈值为 T-C=2100，条件方差代理为 4149，包络阈值是 `(201,617,1033)`。最终
\[
\boxed{\delta_*=\mathbb E_K[\max_m p_{K,m}]\le D_{env}\approx2^{-159.981819457622}.}
\]
范数项约 `2^-184.518365652671`，双码块包络项约 `2^-159.9818195169`。该结果满足 HHK/Jiang 的逐密钥最坏消息 correctness 量词；旧固定消息参考值 `2^-142.993144704755` 只作历史对照。完整证明和高精度复核见 `docs/ind-cca.md`，数值复现见 `analysis/results/deterministic-correlation.json`，不称为形式区间算术证书。

**更新。** 当前 [FO 正确性证明](correctness.md)以相同量词保留共享量的联合矩，给出 \(\delta_*<2^{-342}\) 的理想模型上界。上段范数界和所引文件为历史记录。证书不依赖连续优化或浮点舍入，量化映射按每个输入的条件分布计数。此变化只影响正确性项。

密文为 1576 字节，比 ML-KEM-1024 多 8 字节，不能再声称密文节省。实现、规格、版本域分隔和项目 KAT 已迁移到 v0.4，真实随机 API、16 组确定性消息及不同密文区域篡改测试均已通过。CBD(1) 的历史 Core-SVP 最弱 dual 的 84 目标敏感性约为经典 `2^225.25`、量子 `2^203.69`。这些数值只用于与 `docs/attacks.md` 中实际运行的维护版模型对照，不是完整安全证明，也不能据此忽略模格、联合压缩、最优多目标和失败增强攻击的剩余限制。

## 7. CCA 变换与实现要求

最终构造必须与一个明确版本的 FO 定理对应，而不是只写“采用 FO”。理论参考为 [Hofheinz–Hövelmanns–Kiltz](https://eprint.iacr.org/2017/604)，哈希前缀设计另参见 [Duman 等](https://eprint.iacr.org/2021/1351)。至少审查：

1. 封装时由消息和公钥哈希确定性导出加密随机数，消息从独立安全随机源生成。
2. 解封装必须完整重加密并比较原始线格式；不能仅比较解码后的值。
3. 对每个等长无效密文，始终返回由秘密 z 和完整密文导出的拒绝密钥。解码失败不得返回可区分错误或提前退出。
4. 固定公钥、秘密钥和密文长度，检查公钥系数范围及所有保留位；规范化舍入、环绕、位序和截断坐标。
5. 矩阵扩展、噪声采样、消息哈希、共享密钥和拒绝密钥使用显式算法、版本、参数及用途域分隔。
6. 分析底层 PKE 的最坏情况正确性、消息空间和 ciphertext-spread 条件，并计入 QROM 损失。
7. 参考实现若不具常数时间，必须明确披露；纠错解码早停和秘密相关分支需要专门评估。相关风险见 [BCH 等时实现](https://eprint.iacr.org/2019/155)与 [纠错码时序攻击](https://eprint.iacr.org/2019/292)。

最终交付还应与 NIST ACVP 的 [ML-KEM KeyGen](https://github.com/usnistgov/ACVP-Server/tree/master/gen-val/json-files/ML-KEM-keyGen-FIPS203) 和 [Encap/Decap](https://github.com/usnistgov/ACVP-Server/tree/master/gen-val/json-files/ML-KEM-encapDecap-FIPS203) 向量交叉验证基线。自定义方案生成的向量只能称为项目确定性 KAT，不能称为 NIST 官方测试或安全认证。

### 7.1 当前归约与实现审查

[当前 QROM 条件定理](qrom.md)采用单密钥、单挑战、挑战前后经典解封装的游戏。有效消息使用 \(H(m,c)\)，拒绝使用独立 \(J(z,c)\)。在公开模拟器中保留整个挑战密文列，并对消息恢复事件使用 84 次单列和一次联合混合。Lean 已检查固定表联合分布、参考查询质量、允许解密失败的 IND-CCA 归约以及自适应组合定理。类型化 `PKEInterface` 已证明包装器方程组合到抽象 PKE 游戏，`analysis/implementation_contract.py` 继续绑定 Python/C 源调用顺序、运行时 KAT 和源哈希。全程序执行语义仍未完成。固定 SHAKE 通过独立 `epsilon_xof` 桥接项连接到理想 XOF，两个 MLWE alpha 仍是显式外部前提。第 5.2 节的下界无法提供所需的安全上界，当前仍无具体安全位数。

[PSK512/v1](psk.md)是另行预置独立均匀秘密的实验模式。`ten_thousand` 的前提还包括理想掩码预言机及完整资源上限。该结论不覆盖默认公钥模式。

[纯公钥 v0.5](pure-public-v5.md)把拒绝种子扩展为 512 位，并给出 10,000 逻辑量子比特、\(2^{12}\) 查询层和显式 MLWE 区分优势假设下的小于 \(2^{-64}\) 的条件界。该界现在显式加上固定 SHAKE 到理想 XOF 的 `epsilon_xof` 距离项，仍不等价于无外部假设的标准模型证明。

未修复实现的侧信道基线位于 `analysis/results/side-channel-before.csv` 和 `side-channel-before.json`，BCH16 微基准平均比 BCH0 慢约 0.979 ms。历史 Python 固定工作量修复仍有显著的 BCH16/BCH17 残余时序差，不能作为恒定时间证据。当前 BCH 与 PKE/FO 已改为必需的固定宽度原生扩展，秘密核心不再执行 Python 大整数，缺失扩展时明确失败而非回退；原生与独立参考差分、KAT 和打包自检保持通过。`analysis/results/bch-native-timing.json` 保留早期原生二进制的 1024 条记录，未复现旧的显著组间差异；当前发布另做秘密污点控制流诊断及目标 CPU 核心周期测量。统计不显著、局部机器码审计和有限样本仍不证明恒定时间；未测编译器、微架构、微架构效应及独立生产审计仍是阻断项，不能用 `hmac.compare_digest` 或局部结果替代。详见 `docs/side-channel.md`。
