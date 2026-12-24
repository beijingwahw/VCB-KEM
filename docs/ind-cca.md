# VCB-KEM-1024 v0.4：IND-CCA 归约

**当前主证明见 [QROM 条件归约与形式化验证](qrom.md)。** 本文第 1 至 4 节保留游戏、基础分布和正确性背景。第 6 至 10 节为旧路线的历史记录，旧查询预算遗漏了相干反计算，不能用作现行 QROM 上界。本文未提供固定 SHA3/SHAKE 的安全证明或具体安全位数。

v0.4 采用 \(G(a\|m)\to coins\) 和 \(H(m,c)\to K\)。有效路径对应 Jiang KEM-I，拒绝路径使用独立 \(J(z,c)\)。v0.2 的共享密钥和 KAT 与当前版本不兼容。

## 1. 对象、记号和游戏

令 \(k=4\)、\(\ell=84\)、\(R_q=\mathbb Z_q[X]/(X^{256}+1)\)、\(q=3329\)。消息空间为
\[
\mathcal M=\{0,1\}^{256},\qquad |\mathcal M|=2^{256}.
\]
BCH 校验位不增加消息熵。密文空间 \(\mathcal C\) 是全部 1576 字节串；共享密钥空间是 \(\mathcal K=\{0,1\}^{256}\)。IND 优势采用
\[
\varepsilon=|\Pr[\text{游戏输出 }1]-1/2|,
\]
故超过 \(1/2\) 的上界是空泛界。

### 1.1 底层 PKE 的 IND-CPA 游戏

1. 挑战者生成 \((pk,sk)\leftarrow\mathsf{PKE.Gen}()\)，将 \(pk\) 给 \(\mathcal A_1\)。
2. \(\mathcal A_1\) 输出 \(m_0,m_1\in\mathcal M\) 和状态 \(st\)。
3. 挑战者选择 \(b\leftarrow\{0,1\}\)，独立生成均匀 256 位加密种子 \(R\)，计算 \(c^*=\mathsf{PKE.Enc}(pk,m_b;R)\)。
4. \(\mathcal A_2(pk,c^*,st)\) 输出 \(b'\)；若 \(b'=b\)，游戏输出 1。

没有解密预言机。公开加密能力不另计为接口。优势记为 \(\varepsilon_{CPA}\)。

### 1.2 KEM 的 IND-CCA 游戏

1. 挑战者生成 \((ek,dk)\)，选择 \(b\leftarrow\{0,1\}\)。
2. 计算 \((c^*,K_0^*)\leftarrow\mathsf{KEM.Encaps}(ek)\)，独立均匀选择 \(K_1^*\leftarrow\mathcal K\)。
3. 对手得到 \((ek,c^*,K_b^*)\) 后可经典查询至多 \(q_D\) 次 \(\mathsf{KEM.Decaps}(dk,c)\)，不得查询 \(c=c^*\)。没有挑战前的预言机访问。 [第 6.1 节](qrom.md#61-挑战前经典解封装)另给出允许挑战前查询的扩展。
4. 对手输出 \(b'\)，若 \(b'=b\) 则游戏输出 1。优势记为 \(\varepsilon_{CCA}\)。

长度错误的密文和无效 `dk` 是公开输入验证接口，不在这个游戏内。有效密钥和每个等长密文都走隐式拒绝，不返回可区分的异常。QROM 中随机预言机可以量子访问，解封装查询按所引定理仍为经典查询。

## 2. 实际构造和模型边界

实现位于 `src/vcb_kem/kem.py:32-68` 和 `src/vcb_kem/pke.py:85-174`。令 \(a=H_{ek}(ek)\)，则
\[
R=G(a\|m),\qquad c=\mathsf{PKE.Enc}(ek,m;R),
\]
\[
K=H(m,c),\qquad K_{reject}=J(z,c).
\]
这里 \(G\) 输出 256 位 coins，\(H(m,c)\) 输出 256 位有效共享密钥，\(J\) 是独立拒绝预言机。解封装先得到 \(m'\)，完整重加密并逐字节比较原始线格式；相等才返回 \(H(m',c)\)，否则返回 \(J(z,c)\)。两个 BCH 码块都完成解码，底层失败映射到全零消息，外层仍通过重加密决定接受或拒绝。

最终加密是刚性的：若接受 \(m\)，必有 \(c=Enc(ek,m;G(a\|m))\)。底层压缩函数不必可逆，最终比较也不是只比较解码消息或哈希。

第 3 节先使用直接给出均匀矩阵 \(A\) 和理想 CBD 随机带的模型。第 9 节再从实际 \(d,\rho,\sigma,R\) 和 XOF 线格式归约到该模型。矩阵采样预言机在公开 \(\rho\) 处可编程；不假定均匀 MLWE 挑战矩阵存在可找到的种子原像。域分隔的 SHA3/SHAKE 只按各自独立随机预言机处理，不构成标准模型结论。

## 3. IND-CPA：84 次公钥混合和一次联合密文混合

### 3.1 假设和优势口径

本节对 MLWE 使用**分布区分优势**
\[
\alpha_D=\left|\Pr[D(\mathrm{MLWE})=1]-\Pr[D(\mathrm{uniform})=1]\right|,
\]
而第 1 节对猜比特游戏使用 \(|\Pr[b'=b]-1/2|\)。若 MLWE 改用半中心猜比特口径，则分布输出概率差是该值的两倍。

令 \(\alpha_4\) 为下列单列判定 MLWE 的分布区分优势上界：
\[
(A,As+e)\quad\text{与}\quad(A,u),\qquad A\leftarrow R_q^{4\times4},\quad s,e\leftarrow CBD(1)^4.
\]
令 \(\alpha_{88}\) 为下述 **88 个环样本共享一个临时秘密** 的联合判定 MLWE 分布区分优势上界：
\[
(\widetilde A,\widetilde Ar+\widetilde e)\quad\text{与}\quad(\widetilde A,\widetilde u),
\]
其中
\[
\widetilde A=\begin{pmatrix}A^T\\T^T\end{pmatrix}\in R_q^{88\times4},
\]
\(A,T\) 均匀且独立，\(r\) 为 4 个 CBD(1) 环元素，\(\widetilde e\) 为 88 个独立 CBD(1) 环元素。两类问题不能无说明地合并成普通同秘密、更多样本的 LWE。

### 3.2 公钥混合 \(I_0,\ldots,I_{84}\)

实际公钥中 \(t_i=As_i+e_i\)，各层秘密独立。对 \(j=0,\ldots,84\)，定义 \(I_j\)：前 \(j\) 列独立均匀，后 \(84-j\) 列仍按 \(As_i+e_i\) 生成。\(I_0\) 是真实公钥。

对每一个 \(j\)，归约把单列 MLWE 挑战嵌入第 \(j+1\) 列，自己生成其余列、公开矩阵和后续加密。于是
\[
|\Pr[I_j]-\Pr[I_{j+1}]|\le\alpha_4.
\]
不需要一个 1024 维、84 倍样本量的普通 LWE 实例，也不免费获得多秘密矩阵 MLWE 的紧致性。

### 3.3 联合密文混合 \(I_{85}\)

在 \(I_{84}\) 中，所有 \(t_i\) 已独立均匀。令
\[
u=A^Tr+e^{(1)},\qquad b_i=t_i^Tr+e_i^{(2)}.
\]
则
\[
\begin{pmatrix}u\\b_0\\\vdots\\b_{83}\end{pmatrix}
=\widetilde A r+\widetilde e.
\]
必须使用这一**联合分布**，不能只证明每个 \(b_i\) 的边缘均匀。再作一次 \(\alpha_{88}\) 替换后，整个未压缩向量为均匀。对每个固定消息，加消息电平、压缩、只保留坐标 0 和 1、BCH/Gray 映射及打包都是公开确定性后处理。两个消息挑战在最后混合中具有相同分布，不需要另造“截断 MLWE”假设。

因此
\[
\boxed{\varepsilon^{ideal}_{CPA}\le84\alpha_4+\alpha_{88}.}
\]
若 MLWE 改用半中心猜比特优势 \(\varepsilon_4,\varepsilon_{88}\)，则写为
\[
\varepsilon^{ideal}_{CPA}\le2(84\varepsilon_4+\varepsilon_{88}).
\]
85 是混合次数，不是额外的 FO 因子。联合未压缩中间向量有 \(88\times256=22528\) 个系数；实际只传 1024 个 `u` 坐标和 168 个 `v` 坐标，共 1192 个。84 个公钥秘密列的多目标攻击面、共享 \(r\) 的密文样本和归约损失是三个不同概念，不能重复扣减或相乘。

### 3.4 精确 top-G 下界不能提供混合所需的上界

[docs/mlwe-advantage.md](mlwe-advantage.md) 与 `analysis/mlwe_advantage.py` 对 CBD(1) 秘密按精确概率分层枚举，构造了同时适用于 \(\alpha_4\) 和共享 \(r\) 的 \(\alpha_{88}\) 的 top-\(G\) 区分器。令 \(p_G\) 为真实秘密进入列表的精确概率，\(\phi=(3/3329)^{256}\)，则
\[
\alpha_m(D_G)\ge L_G:=p_G-\min(1,G\phi),\qquad m\in\{4,88\}.
\]
这里已计入 real 接受率下界、uniform 误报上界和至多 \(4G\) 次环乘法的成本；重复实验的误报与成本也有相应记账，但环乘法之外的实现成本未完整覆盖。

第 3.3 节的混合需要 \(\alpha_4,\alpha_{88}\) 的困难性**上界**，而 \(L_G\) 只是特定攻击的优势**下界**。因此不能把 \(L_4,L_{88}\) 代入 \(84\alpha_4+\alpha_{88}\) 并声称 CPA 安全上界，也不能反向推出 \(\varepsilon_{CPA}\ge84L_4+L_{88}\)。这些精确结果仍未提供可用于安全归约的非平凡 MLWE 优势上界数值。

### 3.5 资源参数化的正向条件定理

固定经典/量子门集，并以资源向量 \(\mathcal R\) 同时记录本地计算、经典/量子内存、允许的建议长度及相关预言机查询。令 \(\mathcal D_m(\mathcal R)\) 为资源不超过 \(\mathcal R\) 的全部允许区分器，并定义
\[
\alpha_m^*(\mathcal R):=\sup_{D\in\mathcal D_m(\mathcal R)}\alpha_m(D),
\qquad m\in\{4,88\}.
\]
第 3.2、3.3 和第 9.4 节的构造给出以下全称—存在量词结论：对每个 wire-model CPA 对手 \(A\)，存在 84 个单列区分器 \(B_0,\ldots,B_{83}\) 和一个联合样本区分器 \(B_{88}\)，使得
\[
\varepsilon_{CPA}^{wire}(A)
\le\sum_{j=0}^{83}\alpha_4(B_j)+\alpha_{88}(B_{88})+\Delta_{seed}.
\]
每个区分器只运行一次 \(A\)，84 出现在优势相加中，不表示归约必须连续运行 85 次对手。令 \(\mathcal R_4^+(A)\) 和 \(\mathcal R_{88}^+(A)\) 分别覆盖原对手、其余公钥列和挑战密文生成、编码压缩打包以及辅助预言机模拟的资源，则
\[
\boxed{
\varepsilon_{CPA}^{wire}(A)
\le84\alpha_4^*(\mathcal R_4^+(A))
+\alpha_{88}^*(\mathcal R_{88}^+(A))
+\Delta_{seed}.
}
\]
若已对**相应归约资源点**证明 \(\alpha_m^*(\mathcal R_m^+(A))\le U_m(\mathcal R_m^+(A))\)，才可代入得到
\[
\varepsilon_{CPA}^{wire}(A)
\le84U_4(\mathcal R_4^+(A))
+U_{88}(\mathcal R_{88}^+(A))+\Delta_{seed}.
\]
右端小于 \(1/2\) 才是非平凡的半中心优势结论。只限制原对手资源点、只考察已知攻击或只限制哈希查询而不限制本地计算，都不足以调用此定理。当前没有这样的非平凡数值 \(U_4,U_{88}\)，所以本节的正向结果是构造性条件归约，不是无条件安全位数。

### 3.6 保留行归约提供的恢复困难性

[docs/mlwe-hardness.md](mlwe-hardness.md) 新增了判定 MLWE 到少一行列表恢复困难性的资源显式归约。对任意至多输出 \(G\) 个候选的恢复器 \(L\)，保留一行验证给出
\[
\delta_{m-1,G,j}(L)
\le\alpha_m^*(\mathcal R^+_{m,G}(L))+\min(1,G\phi),
\qquad m\in\{4,88\},\quad \phi=(3/3329)^{256}.
\]
恢复器分别只见 3 或 87 个带响应的环样本；归约只调用它一次，并用至多 \(4G\) 次环乘法验证列表。该结果可把所有符合资源模型的自适应恢复器纳入困难性结论，而不只是固定 top-\(G\) 枚举。它仍需要相应资源点的判定优势上界才能产生数值恢复上界，因而不改变本节的安全上界缺口，也不减少上述 84+1 混合损失。

## 4. FO correctness：消息无关包络和任意 selector

### 4.1 所需量词

对密钥 \(K=(pk,sk)\)，定义
\[
p_{K,m}=\Pr_R[Dec(sk,Enc(pk,m;R))\ne m].
\]
Jiang 定理使用的 \(\delta\)-correctness 是
\[
\boxed{\delta_*:=\mathbb E_K[\max_{m\in\mathcal M}p_{K,m}].}
\]
旧的固定消息、密钥生成平均界不直接满足这个量词。本节证明一个逐点包含，使消息在条件化和取最大值之前就被消去。

### 4.2 不含消息和 \(\Delta_v\) 的噪声

固定码块 \(b\)、层 \(i\) 和发送符号 \(a\)。由 `src/vcb_kem/pke.py:126-139,151-169`，接收值为
\[
y_{b,i}=E(a)+N^0_{b,i}-\Delta_{v,b,i}\pmod q,
\]
其中
\[
N^0_{b,i}=\left[e_i^Tr+e_{2,i}-s_i^T(e^{(1)}-\Delta_u)\right]_b.
\]
\(N^0\) 不依赖消息，也不包含 \(\Delta_v\)。\(\Delta_v\) 可以与消息、密钥和噪声任意相关；证明只使用 \(|\Delta_v|\le7\)。

对 \(x\in\mathbb Z_q\)，记中心绝对值
\[
|x|_q:=\min(x\bmod q,\,-x\bmod q).
\]
`analysis/correlation.py:27-47` 将每个解调区域向两侧扩张 7 个整数位置，并输出距离 \(d(a,a')\)。若实际解调结果为 \(a'\)，则
\[
\boxed{\operatorname{Demod}(y_{b,i})=a'\Longrightarrow |N^0_{b,i}|_q\ge d(a,a').}
\]
不需要量化误差独立。`tests/test_correlation.py` 对全部 \(8\cdot3329\cdot15\) 个发送电平、模 \(q\) 噪声和整数 \(\Delta_v\in[-7,7]\) 组合验证了这个包含。

### 4.3 消息无关 Hamming 包络

令
\[
h(a,a')=wt(Gray(a)\oplus Gray(a')),\qquad
\tau_w=\min_{h(a,a')\ge w}d(a,a'),\quad w\in\{1,2,3\}.
\]
精确整数计算给出
\[
\boxed{(\tau_1,\tau_2,\tau_3)=(201,617,1033)},\qquad \tau_1\le\tau_2\le\tau_3.
\]
定义
\[
\bar W_{b,i}=\max\{w\in\{1,2,3\}:|N^0_{b,i}|_q\ge\tau_w\},
\]
空集时取 0。若实际 Hamming 错误为 \(W_{b,i}=w\ge1\)，则
\[
|N^0_{b,i}|_q\ge d(a,a')\ge\tau_w,
\]
所以
\[
\boxed{W_{b,i}\le\bar W_{b,i}.}
\]
该支配对完整密钥、消息和加密随机带的每一个取值逐点成立。阈值单调性还给出
\[
\bar W_{b,i}\ge w\iff |N^0_{b,i}|_q\ge\tau_w.
\]

令 \(F_{K,m,R}\) 为解密未恢复 \(m\)，并定义消息无关事件
\[
\widetilde F_{K,R}=\bigcup_{b=0}^{1}\left\{\sum_{i=0}^{83}\bar W_{b,i}\ge17\right\}.
\]
两个缩短 BCH 码块各自纠正至多 16 位；解码失败和误纠正均被实际 Hamming 错误至少 17 位覆盖。因此
\[
\boxed{F_{K,m,R}\subseteq\widetilde F_{K,R}\qquad\text{对所有 }K,m,R.}
\]
于是，对每个固定密钥和消息，
\[
p_{K,m}\le\Pr_R[\widetilde F_{K,R}]=:\widetilde p_K,
\]
右侧与 \(m\) 无关，故可直接取最大值：
\[
\boxed{\delta_*\le\Pr_{K,R}[\widetilde F_{K,R}].}
\]
对任意可依赖完整公钥和秘密钥的 selector \(\mathsf m(K)\)，同样有
\[
\Pr_{K,R}[F_{K,\mathsf m(K),R}]\le\Pr_{K,R}[\widetilde F_{K,R}].
\]
证明不需要在固定 selector 后重新声称层秘密仍是 CBD；selector 已在取条件期望之前从支配事件中消失。

### 4.4 共享量、层独立性和尾界

令
\[
Z=(A,r,e^{(1)},\Delta_u),\qquad w=e^{(1)}-\Delta_u.
\]
固定 \(Z=z\) 后，对固定码块 \(b\)，不同层使用相互独立的 \((s_i,e_i,e_{2,i}[b])\)，所以各层的 \(N^0_{b,i}\) 条件独立。两个码块之间不作独立假设，最后只取 union bound。

为处理模 \(q\) 环绕，令 \(L_{b,i}\) 为同一噪声在整数 negacyclic 卷积中的线性形式。其中心剩余即为 \(N^0_{b,i}\)，且 \(|N^0_{b,i}|_q\le|L_{b,i}|\)。固定 \(Z=z\) 后，\(L_{b,i}\) 是 2049 个独立 CBD(1) 变量的加权和，权重平方和为
\[
V_z=\|r\|^2+\|w\|^2+1.
\]
令
\[
U=\|r\|^2+2\|e^{(1)}\|^2+2048.
\]
在 \(U\le4148\) 上，由 \(|\Delta_u|\le1\) 及
\[
\|e^{(1)}-\Delta_u\|^2\le2\|e^{(1)}\|^2+2\|\Delta_u\|^2
\]
得到 \(V_z\le U+1\le4149\)。

对 \(d>0\)，定义现有 `weighted_cbd_tail` 所计算的上界
\[
\pi(d)=\min\left\{1,2\exp\inf_{\lambda\ge0}\left[-\lambda d+2049\log\frac{1+\cosh(\lambda\sqrt{4149/2049})}{2}\right]\right\}.
\]
CBD 矩母函数关于权重平方的凹性、Jensen 不等式和正负两侧 Markov 界给出
\[
\Pr(|L_{b,i}|\ge d\mid Z=z)\le\pi(d)
\]
对所有满足 \(U\le4148\) 的 \(z\) 一致成立。令 \(\pi_w=\pi(\tau_w)\)。高精度复算给出
\[
\log_2\pi_1=-13.0594303004287,\quad
\log_2\pi_2=-132.3796991790048,\quad
\log_2\pi_3=-378.2299898566742.
\]

固定 \(\theta\ge0\)。因为 \(\bar W_{b,i}\in\{0,1,2,3\}\)，有精确恒等式
\[
e^{\theta\bar W}=1+\sum_{w=1}^{3}(e^{\theta w}-e^{\theta(w-1)})\mathbf1_{\{\bar W\ge w\}}.
\]
定义
\[
M(\theta)=1+\sum_{w=1}^{3}(e^{\theta w}-e^{\theta(w-1)})\pi_w.
\]
所有系数非负，故
\[
\mathbb E[e^{\theta\bar W_{b,i}}\mid Z=z]\le M(\theta).
\]
利用 84 层的条件独立性，得到单码块界
\[
B_{env}=\inf_{\theta\ge0}e^{-17\theta}M(\theta)^{84}.
\]

### 4.5 历史范数上界

令
\[
M_{sq}(t)=\mathbb E_{X\leftarrow CBD(1)}[e^{tX^2}]=\frac{1+e^t}{2}.
\]
范数项沿用 `analysis/deterministic_correlation.py:22-45`：
\[
\varepsilon_U=\inf_{t\ge0}\exp\left[-2100t+1024\log M_{sq}(t)+1024\log M_{sq}(2t)\right].
\]
两个码块只取 union bound：
\[
\boxed{\delta_*\le D_{env}:=\varepsilon_U+2B_{env}.}
\]
在 \(\theta\approx7.6805108663\) 处，
\[
\log_2B_{env}\approx-160.9818195169,
\qquad \log_2\varepsilon_U\approx-184.5183656527,
\]
合并得到
\[
\boxed{D_{env}\approx2^{-159.981819457622}\approx6.92904819945\times10^{-49}.}
\]
复现文件为 `analysis/deterministic_correlation.py`、`analysis/results/deterministic-correlation.json` 和相关测试。数值使用高精度独立复算及项目双精度实现交叉检查，但不称为带 directed rounding 的形式区间算术证书。

旧的固定消息参考值约为 \(2^{-142.993144704755}\)，保留作历史对照，不再是 FO 输入。新界使用不同的消息无关包络 MGF，并避免对各个接收符号另行取并集。

### 4.6 保留共享量的有理数上界

在第 4.1 至 4.3 节的同一量词与模型下，[联合矩与整数单点概率证明](correctness.md)从 6 至 17 层的必要事件出发，条件于共享量后再对实际量化映射求平均。取两码块并集得到
\[
\delta_*\le 14354996873342744723274/2^{416}<D,\qquad D=2^{-342}.
\]
从这里开始采用较保守的二进制上界 \(D\)。第 4.5 节的 \(D_{env}\) 仅供历史对照。[证书](../analysis/results/correctness-v04.json)核验数值步骤，数学论证尚待独立复核。

## 5. ciphertext-spread 和所选 FO 路线

对概率加密的底层 PKE，定义
\[
\gamma(pk,m)=-\log_2\max_c\Pr_R[Enc(pk,m;R)=c].
\]
压缩和删除坐标可能增加碰撞概率，不能从 32 字节 coins 或 1576 字节密文推出有效最小熵下界。

本文选用隐式拒绝的 HHK \(U^{\not\perp}\) ROM 路线和 Jiang 等的无额外确认哈希 QROM 路线；这两条路线**不要求 \(\gamma\)-spread**。不能把其他显式拒绝/OW-PCVA 定理的 \(q_D2^{-\gamma}\) 或 \(q_D2^{-\gamma/2}\) 项机械添加到这里。HHK 的带额外 \(d=H'(m)\) 的 QROM 结构也不是当前线格式。

## 6. 历史路线的接口和查询记账

> 第 6 至 10 节的公式仅用于复现原计算。下面的 \(Q_G,Q_X\) 计入了正向求值。要实现工作寄存器清零的相干查询，还需支付反计算成本。现行证明在不同过渡分别使用 \(A,B,T,L\)，见[主界](qrom.md#1-游戏和主界)。

对手可分别量子访问 \(G,H,J\) 及辅助公开预言机 \(\Omega\)，但接口没有分裂 \(G_1\)、独立的 \(H_c\) 或组合 KDF：
\[
G:(a,m)\mapsto coins,\qquad H:(m,c)\mapsto K,\qquad J:(z,c)\mapsto K_{reject}.
\]
这里 \(a=H_{ek}(ek)\) 是固定公开前缀。实际 \(H\) 就是 `derive_key(message,ciphertext)`，与 Jiang 的 \(H(m,c)\) 字面一致。

令显式查询数为 \(q_G,q_H,q_J\)，解封装数为 \(q_D\)。真实执行基线为
\[
Q_G^0=q_G+q_D+1,\qquad Q_H=q_H+q_D+1,\qquad Q_J=q_J+q_D.
\]
旧计算把每次 matched 测试按一次正向 \(G\) 求值计入，得到
\[
\boxed{Q_G=Q_G^0+Q_H.}
\]
\(Q_H\) 覆盖原始 \(H\) 调用和有效哈希求值，\(Q_J\) 只覆盖独立拒绝预言机。\(H_{ek}\) 在单用户游戏中是公开值；多用户或跨公钥声明需要另行归约。

## 7. OW/IND 换算和 ROM 特化

必须区分两种 OW 获胜条件。HHK 使用 \(Pco(m',c^*)=1\iff Dec(sk,c^*)=m'\)；[Glabush–Hövelmanns–Stebila, Appendix E](https://cic.iacr.org/p/3/1/20/pdf) 给出
\[
\varepsilon^{Pco}_{OW-CPA}\le2\varepsilon_{CPA}+2^{-256}+\delta_*.
\]
本文第 8 节采用 Jiang 的 direct-message OW：挑战者直接检查提取消息是否等于 \(m^*\)。两消息 IND-CPA 归约在本文半中心优势口径下给出
\[
\boxed{\varepsilon^{eq}_{OW-CPA}\le2\varepsilon_{CPA}+2^{-256}.}
\]
错误候选消息相对挑战密文和 OW 输出独立均匀，贡献 \(2^{-256}\)；这里没有 HHK 的 PCO 事件，因此不强制添加 correctness 项。两个定义不能混写。

下节 QROM 定理把经典对手作为特例，所以也给出有效但较保守的 ROM 上界。不另行声称最优 ROM 常数，也不要求额外的 \(\gamma\)-spread 条件。

## 8. 历史 Jiang KEM-I 路线

### 8.1 原论文和接口差异

基础结果是 [Jiang–Zhang–Chen–Wang–Ma, ePrint 2017/1096](https://eprint.iacr.org/2017/1096) 及[公开会议版](https://link.springer.com/chapter/10.1007/978-3-319-96878-0_4)的 Definition 2、Lemmas 2–4、Figure 3、Theorem 1。其 KEM-I 正是
\[
c=Enc(pk,m;G(m)),\qquad K=H(m,c),
\]
并带隐式拒绝。其 correctness 量词是第 4.1 节的 \(\delta_*\)，IND-CCA 使用半中心优势，OW-CPA 使用 direct-message 成功概率，解封装为经典查询。本文以固定公开前缀 \(a\) 实例化 \(G(a\|m)\)，不改变定理形式。

[原论文图 3](https://opencryptology.org/2017/1096/versions/20190709T194917Z.pdf#page=17)在拒绝分支使用 \(H(s,c)\)。VCB 采用独立 \(J(z,c)\)，需要显式证明分离拒绝后的模拟。新证明的表置换和挑战列约定见[第 4 节](qrom.md#4-不持有私钥的模拟和挑战提取)。

### 8.2 独立拒绝种子和最终形式

先作唯一一个额外混合 \(Q_0\to Q_1\)：对无效密文，将实际 \(J(z,c)\) 改为独立内部随机函数 \(H_2(c)\)，对手仍保留量子 \(J\)。由 Jiang Lemma 4 的秘密前缀论证，
\[
|\Pr[Q_0]-\Pr[Q_1]|\le2Q_J2^{-128}.
\]
此 \(Q_1\) 已对应 Jiang 的 Game G1：有效路径为独立 \(H(m,c)\)，无效路径为独立 \(H_2(c)\)。因此从 Jiang Game G1 起继续其 good-\(G\)、matched \(H\)、无 \(sk\) 解封装和 direct-message OW 的剩余证明。由于独立拒绝种子已经处理，**不再添加** Jiang 的 \(2Q_H/\sqrt{|\mathcal M|}\) 项；\(Q_J\) 与 \(Q_H\) 是不同接口的预算。

对固定辅助预言机 \(\Omega\)，令 \(\delta_\Omega\) 为相应的逐密钥最坏消息 correctness，\(\varepsilon^{eq}_{OW}(\Omega)\) 为所构造 direct-message OW 对手的成功概率。则
\[
\boxed{
\varepsilon_{CCA}(\Omega)\le
2Q_J2^{-128}+4Q_G\sqrt{\delta_\Omega}
+2(Q_G+Q_H)\sqrt{\varepsilon^{eq}_{OW}(\Omega)}.}
\]
该式包含 \(G,H\) 的联合预言机查询和全部隐式调用，没有未定义的 \(\Delta_Q\)，也没有 \(G_1/H_c\) 碰撞项或压缩数据库测量误差。v0.4 不再需要这些附加分析。

### 8.3 对辅助预言机取平均

对固定原始对手，归约逐 \(\Omega\) 构造同一形式的 OW 对手。令 \(\varepsilon^{eq,wire}_{OW}\) 为该对手在实际种子模型中的平均成功概率。由绝对值三角不等式和 Jensen 不等式，
\[
\varepsilon_{CCA}\le\mathbb E_\Omega[\varepsilon_{CCA}(\Omega)],
\]
\[
\mathbb E_\Omega\sqrt{\delta_\Omega}\le\sqrt{\mathbb E_\Omega\delta_\Omega},
\qquad
\mathbb E_\Omega\sqrt{\varepsilon^{eq}_{OW}(\Omega)}
\le\sqrt{\varepsilon^{eq,wire}_{OW}}.
\]
第 9.5 节证明 \(\mathbb E_\Omega\delta_\Omega\le D\)。辅助预言机必须完整固定，且在各 FO 游戏中不被重编程；其查询进入模拟成本。第 9 节的种子重编程只出现在单独的 CPA 过渡中，不混入这里的条件化。

## 9. 实际种子和前缀一致理想 XOF

### 9.1 精确采样分布和模型边界

实现的所有采样流由
\[
X(L,seed,indices)=SHAKE256(D\|{\tt "/X"}\|len(L)\|L\|seed\|indices)
\]
生成，见 `src/vcb_kem/randomness.py:24-31`。理想 XOF 模型定义为：每个完整输入对应独立均匀无限比特流；同一输入重复求值得到同一流；任意输出长度请求返回该流前缀。不能把每次 `digest(n)` 当作独立随机值。

矩阵代码每三字节生成两个独立 12 位候选，仅保留小于 \(q=3329\) 的值。令接受率 \(p=q/4096\)。在无限均匀流上，接受与否和接受后的值相互独立，接受值条件均匀于 \(\{0,\ldots,q-1\}\)；停止规则不改变 accepted subsequence 的均匀性。因此每个矩阵多项式精确均匀于 \(R_q\)，16 个域给出精确均匀的 \(A\)。填满 256 个系数后忽略同组另一候选不影响该结论。

CBD(1) 每系数读取两个独立比特并输出比特差，故精确满足
\[
\Pr[-1]=1/4,\qquad\Pr[0]=1/2,\qquad\Pr[1]=1/4.
\]
不同 `(seed,label,layer,index)` 流独立，同一域重复使用返回同一多项式。

\(Q_{rs}\) 表示派生 CPA 实验中 \(H_\rho/H_\sigma\) 的总查询数；\(Q_X\) 表示该实验中 XOF **逻辑流请求**的总数，均包括挑战者和模拟器隐式调用。较大的总预算是外部对手接口查询数的安全上界，但 O2H 提取器只在外部接口上随机选择查询；KeyGen 对原 \(H_{rs}(d)\) 的求值和挑战对原 \(X(R,\cdot)\) 的求值不进入提取候选。

实际对手仍分别查询 \(H_\rho\) 和 \(H_\sigma\)。为使用联合 \(H_{rs}(d)\)，每个半部查询通过一次联合查询并作相干投影，只保留所需半部；因此 \(Q_{rs}\) 是两种实际调用的总数，并未暗中改成完整 512 位输出的新接口。重复前缀、重叠长度及后缀相关性都作为同一联合预言机处理。

模拟时间与实际返回的总块数 \(B_X\) 还需有界并计入归约成本；统计项使用上述逻辑查询预算。若改用每 32 字节块一次查询的模型，可保守地把下式中的 \(Q_X\) 换成总块查询数。结论限于单密钥、无预查询、有界执行的模型。

### 9.2 使用的切片 O2H 引理

使用允许联合输入分布和秘密前缀重编程的 OW2H/AHU 形式，参见 [AHU, ePrint 2018/904, Theorem 3](https://eprint.iacr.org/2018/904.pdf) 及 Jiang Lemma 4。令 \(O:\mathcal S\times\mathcal T\to\mathcal Y\) 为随机函数，\(x\leftarrow\mathcal S\)，\(|\mathcal S|=2^n\)。实验输入可以依赖原切片 \(O(x,\cdot)\)，但其边缘分布与 \(x\) 独立。将对手接口中的整条切片 \(O(x,\cdot)\) 换成独立随机函数，其他输入不变；实验设置仍可使用原切片。

证明时将单点 OW2H 中对完整查询输入的投影改为只对 seed 寄存器的投影
\[
\Pi_x=|x\rangle\langle x|\otimes I_{\mathcal T}.
\]
提取器在重编程后的外部接口上均匀选择一次查询并测量 seed，原切片的内部挑战者求值不作为候选。令 \(p_{guess}\) 为该测量命中 \(x\) 的概率，则输出概率差满足
\[
\boxed{|\Pr[E_0]-\Pr[E_1]|\le2Q\sqrt{p_{guess}}.}
\]
若重编程游戏中的视图与均匀 \(x\) 独立，则 \(p_{guess}=2^{-n}\)。后文排除四个种子的相等事件后，每个秘密至多排除三个候选值，使用 \(p_{guess}\le1/(2^{256}-3)\)。该投影直接作用于逐点/逐前缀查询，不需要物化无限函数，也不引入后缀长度因子。

其他未重编程预言机若保留可用于验证 \(x\) 的原切片，或公开值可能等于 \(x\)，就不能声称独立视图条件。下面先排除种子碰撞，再联合处理 \(H_\rho,H_\sigma\)，以消除公开 \(\rho\) 留下的验证路径。

### 9.3 从 wire game 到直接矩阵/理想 CBD

定义 \(H_{rs}(d)=(H_\rho(d),H_\sigma(d))\)，把两个半部的查询合并计入 \(Q_{rs}\)，并令 \(N=2^{256}\)。考虑以下混合。

**\(W_{-1}\)：种子碰撞中止。** 在游戏开始时预采样 \(d,R\)，但不公开 \(R\)，并计算 \(\rho,\sigma\)。若 \(\{d,\rho,\sigma,R\}\) 中任意两个值相等，则以公平随机猜测结束游戏；否则按原游戏继续。预采样不改变第 1 节第二阶段才使用 \(R\) 的分布，并满足非自适应重编程的设置。四个值独立均匀，六个两两相等事件的总概率至多 \(6/N\)，故
\[
|\Pr[W_{-1}]-\Pr[W_0]|\le6N^{-1}.
\]
后续所有游戏保留同一中止规则，因此末端不需要重复支付该项。

**\(W_0\)：实际线格式游戏。** \(d\) 均匀，\(\rho=H_\rho(d)\)、\(\sigma=H_\sigma(d)\)，矩阵和全部 KeyGen CBD 由 \(X\) 生成；挑战 PKE 加密使用预采样的均匀 \(R\) 及 \(X(R,\cdot)\)。

**\(W_1\)：联合隐藏 \(d\)。** KeyGen 仍使用原 \(H_{rs}(d)\)，但对对手的联合 \(H_{rs}\) 接口，在 \(d\) 处改用独立均匀输出。两项输出一起替换，不能只替换 \(H_\sigma\) 而留下 \(H_\rho(d)=\rho\) 作为验证器。碰撞规则排除了 \(d=\rho,d=\sigma,d=R\)，故提取视图只额外排除至多三个候选值。由单点 O2H，
\[
|\Pr[W_0]-\Pr[W_1]|\le\frac{2Q_{rs}}{\sqrt{N-3}}.
\]

**\(W_2\)：解耦 KeyGen 私有流。** KeyGen 仍使用原 \(X(\sigma,\cdot)\)，对对手的 \(X\) 接口则将整条 \(X(\sigma,\cdot)\) 换成独立函数。经过 \(W_1\)，对手没有原 \(H_\sigma(d)\) 或 \(H_\rho(d)\) 留下的种子验证路径；碰撞规则还排除 \(\sigma=\rho,\sigma=R,\sigma=d\)。切片 O2H 给出
\[
|\Pr[W_1]-\Pr[W_2]|\le\frac{2Q_X}{\sqrt{N-3}}.
\]

**\(W_3\)：解耦挑战加密私有流。** 挑战密文仍使用原 \(X(R,\cdot)\)，对对手接口将整条 \(X(R,\cdot)\) 换成独立函数。碰撞规则排除 \(R=\rho,R=d,R=\sigma\)，同理
\[
|\Pr[W_2]-\Pr[W_3]|\le\frac{2Q_X}{\sqrt{N-3}}.
\]
两次均使用同一保守总预算 \(Q_X\)，不将损失乘以 85。

**\(W_4\)：直接随机带和公开矩阵编程。** 原私有切片已不再向对手暴露，故可用其精确边缘分布直接采样 KeyGen 和挑战的 CBD 随机带，视图完全相同。公开 \(\rho\) 保持均匀，矩阵可直接取均匀 \(A\)，再把 \(\rho\) 的 16 条矩阵流编程为拒绝采样结果恰为 \(A\) 的条件原始流。由于排除了 \(\rho=\sigma\) 和 \(\rho=R\)，公开矩阵后缀不会与此前替换的私有切片重叠。

条件原始流可执行生成：对每个目标系数 \(a_t\)，采样 \(K\ge0\)，其中 \(\Pr[K=k]=(1-p)^kp\)；生成 \(K\) 个独立均匀拒绝值（取值于 \(\{q,\ldots,4095\}\)），下一个接受值设为 \(a_t\)；按两候选/三字节格式打包，填满 256 个接受值后尾流保持均匀。这就是均匀原始流条件于矩阵输出为 \(A\) 的分布。由于 \(A\) 本身均匀，编程前后整个预言机分布相同，统计损失为 0，不需要寻找挑战矩阵的种子原像。

编程在对手进入前完成，与第 1 节没有预查询阶段的游戏一致。若另加预查询阶段，必须另计新鲜度/编程冲突，不能直接沿用本段。

### 9.4 在辅助预言机下执行 84+1 混合

在 \(W_4\) 中，归约可以模拟全部辅助接口：公开 \(\rho\) 使用上述条件流；外部私有切片使用独立流；实际密钥和挑战随机带则直接按理想分布生成。于是第 3 节的 \(I_0,\ldots,I_{85}\) 可以逐个在相同辅助接口下执行。

每个单列 MLWE 挑战 \((A^*,t^*)\) 都通过公开 \(\rho\) 嵌入 \(A^*\)，其余列和挑战加密自行生成。联合密文挑战同样嵌入 \(A,T\) 和共享 \(r\) 的 88 环样本。real/uniform 两种情形分别精确对应相邻混合，最后仍是公开确定性后处理。外部私有切片与这些未知 MLWE 随机带无关，不会出现无法回答的采样查询。

因此
\[
\boxed{\varepsilon^{wire}_{CPA}\le84\alpha_4+\alpha_{88}+\Delta_{seed}},
\qquad
\boxed{\Delta_{seed}=\frac6N+\frac{2(Q_{rs}+2Q_X)}{\sqrt{N-3}},\qquad N=2^{256}.}
\]
为方便使用较松的常数，也可写成 \(\Delta_{seed}\le6\cdot2^{-256}+2\sqrt2\,(Q_{rs}+2Q_X)2^{-128}\)。第一项是碰撞中止损失，其余三项分别对应 \(d,\sigma,R\) 的 O2H 切片替换。这里的 \(\alpha\) 是普通均匀矩阵、理想 CBD 分布上的量子分布区分优势；辅助预言机由归约模拟，不增加 MLWE 样本数。

按 `randomness.py` 的逻辑流域数，KeyGen 使用 \(16+672=688\) 条，一次 Enc 使用 \(16+92=108\) 条，Dec 不使用 XOF。旧预算将每次量子匹配模拟当作一次正向 Enc
\[
\boxed{Q_{rs}=q_{rs}+2,\qquad Q_X=q_X+688+108(Q_H+1),}
\]
其中 \(q_{rs},q_X\) 是原始对手显式查询。实际相干模拟中，缓存公开矩阵后每次匹配需为私有流预留 \(2\times92=184\) 次调用。上述历史预算不足以论证量子模拟。

### 9.5 实际采样模型的 correctness 和最终组合

对固定辅助预言机 \(\Omega\)，第 4 节的逐点包含仍成立：
\[
F^\Omega_{K,m,R}\subseteq\widetilde F^\Omega_{K,R}.
\]
对 \(\Omega,d,R\) 同时取随机后，矩阵和 CBD 的联合分布与第 4 节完全相同，所以
\[
\boxed{\mathbb E_\Omega[\delta_\Omega]\le D.}
\]
这里不要求对每个固定 XOF 都有相同尾界；第 8.3 节是在各 \(\Omega\) 下完成 FO 游戏后才用 Jensen 取平均，量词没有交换错误。

再由第 7 节 direct-message OW/IND 换算，
\[
\varepsilon^{eq,wire}_{OW}
\le2\varepsilon_{CPA}^{wire}+2^{-256}.
\]
定义
\[
\bar\varepsilon^{eq}_{OW}=\min\left\{1,\;2(84\alpha_4+\alpha_{88}+\Delta_{seed})+2^{-256}\right\}.
\]
最终条件归约为
\[
\boxed{
\varepsilon^{wire,QROM}_{CCA}\le
2Q_J2^{-128}+4Q_G\sqrt{D}
+2(Q_G+Q_H)\sqrt{\bar\varepsilon^{eq}_{OW}}.}
\]
`analysis/ind_cca_bound.py` 仅保留旧公式复算。现行条件式计算使用 `analysis/qrom.py`。

### 9.6 显式 MLWE 假设下的正向 IND-CCA 推论

若采用显式 MLWE 优势上界作为额外假设，必须把它与本文已证明的归约分开：假设本身不是由 top-\(G\)、Core-SVP、correctness 或功能测试建立的事实。对原始 CCA 对手 \(A\)，令 \(\mathcal R_4^+(A)\) 和 \(\mathcal R_{88}^+(A)\) 覆盖完整 CCA→OW→CPA→MLWE 构造所派生区分器的资源，并假设在这些资源点上
\[
\alpha_4^*(\mathcal R_4^+(A))\le U_4(\mathcal R_4^+(A)),
\qquad
\alpha_{88}^*(\mathcal R_{88}^+(A))\le U_{88}(\mathcal R_{88}^+(A)).
\]
定义
\[
S_U(A)=84U_4(\mathcal R_4^+(A))+U_{88}(\mathcal R_{88}^+(A))+\Delta_{seed},
\]
\[
\bar p_U(A)=\min\left\{1,\;2S_U(A)+2^{-256}\right\}.
\]
旧路线在假定派生查询数均已覆盖时提出如下条件式
\[
\boxed{
\varepsilon_{CCA}^{wire,QROM}(A)
\le2Q_J2^{-128}+4Q_G\sqrt{D}
+2(Q_G+Q_H)\sqrt{\bar p_U(A)}.
}
\]
右端小于 \(1/2\) 时才是非平凡 IND-CCA 优势上界；达到或超过 \(1/2\) 时仍只有平凡结论。这里的 \(U_4,U_{88}\) 必须是覆盖所有相应资源受限区分器的显式函数，不能换成某个攻击的成功率、秘密恢复率或操作计数。没有给出并论证这些函数时，本推论证明的是假设到安全结论的蕴含关系，不断言假设已经成立。

## 10. 历史路线的边界和复现

原推导讨论了以下部分

- 逐密钥最坏消息及任意完整密钥 selector 的 FO correctness 输入；
- Jiang KEM-I 的有效路径及独立 \(J\) 的秘密前缀替换；
- 实际 \(d,\rho,\sigma,R\) 种子线格式到直接矩阵/理想 CBD 的 QROM 过渡及查询预算。

仍未由此得到的是：

- 固定 SHA3/SHAKE 的标准模型安全证明；
- 可用于安全归约的非平凡 \(\alpha_4,\alpha_{88}\) 优势上界数值、非空安全位数或 NIST 类别；
- 多用户/跨公钥、允许预查询的新模型结论；
- 完整恒定时间、完整内存安全、原生侧信道安全或生产可用性证据。

第 3.4 节的精确 top-G 下界是攻击结果，不填补上述安全上界缺口。攻击评估中的压缩噪声敏感性模型也不能填补这些缺口。对 CBD 与居中量化误差作单变量卷积，至多描述明确假设下的单变量支持集和矩；它不证明实际噪声与量化误差无条件独立，不给出联合环分布，更不构成 MLWE 判定优势。第 4 节的严格 correctness 路线刻意允许 \(\Delta_v\) 与消息、密钥和噪声相关，并使用消息无关包络，因此不能把独立压缩模型输出替换进上述归约。

当前
\[
\log_2\sqrt{D}=-171.
\]
不能把该值直接称为 QROM 安全位数：主项还乘以 \(4Q_G\)，根号内还包含 OW/CPA、种子和查询损失。没有可用于安全归约的非平凡 \(\alpha_4,\alpha_{88}\) 优势上界数值时，只能使用平凡的 \(\varepsilon_{CCA}\le1/2\) 作为数值结论；上述条件归约和 top-G 攻击下界都不等于非空安全估算。

启动器签名、原生加载竞争、小栈夹具、清理审计、Mach-O 检查和 CI 固定等工程事项不改变本节数学公式，也不提高 MLWE 或 QROM 安全强度。当前隔离完整签名发布 `.cache/release-orchestration-full-release-v1` 已记录 440 项测试 `OK (skipped=5)`、原生审计、真实核心周期、52/64 KiB 小栈及启动/运行 self-test 通过；这些结果只绑定其 source-snapshot、二进制、临时 RSA 身份和本地 Windows 目标，不构成非空安全估算、完整恒定时间、完整内存安全或真实外部验收。即使 manifest+pointer 精确字节签名、外部 trust anchor、每用户受保护快照和 `verified-per-user-copy` 均完成本地技术验收，也不等于生产供应链信任根已经生成、独立分发、保护和配置；后续默认发布必须重新回读验证，这些工程状态不能反向补写成 IND-CCA 证明结论。

以下命令复算正确性证书和旧公式。新证明的复验命令见[复验说明](qrom.md#8-复验)。

~~~sh
python analysis/correctness.py --verify analysis/results/correctness-v04.json
python analysis/ind_cca_bound.py --output analysis/results/ind-cca.json
~~~

历史 Core-SVP、现代攻击接口、功能测试和有限时序结果都有各自不同的证据边界，不能替代上述概率输入或独立密码分析。
