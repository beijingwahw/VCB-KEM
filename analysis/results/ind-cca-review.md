# IND-CCA 独立子代理数学复核摘要

复核性质：由独立子代理对 `docs/ind-cca.md`、实现和数值推导进行只读数学复核，再由主线程修订。它不是独立生产审计、外部认证或密码学界评审。

## 最终结论

**在文档明确声明的模型内，三部分归约均已闭合并通过复核：** selector 一致的 FO correctness、与 Jiang KEM-I 字面一致的联合 QROM，以及实际种子模型的切片 O2H 过渡。

该结论严格限于可编程 QROM、前缀一致理想 XOF、单密钥、无预查询、有界执行，以及一次运行的派生 CPA 实验。[精确 top-G 分析](../../docs/mlwe-advantage.md)已给出攻击优势下界，但没有可用于安全归约的非平凡优势上界数值，仍不能登记非空的具体安全位数；固定 SHA3/SHAKE 的标准模型、多用户模型和生产侧信道不在结论内。

## correctness 复核：已完成

独立复核检查了 `docs/ind-cca.md` 第 4 节、`analysis/correlation.py`、`analysis/deterministic_correlation.py` 和逐点测试。确认：

1. **量词正确。** 逐点包含
   \[
   F_{K,m,R}\subseteq\widetilde F_{K,R}
   \]
   在取最坏消息和密钥期望之前消去 selector，因此直接覆盖
   \[
   \delta_*=\mathbb E_K[\max_m p_{K,m}]
   \]
   以及任意依赖完整公钥、秘密钥的消息选择器。
2. **噪声和包络正确。** 接收值为 \(E(a)+N^0-\Delta_v\)，使用模 \(q\) 中心绝对值；扩张决策距离给出 \((\tau_1,\tau_2,\tau_3)=(201,617,1033)\)，实际 Hamming 权重逐点不超过包络。
3. **条件独立正确。** 固定共享 \(A,r,e^{(1)},\Delta_u\) 后，一个码块的 84 层条件独立；两个码块只取 union bound。2049 项、\(V_z\le4149\)、包络 MGF 和两码块公式均与实现一致。
4. **逐点测试充分。** `tests/test_correlation.py` 穷举全部 \(8\cdot3329\cdot15=399480\) 个发送电平、噪声和 \(\Delta_v\) 组合，检查距离蕴含和包络支配。相关 correctness 测试独立运行为 10/10 通过。
5. **数值一致。** 正式参数返回范数阈值 4148、范数项约 `2^-184.518365652671`、双码块包络项约 `2^-159.9818195169`、总界
   \[
   D_{env}\approx2^{-159.98181945762246}.
   \]
   数值不是 directed-rounding 形式区间算术证书。
6. **辅助预言机取平均正确。** 先逐辅助预言机建立界，再用 Jensen 合并；实际 XOF 的联合采样分布与理想 CBD 相同，不要求每个固定 XOF 都有小 DFR。

复核发现并已修正一处文档笔误：CBD(1) 平方的 MGF 是
\[
M_{sq}(t)=\frac{1+e^t}{2},
\]
不是 \((1+\cosh t)/2\)。实现和数值一直使用正确公式，所以该修正不改变 \(D_{env}\)。

## 联合 QROM 复核：已完成

v0.4 直接采用与 Jiang KEM-I 字面一致的构造，避免组合 KDF 带来的额外提取义务：

- `src/vcb_kem/randomness.py:12-21` 中 \(G\) 为 SHA3-256，输出 256 位 coins；`derive_key(message,ciphertext)` 是固定输入长度下的直接 \(H(m,c)\)；`implicit_reject` 是独立域的 \(J(z,c)\)。
- `src/vcb_kem/kem.py:34-37` 计算 \(c=Enc(ek,m;G(a\|m))\) 和 \(K=H(m,c)\)；`kem.py:63-68` 完整重加密并比较原始密文，matched 时返回 \(H(m',c)\)，否则返回 \(J(z,c)\)。
- 固定公开前缀 \(a=H_{ek}(ek)\) 只是将 Jiang 的 \(G(m)\) 实例化为 \(G(a\|m)\)，不改变随机函数分布或定理形式。没有 \(\bar K\)、独立 \(H_c\)、组合 KDF 或自造挑战游戏。

独立 \(J\) 的秘密前缀混合正确：
\[
|\Pr[Q_0]-\Pr[Q_1]|\le2Q_J2^{-128},\qquad Q_J=q_J+q_D.
\]
该 \(Q_1\) 已对应 Jiang 的 Game G1：有效路径为独立 \(H(m,c)\)，无效路径为独立 \(H_2(c)\)。故从 Jiang Game G1 起继续剩余证明，**不再添加**原始隐式拒绝种子替换的 \(2Q_H/\sqrt{|\mathcal M|}\) 项。文档已采用这一精确措辞，不把完整定理误当作需要重复计费的二次黑盒调用。

预算与 direct-message OW 系数经复核一致：
\[
Q_H=q_H+q_D+1,\qquad Q_G=q_G+q_D+1+Q_H,
\]
每次 Jiang matched \(H\) 模拟至多额外计算一次 \(g\)，即一次 \(G\)。最终
\[
\varepsilon_{CCA}(\Omega)\le
2Q_J2^{-128}+4Q_G\sqrt{\delta_\Omega}
+2(Q_G+Q_H)\sqrt{\varepsilon^{eq}_{OW}(\Omega)},
\]
其中 direct-message OW 满足
\[
\varepsilon^{eq}_{OW}\le2\varepsilon_{CPA}+2^{-256},
\]
根号内不额外加入 PCO correctness 项，外层仍保留 \(4Q_G\sqrt{\delta_\Omega}\)。辅助公开预言机在 FO 游戏中保持固定，逐 \(\Omega\) 构造 OW 对手后再用 Jensen 合并，顺序正确。

## 实际种子模型复核：已完成

首次复核发现四个种子值的两两相等会破坏独立视图条件和公开矩阵零损失声明。修订后加入预采样和公平随机碰撞中止，六个事件的总损失至多为 \(6/N\)，并分别支付三次切片 O2H 损失。复查确认：

- 非碰撞分支不再保留公开种子或原切片验证路径，每个秘密至多排除三个候选值，故 \(p_{guess}\le1/(N-3)\)。
- 实际半输出 \(H_\rho/H_\sigma\) 通过相干投影嵌入联合 \(H_{rs}\)；提取只测外部接口，KeyGen 和挑战的原切片求值不进入提取候选。
- 排除 \(\rho=\sigma,\rho=R\) 后，公开矩阵条件原始流与私有切片不重叠，零统计损失和 84+1 混合成立。
- 最终
  \[
  \Delta_{seed}=\frac6N+\frac{2(Q_{rs}+2Q_X)}{\sqrt{N-3}},\qquad N=2^{256},
  \]
  与 `analysis/ind_cca_bound.py` 一致。
- 每次 matched \(H\) 模拟至多一次 \(G\) 和一次 Enc，因此
  \[
  Q_X=q_X+688+108(Q_H+1)
  \]
  与 \(Q_G=q_G+q_D+1+Q_H\) 的隐式预算一致；无 \(sk\) 解封装不再另加普通 \(q_D\) 次 Enc。

## 工程验证

- 全部 119 项单元测试通过，`analysis/results/unit-tests.txt`。
- `scripts/build.py` 和 `dist/vcb-kem.pyz self-test` 通过，`analysis/results/build-and-self-test.txt`。
- ML-KEM-1024 基线 80/80 ACVP 用例通过，`analysis/results/acvp.json`。
- v0.4 KAT、真实随机 API、消息往返和篡改后的隐式拒绝均通过。
- v0.4 兼容守卫固定 KEM、randomness、params 的当前源码哈希，并保留消息、解码、错误重量和测量语义检查；v0.2 历史计时记录未被改写。
