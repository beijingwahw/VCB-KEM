# ML-KEM-1024 对比与性能测量

## 当前 v0.4 原生实现

同一台 Windows 11 x64 主机，CPython 3.14.8、MSVC 19.44。使用同一公开 KAT，预热 5 轮，正式 51 轮，每次在计时区外核对完整返回值。中位数如下。

| 操作 | [原实现](../analysis/results/kem-v04-before.json) | [改进后](../analysis/results/kem-v04-after.json) |
|---|---:|---:|
| 密钥生成 | 2.9291 ms | 2.9996 ms |
| 封装 | 1.3496 ms | 0.6306 ms |
| 展开私钥解封装 | 9.8997 ms | 4.2437 ms |
| 从 64 字节种子解封装 | 未提供 | 7.1535 ms |

封装和展开私钥解封装在该组样本的中位耗时分别降低约 53% 和 57%。密钥生成略慢，尚未证明这点差异具有统计意义。每次从种子解封装都重新生成完整密钥。以上是热进程墙钟时间，排除随机数生成，不反映吞吐上限、侧信道性质或跨机器性能。使用 `PYTHONPATH=src python -m analysis.kem_profile --output .cache/my-profile.json` 记录新数据，现有文件不会被覆盖。

在 84 层的每层中，`dot_prefix` 直接求负循环内积的第 0、1 个系数。固定坐标 b，位置 i 不超过 b 时与右向量的 b−i 项相乘，否则与 256+b−i 项相乘并取负。负项用 q−a 表示，每行最多 256×3329×3328 = 2,836,201,472，逐行模约减后再相加。长度 256 的完整 NTT 仍用于矩阵乘法和独立 Python 参考。二进制 BCH 校验按公开位置和幂次选取域元素，再按输入比特掩码异或。两处 C 实现都保留全长固定循环。测试覆盖全部 255 列、累加边界、完整 NTT 差分和原 KAT。

## 1. 历史测量范围

对照为 VCB-KEM-1024 v0.2（`eta=1,du=11,dv=8`）与最终 FIPS 203 的 ML-KEM-1024。两者均以 Python 3.14.8 标准库实现，使用确定性内部 API 排除操作系统随机数生成成本。测量不代表优化后的生产性能，也不表示常数时间。

环境：Windows 11、AMD64、Intel64 Family 6 Model 183 Stepping 1。预热 2 次，正式测量 12 次。完整原始数据见 `analysis/results/benchmark.json`。这是 v0.2 历史结果，复现必须显式使用旧源码快照：`VCB_SOURCE_ROOT=analysis/results/side-channel-before-src python analysis/benchmark.py`。当前原生源码不能通过基线哈希守卫覆盖该文件。

## 2. 尺寸

| 指标 | VCB v0.2 | ML-KEM-1024 | VCB / ML-KEM |
|---|---:|---:|---:|
| 封装钥 | 129056 B | 1568 B | 82.31× |
| 解封装钥 | 258144 B | 3168 B | 81.48× |
| 密文 | 1576 B | 1568 B | 1.0051× |
| 共享密钥 | 32 B | 32 B | 1× |
| 封装钥 + 密文 | 130632 B | 3136 B | 41.66× |

VCB 的密文多 8 字节（约 0.51%），不能声称节省密文；大公钥是主要尺寸代价。

## 3. 实测时间与分配峰值

时间为每次调用的中位数，括号内为均值。分配峰值由 `tracemalloc` 测量，是 Python 调用期间的分配量，不是进程总 RSS，也不等于输出对象大小。

| 操作 | VCB 中位/均值 (ms) | ML-KEM 中位/均值 (ms) | 中位耗时比 | VCB / ML-KEM 分配峰值 |
|---|---:|---:|---:|---:|
| KeyGen | 306.354 / 308.677 | 3.474 / 3.480 | 88.18× | 17.43× |
| Encaps | 112.693 / 116.565 | 4.694 / 5.040 | 24.01× | 10.85× |
| Decaps | 262.026 / 266.448 | 6.585 / 7.414 | 39.79× | 11.45× |

具体分配峰值依次为：VCB 6031782、4088564、4354529 字节；ML-KEM 346082、376931、380361 字节。性能数据反映当前参考实现的算术和内存布局，不能据此断言其他语言或优化实现的相对表现。

本表是 Python 固定工作量 BCH/PAM 阶段的历史测量，不是当前原生实现的性能结果。当前公开 BCH/PKE 已下沉到原生扩展，KeyGen、Encaps、Decaps 的当前测量必须由发布流程绑定实际归档、扩展、编译参数和目标 CPU；不能用本表或早期微基准代替该证据，也不能把性能测量外推为安全证明。

## 4. 当前原生发布性能与核心周期

本次 Windows 发布为 `dist/releases/cpython-314-win-amd64/531a7d0c5a31089323d094e2fcc80030/`。环境为 CPython 3.14.8、Windows 11、AMD64、MSVC 19.44.35229；处理器记录为 Intel64 Family 6 Model 183 Stepping 1。`release-manifest.json` 保存完整有效编译和链接 argv、target probe、Python/C 源哈希、二进制哈希以及全部证据哈希。

测量固定到组 0、逻辑 CPU 4，使用 `QueryThreadCycleTime` 的当前线程原始核心周期，非 TSC 替代；亲和性已恢复，计数单调性、实际目标和计数器关闭检查均通过。64 次空读的核心周期中位数为 9530，只单独记录，未从操作样本扣除。下表的墙钟毫秒和核心周期是两个独立指标，不用一个换算另一个，也不据此假定固定 CPU 频率。

每次生命周期操作 16 条；BCH 每块每类 128 条，每类合计 256 条；完整解封装每类 128 条。共 2032 条，无样本剔除，全部输出语义正确。完整原始记录、环境、计数器参数、实际加载二进制和分析源码哈希见 `evidence/cpu-cycles.json`。

### 4.1 生命周期操作的中位数

| 操作 | 墙钟中位数 (ms) | 核心周期中位数 |
|---|---:|---:|
| KeyGen | 3.316200 | 9,271,623 |
| Encaps | 1.670750 | 4,663,352 |
| Encrypt/FO 重加密 | 1.434750 | 4,004,366 |
| PKE Decrypt | 8.949450 | 24,795,058.5 |
| 原生 `derive_coins` | 0.227650 | 621,285 |
| 原生 `derive_key` | 0.015350 | 30,832.5 |
| BCH 单块编码 | 0.056500 | 146,457 |

这里的 `derive_key` 不包含完整 FO 解封装；不能把不同操作组合为未测量的性能结论。上述中位数仅描述本次固定夹具和进程。

### 4.2 BCH 与完整解封装比较

核心周期的每个组间比较执行 4000 次固定种子标签置换。`p` 是 `p_two_sided_add_one`，分辨率为 `1/4001`；未做多重比较校正。BCH 以 BCH0 为基线，完整解封装以 valid 为基线。

| BCH 类别 | 墙钟中位数 (ms) | 核心周期中位数 | 对 BCH0 的置换 p |
|---|---:|---:|---:|
| BCH0 | 3.782850 | 10,518,540 | — |
| BCH1 | 3.771550 | 10,525,405.5 | 0.976006 |
| BCH16 | 3.781500 | 10,545,307.5 | 0.763309 |
| BCH17 | 3.778000 | 10,522,742 | 0.496876 |

| 解封装类别 | 墙钟中位数 (ms) | 核心周期中位数 | 对 valid 的置换 p |
|---|---:|---:|---:|
| valid | 10.571800 | 29,469,620.5 | — |
| random-invalid | 10.610750 | 29,543,619.5 | 0.927768 |
| tampered-u | 10.639800 | 29,565,905 | 0.901775 |
| tampered-v | 10.607950 | 29,477,190.5 | 0.570107 |
| BCH1 | 10.601200 | 29,505,919.5 | 0.926018 |
| BCH16 | 10.577950 | 29,439,347 | 0.621095 |
| BCH17 | 10.607200 | 29,530,866.5 | 0.952012 |

本次核心周期 BCH17/BCH0 的 p 值为 0.496876，本轮各核心周期比较均未低于 0.05；p 值不是效应大小，未显著也不证明零差异或恒定时间。早期原生结果保留在 `analysis/results/`，不覆盖历史证据，也不与本发布的数值混用。Linux GCC/Clang 因 `perf_event_open` 返回 `EPERM` 没有对应核心周期结果，完整发布被明确拒绝；不能用 Windows 结果替代。其他逻辑 CPU、微架构、密钥群体和远程攻击条件均未覆盖。

后续普通 GIL 开发验收发布 `29a8ebe0667205baac22a4326ac62c5f` 和 free-threaded 开发验收发布 `da1a6ab9d5ce07f1221fdc7440a7f69b` 各完成同一组 2032 条核心周期记录，证据分别位于 `.cache/development-windows-gil-release-v2` 和 `.cache/runtime-development/freethreaded-release-v2` 的对应发布 `evidence/cpu-cycles.json`。不同运行时和进程的数据不混合统计，也不替换 `dist` 当前指针；有限测量仍不是恒定时间证明。

Windows x86 发布 `1e053d15461cabf7cdd4970b599534ba` 也在组 0、逻辑 CPU 6 完成 2032 条真实核心周期记录，见 `.cache/runtime-development/win32-release-v1/releases/cpython-314-win32/1e053d15461cabf7cdd4970b599534ba/evidence/cpu-cycles.json`。这是同一物理主机上的 32 位进程测量，不据此声称覆盖其他微架构。

Arm64 原生时序仍未覆盖。QEMU 功能基线之外的机器审计中，GCC/Clang 两个模块的源码和机器违规均为 0；Clang 的清理归属另有 DWARF 位置、逐字节覆盖及受限路径证据。没有原生周期、其他微架构或完整发布验收，不把仿真耗时、功能通过或局部机器诊断当作目标 CPU 性能、恒定时间或微架构证明。限定小栈诊断 `.cache/linux-314-arm64-small-stack-verification-v1/summary.json` 记录 GCC/Clang 的 128/192 KiB 场景通过，而 52/64 KiB 因 pthread 最小配置值不支持；这不是原 64 KiB 门槛通过、最小安全栈或高水位证明。Arm64 sanitizer 的正控与中断证据同样 `cycle_measurements=not-run`，不增加任何原生周期或性能数据。

最新 Linux PMU 探针仍记录 `EPERM`、计数器关闭和亲和性恢复，见 `.cache/linux-314-extended-diagnostics-v6/pmu-probe.json`。完整 GCC 发布返回 1，未生成发布指针或周期 JSON；通过的原生审计和 52/64 KiB 小栈证据保留在 `.cache/linux-314-release-gcc-v1/gcc/failures/515e4bcfc38b45488fef099843bae93b/`。Linux free-threaded 探针同样为 `EPERM`，成功读取数为 0，见 `.cache/linux-314-free-threaded-extended-diagnostics-v2/pmu-probe.json`；完整 GCC 发布返回 1，未生成 `current-cpython-314t-linux-x86_64.json` 或核心周期文件，117 个失败绑定文件已核验，见 `.cache/linux-314-free-threaded-release-gcc-v1/gcc-release-negative-verification.json`。Debian free-threaded 工具链的探针也返回 `EPERM`，成功读取数为 0，见 `.cache/linux-314-free-threaded-debian-extended-diagnostics/pmu-probe.json`；扩展诊断不具备发布资格，不产生操作周期结果。没有以 Windows 数据、TSC 或缩放值替代 Linux 核心周期。

## 5. FIPS 203 参考实现

[固定 NIST ACVP-Server 输入](https://github.com/usnistgov/ACVP-Server/tree/3adf0837732eab0f801b387692b2db2166687208/gen-val/json-files)的四份 JSON 以原始字节保存在 `tests/vectors/fips203-*.json`。运行 `python analysis/verify_mlkem_acvp.py` 离线复核。校验器先核验文件摘要，再按 tgId 和 tcId 配对，拒绝重复、缺失和不完整的组。若需重新获取固定输入，可显式执行 `python scripts/prepare_acvp.py --download`。

| 参数集 | 生成密钥 | 封装 | 解封装 | 封装钥检查 | 解封装钥检查 | 总计 |
|---|---:|---:|---:|---:|---:|---:|
| ML-KEM-512 | 25 | 25 | 10 | 10 | 10 | 80/80 |
| ML-KEM-768 | 25 | 25 | 10 | 10 | 10 | 80/80 |
| ML-KEM-1024 | 25 | 25 | 10 | 10 | 10 | 80/80 |

[报告及来源摘要](../analysis/results/acvp.json)覆盖 240 个样例。原有 `tests/vectors/mlkem1024-acvp.json` 中另外 80 个历史用例仍由 `tests/test_mlkem_ref.py` 执行。上述结果只验证样例一致性。纯 Python 参考实现只用于公开测试数据。

## 6. 结论边界

VCB 的研究增量是特定 BCH/8-PAM 码布局、线格式和可审查的相关噪声分析，而非性能优势。DFR 与攻击成本结论分别见 `docs/security.md` 和 `analysis/results/`。当前实现不是常数时间，未经独立密码审计，不得用于真实数据或生产系统。
