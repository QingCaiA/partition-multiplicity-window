# 中文形式化核验表

**定理 1 和定理 2 已通过 Lean 4.19.0 的源码编译、内核重放和传递公理依赖审计。**

[完整运行日志](formal/checks.txt) · [全部主张清单](VERIFICATION.md) · [汇总定理](formal/Window/Verified.lean) · [复现说明](formal/README.md)

## 核验基准

原稿见[首次发布的七页 PDF](paper/window.pdf)和 [LaTeX 源文件](paper/window.tex)。没有单独的摘要，第一页包含问题说明、两个定理和适用范围。此次逐项比较了首页、正文六节和中英文说明。原稿没有提出反例。

最初形式化时确定的[分拆模型](formal/Window/Model.lean)与[主要命题定义](formal/Window/Targets.lean)沿用自[提交 634dbab](https://github.com/QingCaiA/partition-multiplicity-window/tree/634dbabc417067aa158ccb656548f63e32c73d33)。两份文件内容没有改变。均匀分布的样本空间是所有无序整数分拆。计算重数的幂和、排序序列和占用统计量时使用同一份分拆。

## 核验结论

| 位置 | 已检查的内容 | Lean 入口 |
| --- | --- | --- |
| 定理 1，式（1） | 随机整函数在紧开拓扑下依分布收敛。给出了具体布朗运动和随机积分的整函数版本。 | [TheoremOne](formal/Window/TheoremOne.lean)、[SchauderBrownian](formal/Window/SchauderBrownian.lean)、[IntegralVersion](formal/Window/IntegralVersion.lean) |
| 定理 1 的导数推论 | 对任意固定实紧区间，全部自然数阶的导数联合收敛。极限过程的混合导数协方差对任意实参数及任意两阶成立。 | [Derivatives](formal/Window/Derivatives.lean)、[Covariance](formal/Window/Covariance.lean) |
| 式（2） | 局部高斯估计对完整总和与截去前缀后的尾和同时成立。误差上界不依赖整数格点。 | [Lattice](formal/Window/Lattice.lean)、[Realization](formal/Window/Realization.lean) |
| 式（3） | 从大圆盘上逐点的二阶矩界，得到小圆盘上随机上确界的二阶矩界。 | [Disk](formal/Window/Disk.lean) |
| 式（4） | 对任意固定复圆盘，去重和与独立行近似的均方上确界误差为 $O(1/H)$。积分中保留了随机上确界。 | [Approx](formal/Window/Approx.lean)、[ErrorField](formal/Window/ErrorField.lean)、[TheoremOne](formal/Window/TheoremOne.lean) |
| 式（5） | 任意连续测试函数对应的调和加权黎曼和及论文尺度下的极限。两个中间随机整函数也具有相同的弱极限。 | [Harmonic](formal/Window/Harmonic.lean)、[Kernel](formal/Window/Kernel.lean)、[AuxiliaryFields](formal/Window/AuxiliaryFields.lean) |
| 式（6） | 任意 $1<p<\infty$ 的排序尾部期望界，覆盖有限截断和无限极限样本。还验证了有限最优匹配与 $p=1$ 的发散性。 | [Matching](formal/Window/Matching.lean)、[RankTail](formal/Window/RankTail.lean)、[ExponentialMoments](formal/Window/ExponentialMoments.lean)、[RankSeries](formal/Window/RankSeries.lean) |
| 式（7） | 所有正阈值、$0\le s\le1$ 的生成函数，任意排名分布，以及最大、第二大重数的无穷表达式。 | [Extremes](formal/Window/Extremes.lean)、[OrderStatistics](formal/Window/OrderStatistics.lean)、[Assembly](formal/Window/Assembly.lean) |
| 式（8） | 单个与成对重数的估计、对角与非对角协方差求和、核的对称性及半正定性、有限组占用统计量的高斯极限。 | [BinCovUniform](formal/Window/BinCovUniform.lean)、[BinCov](formal/Window/BinCov.lean)、[BinCovForm](formal/Window/BinCovForm.lean)、[JointOccupancy](formal/Window/JointOccupancy.lean) |
| 定理 2 | 对每个固定实数 $p>1$ 及每个有限测试函数族，排序序列、整函数和占用统计向量联合收敛，三个极限相互独立。相应点测度和导数可同时保留。 | [Factorization](formal/Window/Factorization.lean)、[JointWeak](formal/Window/JointWeak.lean)、[Manuscript](formal/Window/Manuscript.lean)、[Verified](formal/Window/Verified.lean) |

## 怎样判断证明有没有留下前提

以式（2）为例，原先的 `Assembly.ranked_and_vague_of_lattice` 有一个显式前提 `h : LatticeEstimate`。当时即使这条推论通过检查，也不能宣称原题完成。现在 `Fourier.local_limit` 给出了这个前提的证明，`Fourier.ranked_and_vague` 直接得到均匀分拆的边缘收敛。最终 `Window.joint_real` 接受的只有指数、其范围条件和测试函数族。

类似地，`Window.theorem_one` 同时给出整函数极限、光滑函数极限和导数协方差。它不要求调用者预先提供布朗运动、有限维收敛或紧性结论。完整联合分布由 `Window.theorem_two` 和 `Window.joint_observables` 核验。用于核查的 [Audit.lean](formal/Audit.lean) 还逐项检查了主要目标的类型。

## 证明路线与适用范围

- 原稿借助幂级数说明布朗积分具有整函数版本。形式化证明先用二进制 Schauder 级数构造连续路径，再用分部积分构造整函数，最后验证随机阶梯和按均方收敛到它。
- 原稿中去重和近似的若干误差项，在 Lean 中通过合并估计和鞅分解处理。对应的[一般删除不等式](formal/Window/EfronStein.lean)也另有证明。
- 第六节的两类删除估计见 [ModeCut](formal/Window/ModeCut.lean) 和 [OccupancyCut](formal/Window/OccupancyCut.lean)。实际联合极限还用到了[带早期相位的鞅估计](formal/Window/Stability.lean)。
- [SizeLower](formal/Window/SizeLower.lean) 保留了一条显式假设 Hardy–Ramanujan 渐近式的备选推导。主证明不依赖这一假设。该经典渐近式并非本仓库提出的研究结论。
- 这里检查的是数学命题及其证明。证明助手不判断全球首创性，不替代外部同行评审，也不核验自然语言中的每一句解释。数值程序不参与 Lean 证明。
