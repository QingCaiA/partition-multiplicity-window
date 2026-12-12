# 形式化核验范围

**未达到全部通过的要求。** 本仓库保留原始论文、PDF 和首次发布的 Git 记录。前两页中“定理 1”“定理 2”的编号用于定位原稿，不代表整条论证已获 Lean 核验。原始论文没有单独的摘要，首页包含问题说明、两项定理和范围说明，也没有提出反例。

[完整逐项对照表](VERIFICATION.md) · [复现与版本](formal/README.md) · [运行记录](formal/checks.txt)

## 两个主要问题

| 研究问题 | 对应 Lean 命题 | 实际进度 |
| --- | --- | --- |
| 第 3 问，随机曲线的整体收敛 | [Targets.EntireLimit 和 SmoothLimit](formal/Window/Targets.lean) | 已证明从有限维收敛和局部二阶矩界到整函数收敛、再到所有阶导数收敛的推论。用于原分拆模型的前提仍未全部证明。 |
| 第 5 问，最大重数及其与占用场的联合极限 | [Targets.RankedLimit、PointLimit 和 JointLimit](formal/Window/Targets.lean) | 已构造极限模型并核验排序和点测度的转换。就两项边缘收敛而言，[Assembly.ranked_and_vague_of_lattice](formal/Window/Assembly.lean) 留下了式（2）这一个前提。与两个高斯场的联合收敛和三者相互独立仍未证明。 |

## 原稿公式对照

| 公式 | 核验结论 | 主要文件 |
| --- | --- | --- |
| （1）整函数弱收敛 | 未通过。缺少极限整函数版本的构造、实轴有限维极限以及均匀分拆的局部二阶矩界。 | [Upgrade](formal/Window/Upgrade.lean) |
| 定理 1 的混合导数协方差 | 已通过。对符合原稿定义的任意布朗积分整函数版本，所有实参数、所有自然数阶数都成立。证明包含可积性，未把所求协方差作为前提。 | [Covariance](formal/Window/Covariance.lean) |
| （2）局部高斯估计 | 未通过。须对总和与截去前 J 行的尾和，在全部整数格点上同时控制误差。均值、前缀方差、中心偏移及该估计如何推出换测度结果已有证明。 | [Local](formal/Window/Local.lean)、[PrefixVariance](formal/Window/PrefixVariance.lean) |
| （3）圆盘上的二阶矩界 | 已通过。对可测的随机整函数，只要较大闭圆盘上有统一的有限逐点二阶矩上界，即可控制小圆盘上的最大值。 | [Disk](formal/Window/Disk.lean) |
| （4）独立行近似的均方误差 | 未通过。已写明实际截断、均值、圆盘上确界和量词。重数碰撞误差、幂函数及取整误差还缺完整证明。 | [Estimates](formal/Window/Estimates.lean) |
| （5）调和加权黎曼和 | 已通过。允许任意在指定闭区间上连续的测试函数，也核验了论文中的参数替换。 | [Harmonic](formal/Window/Harmonic.lean)、[Kernel](formal/Window/Kernel.lean) |
| （6）排序尾部期望界 | 已通过。覆盖任意有限实指数 p > 1、全部允许的前缀长度和截断长度，以及无限极限样本。采用直接排序差估计。 | [RankTail](formal/Window/RankTail.lean) |
| （7）超阈值个数的概率生成函数 | 已通过。含全部合法参数、任意排名的分布函数、最大与第二大值两个无穷表达式。这里的概率空间是独立指数变量的乘积空间。 | [OrderStatistics](formal/Window/OrderStatistics.lean)、[Assembly](formal/Window/Assembly.lean) |
| （8）占用场协方差极限 | 未通过。核函数及对任意有限组紧支集连续测试函数的目标已定义。协方差极限、鞅中心极限定理的应用及联合独立性仍缺证明。 | [Targets](formal/Window/Targets.lean)、[Estimates](formal/Window/Estimates.lean) |

## 怎样读审计记录

- `def ... : Prop` 定义一个命题。它本身不构成证明。
- 若定理参数中有 `h : LatticeEstimate`，核验通过的内容是“若该估计成立，则结论成立”。这不能解除对估计本身的证明义务。
- [SizeLower](formal/Window/SizeLower.lean) 把 Hardy–Ramanujan 渐近式显式写成一条备选推导的前提。它没有作为公理加入，也没有在这里证明或代替式（2）。
- 内核重放涵盖本仓库逻辑声明。依赖库按固定版本导入。公理审计检查传递依赖，允许 Lean 标准的命题外延、经典选择和商类型相容性。检查日志中的声明数包括辅助引理和编译生成的定理。
- 原始 `check.py` 的有限枚举和数值比较不参与 Lean 证明。
