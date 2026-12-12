# 随机整数分拆中不同重数的高斯极限

> **形式化验证尚未完成，两项主定理都未获内核完整验证。** 原稿记录了候选证明。请以[逐项核验表](VERIFICATION.md)为准。目前不宣称已解决原报告的第 3 问或第 5 问。

[英文论文 PDF](paper/window.pdf) · [LaTeX 源码](paper/window.tex) · [验证程序](check.py) · [English](README.md)

2026 年 12 月 12 日。本研究手稿由 OpenAI Codex 生成，尚未经外部同行评审或证明助手形式化验证。

## 一个例子

把 15 写成 $4+4+3+3+1$。其中 4 出现了两次，3 也出现了两次，1 出现了一次。每个数字出现的次数叫作重数。把重复的次数只记一次，就得到集合 $\mathcal M=\{1,2\}$。

对集合中的每个重数取 $a$ 次方再相加，得到 $D_a=1+2^a$。如果在整数 $n$ 的所有无序分拆中等概率抽取一个分拆，那么 $D_a$ 随 $a$ 变化，形成一条随机曲线。研究的关键区域在 $a=1/2$ 附近。

## 原稿提出的待验证结论

[原研究报告第三部分](https://github.com/VladimirReshetnikov/ProveIt/blob/4163d271d0d7f44df80e3e89b5fca28ea66f0b59/SetTheory/Cardinals/docs/reports/generating-functions-and-asymptotics/oeis-sequence-asymptotics/a373271-distinct-multiplicity-values/article.tex#L2446-L2490)给出了有限多个参数点的联合极限。报告在[后续研究问题](https://github.com/VladimirReshetnikov/ProveIt/blob/4163d271d0d7f44df80e3e89b5fca28ea66f0b59/SetTheory/Cardinals/docs/reports/generating-functions-and-asymptotics/oeis-sequence-asymptotics/a373271-distinct-multiplicity-values/article.tex#L4476-L4537)中明确留下了两个问题。

**第 3 问关注整条曲线。** 只知道几个采样点的极限，还无法排除曲线在采样点之间出现剧烈波动。原稿定理 1 提出，经过中心化与缩放，整条曲线在任意固定的有界闭区间上依分布收敛到同一个高斯过程。斜率、二阶导数和任意固定阶导数也联合收敛。更强的表述允许参数取复数，并在每个紧集上使用一致收敛的拓扑。

令 $t=\pi/\sqrt{6n}$、$H=\log(1/t)$。对每个分拆使用 $D_a=\sum_{m\in\mathcal M}m^a$，以 $\mathbb E_n$ 表示均匀分拆下的期望。极限公式为

$$
\sqrt{\frac{t}{H}}\left(D_{1/2+z/H}-\mathbb E_n D_{1/2+z/H}\right)
\quad\Longrightarrow\quad
\sqrt{1-\frac{\pi}{4}}\int_{1/2}^{1}e^{zv}\,dB(v),
$$

其中 $B$ 是标准布朗运动。证明的关键是把重复重数造成的误差控制在整个复圆盘上，具体见论文第 3 页公式（4）。

**第 5 问关注最大的几个重数以及它们与曲线的关系。** 将不同的正重数乘以 $t$ 后从大到小排列，末尾补零。定理 2 提出了整个序列的极限。取相互独立、均值为 1 的指数随机变量 $E_1,E_2,\ldots$，把 $E_1,E_2/2,E_3/3,\ldots$ 从大到小排列，就是极限序列。对任意固定的 $1<p<\infty$，收敛在 $\ell^p$ 空间中成立。相应的点测度在正半轴上也依分布模糊收敛。

在极限中，上述序列、临界区间的高斯过程以及统计哪些重数出现过的高斯场相互独立。对最后这个高斯场，结论适用于任意有限组支集紧含于正半轴的连续测试函数。论文第 5 页还给出了第二大重数的极限分布公式。

## 怎样核验

在仓库根目录使用 Python 3.10 或更新版本运行以下命令，只用标准库。

```sh
python -I -B check.py
```

程序用直接枚举和生成函数两种方法，交叉核对 $n=4$ 至 $28$ 的全部 18,453 个分拆。核验项目包括单个重数出现的次数、成对出现的次数、最大重数的分布，以及 525 项曲线和一阶导数的协方差。另有五组计算检验独立随机变量近似中的积分界。有限计算用于排查定义和实现错误，论文中的极限论证仍需形式化验证。

报告中已有的高斯协方差公式，以及早期文献中最大重数的分布，均在手稿中列明出处。这里的“开放”指原报告明确列为未解决的问题。检索范围有限，无法据此确认全球首创。
