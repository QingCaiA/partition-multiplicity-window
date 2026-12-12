# 随机整数分拆中不同重数的高斯极限

[英文论文](paper/window.pdf) · [中文核验表](VERIFICATION.zh-CN.md) · [全部主张清单](VERIFICATION.md) · [Lean 证明入口](formal/Window/Verified.lean) · [检查记录](formal/checks.txt)

**定理 1 和定理 2 均已通过 Lean 4.19.0 内核验证。** 论文和证明由 OpenAI Codex 生成，尚未经外部同行评审。这里的核验范围是 Lean 中明确陈述的数学结论，无法据此确认研究优先权。

## 从 15 的一个分拆说起

把 15 写成 $4+4+3+3+1$。其中 4 和 3 各出现两次，1 出现一次。我们把某个数字出现的次数叫作它的重数。在这个例子里，重数依次是 $2,2,1$。相同的重数只保留一次，得到集合 $\mathcal M=\{1,2\}$。

给定实参数 $a$，把集合里的每个重数取 $a$ 次方再相加，就得到 $D_a=1+2^a$。从整数 $n$ 的所有无序分拆中等概率抽取一个分拆，让 $a$ 连续变化，便得到一条随机曲线。我们研究 $a$ 在 $1/2$ 附近变化时，这条曲线怎样波动。

## 第 3 问，能否从若干点推到整条曲线？

[原报告](https://github.com/VladimirReshetnikov/ProveIt/blob/4163d271d0d7f44df80e3e89b5fca28ea66f0b59/SetTheory/Cardinals/docs/reports/generating-functions-and-asymptotics/oeis-sequence-asymptotics/a373271-distinct-multiplicity-values/article.tex#L2446-L2490)给出了有限多个参数点的联合极限，并在[第 3 问](https://github.com/VladimirReshetnikov/ProveIt/blob/4163d271d0d7f44df80e3e89b5fca28ea66f0b59/SetTheory/Cardinals/docs/reports/generating-functions-and-asymptotics/oeis-sequence-asymptotics/a373271-distinct-multiplicity-values/article.tex#L4504-L4512)中询问整条曲线的收敛性。难点在于，仅知道采样点的取值，仍可能漏掉采样点之间的剧烈波动。

设 $t=\pi/\sqrt{6n}$，$H=\log(1/t)$，$\mathbb E_n$ 表示均匀分拆下的期望。经过中心化和缩放后，

$$
\sqrt{\frac{t}{H}}\left(D_{1/2+z/H}-\mathbb E_n D_{1/2+z/H}\right)
\quad\Longrightarrow\quad
\sqrt{1-\frac{\pi}{4}}\int_{1/2}^{1}e^{zv}\,dB(v),
$$

其中 $B$ 是标准实布朗运动。箭头表示依分布收敛。允许 $z$ 取复数时，收敛发生在以紧集上一致收敛为拓扑的整函数空间中。在任意固定的实紧区间上，函数本身、斜率以及所有更高阶导数也联合收敛。证明见[定理 1](formal/Window/TheoremOne.lean)。

## 第 5 问，最大的重数和曲线的波动有什么关系？

[第 5 问](https://github.com/VladimirReshetnikov/ProveIt/blob/4163d271d0d7f44df80e3e89b5fca28ea66f0b59/SetTheory/Cardinals/docs/reports/generating-functions-and-asymptotics/oeis-sequence-asymptotics/a373271-distinct-multiplicity-values/article.tex#L4529-L4537)关注最大的几个重数和整个点集的极限。把集合中的值乘以 $t$，从大到小排列，在末尾补零。对每个固定的有限实数 $p>1$，这个序列在 $\ell^p$ 空间中依分布收敛。极限序列可以按下列方式生成。

1. 取相互独立的均值为 1 的指数随机变量 $E_1,E_2,\ldots$。
2. 依次计算 $E_1,E_2/2,E_3/3,\ldots$。
3. 将这些数从大到小排列。

相应的随机点测度在正半轴上按模糊拓扑依分布收敛。这里的“模糊拓扑”通过对每个紧支集连续函数求积分来观察点集。

[定理 2](formal/Window/Manuscript.lean)进一步证明，**极限中的随机曲线、排序序列和占用统计量向量三者相互独立。** 占用统计量记录哪些重数出现过，结论允许任意固定的有限组紧支集连续实测试函数。向量内部各个统计量通常存在相关性，其协方差见式（8）。

三类统计量在每个有限的 $n$ 都来自同一份随机分拆。这一点写进了[联合收敛的定义](formal/Window/Targets.lean)。先证明它们的[联合特征函数在极限中分解](formal/Window/Factorization.lean)，再识别出乘积概率分布。

## 如何复核

在仓库根目录使用安装了 Elan、Git 和 Python 3.10 或更高版本的环境运行

```sh
cd formal
lean --version
lake exe cache get
lake env python -I -B verify.py
```

[核验表](VERIFICATION.zh-CN.md)列出了各个公式的证明位置。[检查记录](formal/checks.txt)包含源码摘要、依赖版本、内核重放结果及公理依赖。仓库根目录的 `check.py` 用于有限枚举和数值比较，不参与形式化证明。
