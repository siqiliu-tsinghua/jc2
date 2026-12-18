# 从 347 次到 359 次

[Degree359](../J2/Degree359.lean) 证明，若存在最小反例，较大的总次数至少为 360。
上一次的[路径分类](../J2/ThreeFortyNine/Remaining.lean)已经把 349 次以内的情况
缩小到 $(232,348)$。这次同时排除该次数对和
[350 至 359 次路径表](../J2/ThreeFiftyNine/Table.lean)中的十条路径。

## 348 次的两种根分布

[归一化](../J2/Seven348/Input.lean)后，24 次母多项式在 $0,1$ 各有一个七重根。
若恰有两处七重根，其余根都为单根。[次数界](../J2/Seven348/Common/Cap.lean)
允许把两个多项式的横向次数分别限制在 8 和 12 以内。
[同一个非零行列式](../J2/Seven348/Twin/Determinant.lean)的次数至多为 4，
两处七重根却要求它含有一个八次因子。

若有第三处七重根 $r$，则 $r\ne0,1$。
[特征 17 的约化](../J2/Seven348/Triple/Reduction.lean)同时保留三个标点的局部等式，
以及两行系数不同时为零的条件。[仿射变换](../J2/Seven348/Triple/Model.lean)
把两个首一三次式写成 $T$ 和 $T+V$，其中

$$
T(Y)=Y^3+xY^2+tY+u,\qquad V(Y)=Y^2+v.
$$

母方程给 $T\mid T'V^5-1$。加上两条变分等式，
[三个余式](../J2/Seven348/Triple/Equations.lean)各有三个系数要消失。
[分块消元](../J2/Seven348/Triple/Cert/Rank.lean)从这些等式推出
$a=d=b=c=0$，与[归一化时保留的非零条件](../J2/Seven348/Triple/End.lean)矛盾。

## 350 至 359 次的十条路径

| 较大次数 | 比例 | 路径数 | 排除方法 |
|---|---|---:|---|
| 350 | 2∶7、3∶7、5∶7 | 3 | [六重根](../J2/Six350/End.lean)分成三对单根或一对三重根，分别用三次迹和五次迹检验。 |
| 350 | 4∶5 | 1 | [九重根](../J2/Nine350/End.lean)处的第 22 项迫使局部展开的第二项消失，与模 41 的检验冲突。 |
| 351 | 2∶3 | 2 | 一条沿[中间边](../J2/Eight351/Link.lean)传递，另一条在[两处或三处八重根](../J2/Eight351/End.lean)上检验。 |
| 352 | 15∶22 | 1 | 应用已有的[三重根排除](../J2/WideTriple/SevenEnd.lean)。 |
| 352 | 3∶11 | 1 | 在二重覆盖上跟踪 $Q/P^2$，子图的[第 54 项](../J2/Six352/Child.lean)与终角的线性留数矛盾。 |
| 352 | 3∶4 | 1 | [二十八重根](../J2/TwentyEight352/End.lean)在四重覆盖上有两种分裂方式。二次权的第 9 项下降成子图的第 5 项，同时排除两种分布。 |
| 357 | 7∶17 | 1 | [五重根](../J2/Five357/End.lean)的归一化数据在特征 41 下违反系数恒等式。 |

[区间归并](../J2/ThreeFiftyNine/Triple.lean)先把较大次数压到 349 以内，
再把可能的最小反例归入 348 次的第三处七重根情形。

[348 次消元](../tools/certificates/generate348_triple.py)、
[350 次六重根](../tools/certificates/generate350_six.py)和
[九重根](../tools/certificates/generate350_nine.py)、
[351 次八重根](../tools/certificates/generate351_eight.py)、
[357 次五重根](../tools/certificates/generate357_five.py)的生成程序只用于重建证书。
Lean 从原假设推导输入方程，核对各步消元。
[独立题面](../Checks/Degree359.lean)直接陈述偏导行列式和代数自同构，
[公理清单](../Checks/Axioms.lean)包含两条七重根分支和主定理。
