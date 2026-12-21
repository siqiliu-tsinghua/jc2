# 从 398 次到 399 次

[区间入口](../J2/ThreeNinetyNine/Last.lean)的 `J2.MinBad.le_three_hundred_ninety_eight` 证明，若最小反例较大次数至多为 399，则至多为 398。在特征零代数闭域上，`J2.jc2_399_of_398` 由 `JC₂ 398 K` 推出 `JC₂ 399 K`。由 [398 次定理](lean-398.md)得到 [J2.jc2_le_399](../J2/Degree404.lean)。

## 五条路径

[18 个候选角](../J2/ThreeNinetyNine/Cases.lean)经筛选留下[五条路径](../J2/ThreeNinetyNine/Table.lean)，对应 `J2.ThreeNinetyNine.track1` 至 `track5`。

| 序号 | 次数对 | 排除方法 |
| --- | --- | --- |
| 1 | (105,399) | [Ratios](../J2/ThreeNinetyNine/Ratios.lean) 在第 14 层读二次权。 |
| 2 | (114,399) | 同一文件在第 5 层读二次权。 |
| 3 | (171,399) | 同一文件在第 4 层读一次权。 |
| 4 | (285,399) | [Ten](../J2/ThreeNinetyNine/Ten.lean) 在第 4 层读三次权，排除十重根。 |
| 5 | (266,399) | [Five399.End](../J2/Five399/End.lean) 在第 8 层读二次权，比较两个五重根轨道。 |

## 第 5 条的二次权证明

在四旋覆盖上，首一母多项式为 $f(y)=y\,l(y^4)$，其中 $l$ 的次数为 12。候选重数是 $[5,2,2,2,1]$、$[5,5,1,1]$ 和 $[5,5,2]$。先用[母边次数上界](../J2/Five399/Moment.lean)处理 $y^2Q/P$。常数权和一次权的前置条件只读到第 7 层，各根贡献均为零。第 8 层的二次权留数和为零，单根和二重根仍无贡献。

在五重根 $z$ 处，普通留数 $v$ 满足 $4v^4[y^5]f(y+z)=-2J$，其中 $J\ne 0$。同轨的加权留数 $z^2v$ 相等。[归并轨道](../J2/Five399/Balance.lean)后，因单个五重轨道的贡献非零，[必有两个五重轨道](../J2/Five399/Pair.lean)，位置 $a,b$ 为非零且不同的四次幂。写 $l(x)=((x-a)(x-b))^5 L(x)$。将互为相反数的两个贡献升到四次方，[位置关系](../J2/Five399/Position.lean)为

$$
 a^2L(a)+b^2L(b)=0.
$$

对首一二次式 $L$ 的重根和两个不同根分别计算。[母边方程](../J2/Five399/Orbit.lean)先去掉所有不同根，再取[对数导数](../J2/Five399/Log.lean)。[四个系数等式](../J2/Five399/Rows.lean)中，前两式消去两个参数，后两式和位置关系的[显式线性组合](../J2/Five399/Eliminate.lean)给出 $(ab)^3=0$，两种情形均矛盾。

独立构建命令为 `python3 tools/lean_memory.py --wait lake build J2.ThreeNinetyNine.Last`。
