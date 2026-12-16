# 301 至 311 次的核验

[主定理](../J2/Degree311.lean)将最小反例的总次数下界从 301 提到 312。[独立检查](../Checks/Degree311.lean)直接以两个多项式的偏导行列式和代数自同构陈述结论。

[分段枚举](../J2/ThreeEleven/Cases.lean)和[路径表](../J2/ThreeEleven/Table.lean)由内核计算。九条路径只涉及四个次数对。下表按路径表的次序排列，方向写成 $(u,v)$。

| 序号 | 次数对 | 方向 | 排除依据 |
|---|---|---|---|
| 1 | $(208,304)$ | $(4,1)$ | [三重角的 13 比 19 方程](../J2/WideTriple/SixEnd.lean)，在特征 37 逐项检验幂恒等式 |
| 2 | $(112,308)$ | $(7,2)$ | [双覆盖上的三重角](../J2/QuarticEleven/End.lean)，终深 $25/11$，用奇数权方程消元 |
| 3 | $(204,306)$ | $(3,1)$ | [中间边的三个轻点](../J2/ThreeEleven/Eight.lean)满足八重角定理的界 |
| 4 | $(228,304)$ | $(7,2)$ | [两个共轭七重角](../J2/ThreeEleven/Seven.lean)的二次权 |
| 5 | $(228,304)$ | $(19,6)$ | [整深三重角](../J2/IntegralThree/End.lean)的共同平移和分数幂缺项 |
| 6 | $(228,304)$ | $(4,1)$ | [十六次列](../J2/TripleSixteen/End.lean)的三个零矩和三种约化 |
| 7 | $(204,306)$ | $(3,1)$ | [二十七次列的十七重角](../J2/TallSeventeen/End.lean)和四个次数分配 |
| 8 | $(204,306)$ | $(6,1)$ | [两个零矩](../J2/ThreeEleven/Five.lean)和至多两个五重根的插值 |
| 9 | $(204,306)$ | $(17,3)$ | [三个共轭五重角](../J2/ThreeEleven/Ninth.lean)的同值与二次律 |

## 双七重角的二次权

第 4 条路径的首列为 $f^3,f^4$，其中 $\deg f=19$。设七重根为 $\pm a$。对 $Y^jQ/P$，前一行的所需系数归零后，[反向上界](../J2/MomentOrder/Ceiling.lean)为 $20+j$。在 $j\le2$ 的范围内，只需控制低阶矩到第 21 行。七重角的终深为 $8/3$，从而 $3\cdot21<8\cdot8$，这些项都严格早于首个可能的贡献。其余根的重数至多为 3，到第 24 行仍不贡献。

[按覆盖的字符分离](../J2/ThreeEleven/Pair.lean)后，两个七重根在 $(j,i)=(0,22),(1,23),(2,24),(0,24)$ 这四格的贡献分别相等，故每格在每个根上都为零。取 $a$ 处的实际共同前缀 $a+tx+bx^2$。四格线性组合给出第 24 行的权
$$
(Y-tx)^2-a^2-2abx^2.
$$
代入 $Y=a+tx+bx^2+W$ 后得到 $2aW+(W+bx^2)^2$。在 $x,W$ 的权为 $3,8$ 时，最低权项恰为 $2aW$。因 $2a\ne0$，这迫使七重终角中 $WB/A$ 的负一次系数为零，与[三次根非零定理](../J2/NineBranches/Seven.lean)矛盾。

## 两种较长的系数检验

第 6 条路径用[三个零矩](../J2/TripleSixteen/Moments.lean)限制三重根。四个三重根给一种情形，五个三重根按辅助多项式为常数或一次再分成两种。三种情形都从[同一次归一化](../J2/TripleSixteen/Normalize.lean)导出，在特征 37 检查方程。

第 7 条路径用[矩的消失条件](../J2/TallSeventeen/Moments.lean)和 [GD 时钟的因子分解](../J2/LongSeventeen/Factors.lean)。记三个因子的次数为 $d,b,g$，须满足 $2d+b=10$ 和 $d+b+g=8$。故 $d=2,3,4,5$，分别由[四份恒等式](../J2/TallSeventeen/Powers.lean)处理。

[十六次列](../tools/certificates/generate_triple_sixteen.py)和[十七重角](../tools/certificates/generate_tall_seventeen.py)的脚本用于生成证书。构建时只读取 Lean 源码。
