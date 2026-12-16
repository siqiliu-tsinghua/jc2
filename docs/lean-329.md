# 324 至 329 次的核验

[总定理](../J2/Degree329.lean)把最小反例的次数下界提高到 330。[独立检查](../Checks/Degree329.lean)以偏导行列式为非零常数为假设，结论是两个坐标给出代数自同构。

[分段枚举](../J2/ThreeTwentyNine/Cases.lean)和[路径表](../J2/ThreeTwentyNine/Table.lean)留下 34 条路径。第 14 条对应 325 次，另 33 条对应 324 次。326 至 329 次没有留下路径。表中编号从 1 开始。

| 编号 | 证明入口 |
|---|---|
| 1、2 | [斜率 6 和 4 上的九重根](../J2/ThreeTwentyNine/Nines.lean) |
| 3 | [斜率 4 上的两个九重根](../J2/ThreeTwentyNine/Pair.lean) |
| 4、30、31 | [九重和十二重的混合列](../J2/ThreeTwentyNine/MixedColumn.lean) |
| 5、7、13、17 | [八重根上方的四条分歧边](../J2/ThreeTwentyNine/Eight.lean) |
| 6 | [七九比的中点展开](../J2/SevenNine/Finish.lean) |
| 8 | [两组共轭四重根](../J2/TwinFour/Finish.lean) |
| 9 至 12 | [水平根的两种重数和带权极点界](../J2/ThreeTwentyNine/MixedRow.lean) |
| 14 | [325 次的二五比四重根](../J2/ThreeTwentyNine/Integral.lean) |
| 15 | [两处三重根的第三个矩](../J2/ThreeTwentyNine/SlopeFour.lean) |
| 16 | [外侧六重根与十七重根](../J2/ThreeTwentyNine/Sixfold.lean) |
| 18 | [十一重根的模 19 障碍](../J2/ThreeTwentyNine/Eleven.lean) |
| 19 | [二十一重根的一次矩](../J2/ThreeTwentyNine/TwentyOne.lean) |
| 20 | [斜率 5 后的十七重根](../J2/ThreeTwentyNine/SlopeFive.lean) |
| 21 | [带三重外根的八重分支](../J2/ThreeTwentyNine/Light.lean) |
| 22 | [三四比的单、双三重根](../J2/ThreeTwentyNine/Triple.lean) |
| 23 | [三四比的单八重根](../J2/AxisEight/Finish.lean) |
| 24 | [二十四重根和水平余量 9](../J2/ThreeTwentyNine/Cycles.lean) |
| 25、26 | [水平余量 6 的两种分配](../J2/ThreeTwentyNine/Tall.lean) |
| 27 | [两处或三处八重根和额外的水平根](../J2/ThreeTwentyNine/ExtraOctuple.lean) |
| 28 | [单二十重根](../J2/TwentyFold/Finish.lean) |
| 29 | [三个共轭五重根的一次权](../J2/ThreeTwentyNine/Ramified.lean) |
| 32 | [六重根在第 21 项的留数](../J2/ThreeTwentyNine/Six.lean) |
| 33 | [斜率 6 上的一处或两处七重根](../J2/ThreeTwentyNine/Seven.lean) |
| 34 | [十二重根分裂后的八重子角](../J2/ThreeTwentyNine/Twelve.lean) |

## 几条关键路径

- 第 6 条对应[正文](jc2d_1_404.md) §5.12。以两个轻根的中点为坐标原点，逐层读出括号，再用[两个余式](../J2/SevenNine/Remainders.lean)排除首项同时非零的可能。[脚本](../tools/certificates/generate324_midpoint.py)负责生成有限等式，Lean 核验等式和它们的适用条件。
- 第 8 条对应正文 §5.16。先比较两组四重根的[仿射坐标](../J2/TwinFour/Shared.lean)，再从轻根和重根两侧限制[判别式次数](../J2/TwinFour/Control.lean)。偶次行约束对称部分，奇次行给出[四次模型的前三行](../J2/TwinFour/Odd.lean)。这里复用[四次模型的矛盾](../J2/Quartic/End.lean)，只需前三行和判别式上界。
- 第 14 条的[二次模型](../J2/IntegralTwo/Model.lean)保留两个多项式和雅可比源项。[递推](../J2/IntegralTwo/Step.lean)将三种共振分别交给[有限系数核验](../J2/IntegralTwo/Exclude.lean)。
- 第 27 条用[有理矩行列式的极点界](../J2/RationalMinors/Budget.lean)处理额外水平分母。三处八重根的情形还需比较三处的母钟，进入[模 61 的消元](../J2/TripleClock/Finish.lean)。
- 第 28 条对应正文 §5.15。[反向行列式](../J2/TwentyFold/Ceiling.lean)在取等时还要求[根的重数与所占行数成比例](../J2/Minors/Allocation.lean)。正向的五个矩相继消失，再由[终角分数幂的缺项定理](../J2/GD/Terminal.lean)排除两个缺项同时发生。

## 第 23 条的有限极点计算

此处的原次数对为 $(243,324)$。把雅可比源项拉直到 $Jx^6$，写
$$
 P=p(y)+b(y)x+E(y)x^2+A(y)x^3,\qquad d=p',\qquad \deg d=26.
$$
[第五、六行消失](../J2/AxisEight/Empty.lean)且[第七行有非零源项](../J2/AxisEight/Taylor.lean)。[逐根比较重数](../J2/AxisEight/Orders.lean)得到 $b=kd$，其中 $k\ne0$。有理函数
$$
 \frac{E-k^2d'/2}{d}
$$
只有单极点。[无穷远展开](../J2/AxisEight/Ratio.lean)和[部分分式](../J2/AxisEight/Principal.lean)把各有限极点的留数之和固定为 $-4k^2$。

在每个实际极点提取最低齐次项。[局部参数](../J2/AxisEight/Parameter.lean)满足
$$
 10r^5+15r^4+15r^3+45r^2+27=0,
 \qquad \operatorname{res}=\frac{k^2r^2}{3}.
$$
因此[至多 26 个参数的平方和](../J2/AxisEight/Poles.lean)为 $-12$。在特征 53 的剩余域里，[五项 Frobenius 和](../J2/AxisEight/Frobenius.lean)满足
$$
 4\sum_{j=0}^4(r^2)^{53^j}+3=0.
$$
[求和](../J2/AxisEight/Trace.lean)给出极点数 $n$ 满足 $3n\equiv240\pmod{53}$，即 $n\equiv27\pmod{53}$，与 $0\le n\le26$ 矛盾。
