# 361 至 374 次证明导读

[主定理](../J2/Degree374.lean)从 [360 次](../J2/Degree360.lean)继续。
[最小反例的路径](../J2/Path/Survivor.lean)保留原来的两个次数。
内核分别计算 [361 至 369 次](../J2/ThreeSixtyNine/Table.lean)和
[370 至 374 次](../J2/ThreeSeventyFour/Table.lean)的路径表。
第一张表有九条，第二张表只有一条。逐项排除后，最小反例的较大次数至少为 375。

## 第一张表

序号按表中出现的先后排列。次数一栏按小、大两个分量排序。

| 序号 | 次数 | 排除依据 |
| --- | --- | --- |
| 1 | 99、363 | [四重根](../J2/Four363/End.lean)上的二重零点检验给出局部贡献的五次幂。若有两处四重根，再比较两点的位置。 |
| 2 | 231、363 | [八重根](../J2/Octuple363/End.lean)由 [Hankel 行列式估计](../J2/Octuple363/Estimate.lean)限制横边，再到特征 59 验证剩余方程。 |
| 3 | 260、364 | [三重根](../J2/Triple364/End.lean)在同一个五次代数中核验从 1 到 19 的十个奇数层。由这些层推出的消失条件与末端首项冲突。 |
| 4 | 273、364 | [三重轨道](../J2/Triple364Axis/Fourth.lean)通过三重覆盖上的矩条件排除。 |
| 5 | 273、364 | [四重轨道](../J2/Triple364Axis/End.lean)比较两个位置的贡献，在[特征 19](../J2/Triple364Axis/Residue19.lean)核对余式。 |
| 6 | 273、364 | [二重覆盖上的三重根](../J2/Integral364/End.lean)由第十六阶矩和约化后的次数界排除。 |
| 7、8 | 242、363 | [四重覆盖](../J2/Orbit363/End.lean)同时处理重数为二和五的两个入口。 |
| 9 | 242、363 | [高度十一的列](../J2/ThreeSixtyNine/Doubles.lean)降到单位斜率后，对二重根作三个矩检验。 |

## 第二张表

次数为 279、372。高度 24 的列有两个十一重根。
[排除定理](../J2/Eleven372/End.lean)同时追踪两处的三阶与四阶贡献。
将母钟方程降到特征 19 后，两个位置所需的关系互相矛盾。

## 复核

[独立题面](../Checks/Degree374.lean)直接以偏导行列式和代数自同构表述结论。
[公理检查](../Checks/Axioms.lean)覆盖两张表、各排除定理、两个下界和总定理。

[八重根](../tools/certificates/generate363_octuple.py)、
[四重覆盖](../tools/certificates/generate363_orbit.py)和
[五次代数](../tools/certificates/generate364_triple.py)的证书生成程序可用来重建相应文件。
证明所用的恒等式由 Lean 在项目内核验。
