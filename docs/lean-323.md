# 320 至 323 次的核验

[主定理](../J2/Degree323.lean)把最小反例的次数下界提高到 324。[独立检查](../Checks/Degree323.lean)直接从两多项式的偏导行列式为非零常数推出它们定义代数自同构。

[分段枚举](../J2/ThreeTwentyThree/Cases.lean)和[路径表](../J2/ThreeTwentyThree/Table.lean)在本段留下 14 条路径，全部位于 320 次。编号从 1 开始。

| 编号 | 证明入口 |
|---|---|
| 1 | [三四比的四簇分裂](../J2/ThreeTwentyThree/First.lean) |
| 2 | [7∶10 六重根的二重覆盖](../J2/ThreeTwentyThree/Six.lean) |
| 3 | [9/2 边的公共指标约束](../J2/ThreeTwentyThree/Halves.lean) |
| 4 | [两处五重根的带权矩](../J2/ThreeTwentyThree/Quint.lean) |
| 5 | [七八比的三个共轭三重根](../J2/ThreeTwentyThree/Orbit.lean) |
| 6 | [两处共轭七重根](../J2/ThreeTwentyThree/Conjugates.lean) |
| 7 | [十三重根的极点阶](../J2/ThreeTwentyThree/Thirteen.lean) |
| 8 | [三五比的十重根与二重根](../J2/ThreeTwentyThree/Ten.lean) |
| 9 | [十二重根的第四个迹](../J2/ThreeTwentyThree/Twelve.lean) |
| 10、11 | [终宽为二的三次矩](../J2/ThreeTwentyThree/Doubles.lean) |
| 12 | [用五次多项式分离三重根](../J2/ThreeTwentyThree/Triples.lean) |
| 13 | [额外的四重水平根](../J2/ThreeTwentyThree/Extra.lean) |
| 14 | [四处三重根的微分约束](../J2/ThreeTwentyThree/Satellites.lean) |

## 四簇分裂

[正文](jc2d_1_404.md) §5.11 引用了前稿中关于四次权的结论。这里从公共首行和有限留数出发，在多项式环中补出该结论。

1. [父面](../J2/FourClusters/Site.lean)上有三重根和单根。[反向次数界](../J2/FourClusters/Lower.lean)利用第二个迹的非零性降到总次数分别为 48、64 的表。[原表](../J2/FourClusters/Input.lean)满足 $[P,Q]_{t,Z}=(J/3)t^2$。
2. [终角](../J2/FourClusters/Correction.lean)去掉平移和第一项整倍数修正。[第四、八层](../J2/FourClusters/Motion.lean)满足两次缩放关系，第八层计入第四层的平方项。[有限除法](../J2/FourClusters/Remainder.lean)把缩放关系传给局部留数。
3. [带权留数](../J2/FourClusters/Weighted.lean)中，横向一次项带有 $\epsilon^{19}$，因而前七个整数系数只需核对第 1、5 层，两层都消失。[四条中心曲线](../J2/FourClusters/Point.lean)模 $x^7$ 即可确定所需的函数值与导数。
4. [全局矩](../J2/FourClusters/Moments.lean) $M_n=\sum_i\zeta_i^n\mu_i$ 在模 $x^7$ 下只有 $j+3\le n$ 且 $j+3\equiv n\bmod 3$ 的第 $j$ 项可能非零。[正交递推](../J2/FourClusters/Orthogonal.lean)从高次往低次确定 $\prod_i(y-\zeta_i)$ 的支撑，得到[四次权](../J2/FourClusters/Quartic.lean)。[逐阶提升](../J2/FourClusters/Lift.lean)到模 $x^{64}$ 后，[带余除法](../J2/FourClusters/Division.lean)给出原表的常数余式和两个三次余式。
5. [原表换元](../J2/FourClusters/Physical.lean)和[外根的两行比较](../J2/FourClusters/Aligned.lean)给出[两个首一四次式的乘积](../J2/FourClusters/Balance.lean)等于 $G^2$。从[第七、六行](../J2/FourClusters/Coefficients.lean)可读出正文式 (5)。内外幅值比 $z=-D_I/(3D_O)$ 满足
   $$
   (3z^2+1)(225z^4+174z^2+25)=0.
   $$
   [有理系数的恒等式](../J2/FourClusters/Ratio.lean)直接排除所需比值，适用于任意代数闭的特征零域。
6. 若 $G(0)\ne0$，[低次行消元](../J2/FourClusters/Nonzero.lean)同时处理有重根的情形。若 $G(0)=0$，[交点方程](../J2/FourClusters/Intersection.lean)与低次行迫使 $G=Z^4$。给 $t,Z$ 分别赋权 3、1，[最低权雅可比](../J2/FourClusters/Lowest.lean)在 $(0,1)$ 的值给出 $2z^2-z+1=0$，与幅值比方程[矛盾](../J2/FourClusters/End.lean)。这一步只用有限个多项式系数。

## 另外两条较长的路径

七八比先由[增长界](../J2/SevenEight/Growth.lean)得到[小次数模型](../J2/SevenEight/Small.lean)。[特化](../J2/SevenEight/Reduction.lean)保留非零坐标，再在特征 47 下[检查消元结果](../J2/SevenEight/End.lean)。[模型脚本](../tools/certificates/corner320.py)与[生成脚本](../tools/certificates/generate320_layers.py)用于构造证书，Lean 独立核对有限等式。

三五比十重根的路径把四重、二重、十重三个中心置于同一张表。[有限提升与微分阶数](../J2/TenSplit/End.lean)同时约束首个非零项在三处的阶数，并与总次数比较。
