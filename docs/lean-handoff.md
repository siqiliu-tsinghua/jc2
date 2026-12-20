# Lean 证明交接

**主线已合并至 384 次。** [385–389 次表](../J2/ThreeEightyNine/Table.lean)五条路径都已排除，正在合并次数定理。按单代理、串行构建继续，最终目标是 `J2.JC₂ 404 K`。

## 进度以次数定理为准

[总入口](../J2.lean)导出 [`J2.jc2_le_384`](../J2/Degree384.lean)。对特征零代数闭域，`J2.MinBad.three_hundred_eighty_five_le` 已给出 `385 ≤ Q.totalDegree`。下面的序号从各自路径表的第 1 条算起。角数取自 `cornerCases`，路径数取自 `afterNine`，同一角可以产生多条路径。

| 较大次数区间 | 候选角 | 已排除路径 / 表内路径 | 合并状态 |
| --- | ---: | ---: | --- |
| 378–379 | [38](../J2/ThreeSeventyNine/Cases.lean) | [32 / 32](../J2/ThreeSeventyNine/Table.lean) | 均在 378 次，已并入 [379 次定理](lean-379.md) |
| 380–383 | [12](../J2/ThreeEightyThree/Cases.lean) | [4 / 4](../J2/ThreeEightyThree/Table.lean) | 均在 380 次，已并入 [383 次定理](lean-383.md) |
| 384 | [44](../J2/ThreeEightyFour/Cases.lean) | [30 / 30](../J2/ThreeEightyFour/Table.lean) | 已并入 [384 次定理](lean-384.md) |
| 385–389 | [23](../J2/ThreeEightyNine/Cases.lean) | [5 / 5](../J2/ThreeEightyNine/Table.lean) | 分支已完成，待合并次数定理 |
| 390–391 | [35](../J2/ThreeNinetyOne/Cases.lean) | [0 / 15](../J2/ThreeNinetyOne/Table.lean) | 表已核验，路径待排除 |
| 392–395 | [15](../J2/ThreeNinetyFive/Cases.lean) | [0 / 12](../J2/ThreeNinetyFive/Table.lean) | 表已核验，路径待排除 |
| 396–398 | [54](../J2/ThreeNinetyEight/Cases.lean) | [1 / 52](../J2/ThreeNinetyEight/Table.lean) | [已排除第 37 条](../J2/ThreeNinetyEight/Index.lean) |
| 399 | [18](../J2/ThreeNinetyNine/Cases.lean) | [0 / 5](../J2/ThreeNinetyNine/Table.lean) | 表已核验，路径待排除 |
| 400 | [52](../J2/FourHundred/Cases.lean) | [2 / 35](../J2/FourHundred/Table.lean) | [已排除第 30、32 条](../J2/FourHundred/Index.lean) |
| 401–404 | [0](../J2/FourOhFour/Cases.lean) | [0 / 0](../J2/FourOhFour/Table.lean) | 已证明从 400 次到 404 次的归约 |

**404 次主定理尚未完成。** 385–400 次共 124 条路径，已排除 8 条。396–398 次横坐标 84 的[七个角](../J2/ThreeNinetyEight/FortyTwo.lean)用显式分裂见证核验，其余分段见 [LateCorners](../J2/Sieve/LateCorners.lean)。401–404 次的空表已经由内核核验，[`J2.jc2_404_of_400`](../J2/FourOhFour/Last.lean) 将 404 次目标归约到 400 次。

## 385–389 次的进度

- 第 1 条 (220,385) 已由 [Doubles.track1](../J2/ThreeEightyNine/Doubles.lean) 排除。用 `DoubleTests.roots` 限制根型，`MomentOrder.top_test` 给出三个零矩，`DoubleTests.Roots.exclude` 导出矛盾。已单独通过 `J2.ThreeEightyNine.Doubles` 构建和 `J2.ThreeEightyNine.track1` 公理检查。
- 第 2 条 (275,385) 已通过 `J2.ThreeEightyNine.Moments` 构建。`Gap`、`Forms` 和 `Terminal` 给出 Q³/P⁴ 的局部留数和修正平移后的第 8 格。`Moments.zero_seventh` 证明每处三重根第 7 格读数为零。`Place.incompatible` 已核验模 7 的不可约性及特征 337 的最终矛盾。[Weights](../J2/ThreeEightyNine/Weights.lean) 通过构建。记三重根集为 S，F 为其首一节点多项式。两个零矩已推出 |S|=3，f=F³X，v(z)F′(z)² 和 t(z)z⁵F′(z) 各自为常量。此处 v 为局部留数，t 为终角参数。[Mother](../J2/ThreeEightyNine/Mother.lean) 从微分方程导出 `Triple364.Angle`，归一化后接入 `incompatible`。[Triples](../J2/ThreeEightyNine/Triples.lean) 完成第 2 条。`J2.ThreeEightyNine.Triples` 构建和 `J2.ThreeEightyNine.track2` 公理检查通过。
- 第 3 条 (165,385)，正面有一个七重根和三个单根，终角步长为 2/3。已通过 [SevenSites](../J2/ThreeEightyNine/SevenSites.lean) 和 [SevenContract](../J2/ThreeEightyNine/SevenContract.lean) 构建。素数归约现在保留 `Balance.contract_eq`，用于排除 f=g=1 且辅助多项式为 23 次幂的情形。其余形式由 `Special.classify` 列出。[SevenFourth](../J2/ThreeEightyNine/SevenFourth.lean) 证明特征 23 下的四次系数非零，[SevenUnit.no_gap](../J2/ThreeEightyNine/SevenUnit.lean) 已转回特征零并证明终角 X⁴B/A² 的留数非零。[SevenPoint](../J2/ThreeEightyNine/SevenPoint.lean) 取 Q/P² 的第 0 至 4 矩，居中后起始阶下界为 6、6、7、8、8，第 4 矩的第 8 格非零。若第 1 矩第 6 格非零，三阶主行列式第 20 格非零，反向界 `Minors.ceiling` 在 E=330、F=385、m=60、j=214 与之矛盾。由此第 1 矩第 6 格为零，逐矩应用 `MomentOrder.reverse_ceiling` 到第 4 矩。[SevenMinor](../J2/ThreeEightyNine/SevenMinor.lean) 构建和 `J2.ThreeEightyNine.track3` 公理检查通过。
- 第 4 条 (154,385) 的斜率为 3/5。已推广 `Thirteen.stationary_of_detected`，原十三重根定理保留。[EighteenPoint](../J2/ThreeEightyNine/EighteenPoint.lean) 从反向第 80 格推出正向第 12 格为零，再用三阶变分归约到 `Terminal 2 5 18 5 25` 上 XB/A² 的留数非零。[EighteenJet](../J2/ThreeEightyNine/EighteenJet.lean) 推出两个低次多项式关系，并用 12 个系数方程消元。[EighteenFit](../J2/ThreeEightyNine/EighteenFit.lean) 证明终角平方根第四格非零。[Eighteen](../J2/ThreeEightyNine/Eighteen.lean) 构建和 `J2.ThreeEightyNine.track4` 公理检查通过。
- 下一条为第 5 条 (258,387)。公共指标只剩 13。非零根有两个、三个或四个八重根，分别要处理 16、8、0 个单根。 [EightPair](../J2/ThreeEightyNine/EightPair.lean) 的 `Eights.cases` 和 `Eights.pair` 已构建并核验公理，用八阶主行列式排除了两个八重根。四点见下文。 [EightSlope](../J2/ThreeEightyNine/EightSlope.lean) 和 [EightSplit](../J2/ThreeEightyNine/EightSplit.lean) 处理共同外侧，`Board.normalize` 给出水平界的前提或首次分裂 `Split P p n`。归一非零质量为 p*n，除 n=1 外仅余 p=2、4、5。 [Minors.Short](../J2/Minors/Short.lean) 的 `Table.large_site` 已构建。若其余位置重数均严格小于径向质量一半，一、二阶首项非零要求剩余位置至少有全质量。 [EightLight](../J2/ThreeEightyNine/EightLight.lean) 和 [EightOutside](../J2/ThreeEightyNine/EightOutside.lean) 已过构建。若 q 阶主子式在 3q 次非零，q≤2 强迫 n=1，且 n=1、q≤4、2q+p≤11 时全部份额留在零点。下一步用 `Poles.outer_face_pole` 处理第二分裂取等情形。 [EightTerminal](../J2/ThreeEightyNine/EightTerminal.lean) 已完成该步。由第二分裂的等式和负极点推出 p+1 整除 1，`Board.rectangle` 在 q≤2 的首项条件下给出横向界 (6,9)。尚需处理高阶子式和矩形内的方程。 [Eightfold.Fourteen](../J2/Eightfold/Fourteen.lean) 已核验缩放六次表的常数项 `fourteen`、最高次共振条件 `resonant_degree` 和平移上界 `shift_degree`。常数项对 `U³(A−3t²)` 给出权 14 的方程。
- [EightBox](../J2/ThreeEightyNine/EightBox.lean) 的 `no_box` 与 `Board.outside` 已单独构建并检查公理（仅标准三项）。从缩放方程的 U 次数为奇数且 163 至 167、`deg U + deg (A+3t²) = 252`，推出 `deg(U³(A−3t²)) ≥ 578` 且不能等于 588，与权 14 方程矛盾。已同时排除三、四个八重根的矩形情形。第 5 条只余前两主子式首项均为零的真正分裂。三点时 `Octuple.three_lead` 强迫 n≠1。
- 四点的正面消元，参见 [Quartic.Projection](../J2/ThreeEightyNine/Quartic/Projection.lean)。在特征 61，用倒序四次式的 13/3 幂第 18–20 格为零，首个系数为 0 或 1 的两张表均有内核检查的证书。`at_infinity` 处理 0，`projection` 把 1 时的三个系数化成一元 110 次式及两个回代式。由 [generate387_quartic.py](../tools/certificates/generate387_quartic.py) 生成。 [Quartic.Angles](../J2/ThreeEightyNine/Quartic/Angles.lean) 的 `exclude` 已构建且仅依赖标准三公理。若四个根上 `r² F′(r)³(a r+b)^13` 服从同一首一二次式，一次、二次值的三次余式的非恒定系数成比例。两个二阶子式在投影商上有显式 Bézout 证书，故不可能。证书生成器已复跑，四个输出文件逐字一致。 [Front](../J2/ThreeEightyNine/Quartic/Front.lean) 的 `reverse_front` 已从四次式 F 和首一 17 次式 G 的恒等式 `13 X F′ G − F (G + 3 X G′) = c` 推出倒序四项递推。[Cells](../J2/ThreeEightyNine/Quartic/Cells.lean) 的 `Row.normal`、`Row.exceptional` 核验了两套前 20 项，并导出所需的三个零。这三条已单独编译并核验公理。
- [Quartic.Reduction](../J2/ThreeEightyNine/Quartic/Reduction.lean) 的 `Layout.impossible` 已单独构建并核验公理。特征零下，22 个位置（零点权 −1、四个重点权 13、其余权 −3）有带权母方程时，重点上的 `r² F′(r)³(a r+b)^13` 不可能最多取两个值，其中 a、b 不全零。证明先按系数归一化一次式，再用特征 61 的良约化和数值相等关系。
- [EightFour](../J2/ThreeEightyNine/EightFour.lean) 的 `Eights.four` 已构建并且公理仅标准三项，四个八重根完全排除。用 [Octuple.Moments](../J2/Octuple/Moments.lean) 的 `signals` 和 `leading_sum` 读前两个主子式，得到两个零矩。[Quartic.Weights](../J2/ThreeEightyNine/Quartic/Weights.lean) 的 `moments` 用插值和角标方程得到至多两个值并导出矛盾。第 5 条只剩三个八重根，下一步在 `Board.outside` 后应用 `Octuple.three_lead` 和 `Split.tilt`，按负面的位置数和整数代价缩减分裂。
- 三点分支入口是 [EightThree](../J2/ThreeEightyNine/EightThree.lean) 的 `Eights.Board.three`，已构建并核验公理。`Three P Q R T f J p n` 有 `lead : Lead T 3`、前两个首项为零及 `remaining`。由 [Minors.Short](../J2/Minors/Short.lean) 的 `Table.third_site`，非零位置至少有一个重数不小于径向次数的三分之一，只余 (p,n) 为 (2,3)、(2,4)、(2,5)、(5,2)。[Minors.Capacity](../J2/Minors/Capacity.lean) 证明达到统一下界时每行要占不同的最大重数位置。[EightCapacity](../J2/ThreeEightyNine/EightCapacity.lean) 的 `Three.cases` 排除 (2,5)（只有两处达到 18），已与 `Eights.four` 一起重新核验公理，余 (2,3)、(2,4)、(5,2)。
- [EightMother](../J2/ThreeEightyNine/EightMother.lean) 的 `Three.mother` 把三点的正面归结为首一三次 F、九次 L 和十次 W。`f=F^8*L`，`(13 F′ L − F L′)W − 3 F L W′ = r ≠ 0`。`Mother.squares` 给出三个重根 u 上 `d*W(u)^2 = k_u*F′(u)`，公共 d 非零，`k_u^2−20 k_u+343=0`。[EightPositive](../J2/ThreeEightyNine/EightPositive.lean) 的 `Three.common` 还保留原微元值 v 及 `F′(u)*v=q ≠ 0`。与重用 `Board.values` 的四点分支一同构建并核验公理。尚需接入负端矩的高阶信息。
- [EightHorizontal](../J2/ThreeEightyNine/EightHorizontal.lean) 排除了三组参数的所有后继外边。[EightCentral](../J2/ThreeEightyNine/EightCentral.lean) 的 `Three.vertex` 和 `Three.right_bound` 给出 `P` 的横向次数恰为 `6*n`，`Q` 的上界为 `9*n`。[EightRead](../J2/ThreeEightyNine/EightRead.lean) 的 `Three.support` 已证明任意非零 `entry (T j) (3+r) 65` 都满足 `p*r+2 ≤ j`，使用通用引理 `Residue.Table.exterior_moment`。
- [EightTwentyFour](../J2/ThreeEightyNine/EightTwentyFour.lean) 的 `Three.twenty_four` 处理 (2,4) 的外根重数 24。斜率小于 1 的后继靠负极点整除使子重数均不超过 18，故第 723 行加一个在该点消失的因子后读数为零。`Three.outer_pair` 保留了非零雅可比常数。模块及两条公理检查通过。
- [EightEdge](../J2/ThreeEightyNine/EightEdge.lean) 的 `Three.orbit` 给边界列唯一的大重数轨道。`Three.geometric` 和 [EightMoments](../J2/ThreeEightyNine/EightMoments.lean) 的 `Three.diagonal`、`Three.moment_degree` 给出同一个非零 A，使第 `p*r+2` 个矩恰有次数 `3+r`，首项为 `A^r * entry (T 2) 3 65 ≠ 0`。三组参数均从 r=0 开始。以上各模块增量构建和主要结论公理检查通过。接下来取正端第四、五行的真分式及其在八重根上最高两阶极点的系数。
- [EightNumerator](../J2/ThreeEightyNine/EightNumerator.lean) 把第 i 行系数延拓为多项式上的线性泛函 `row T i`。由 [Cauchy](../J2/Univariate/Cauchy.lean) 的多项式部分运算得到 `numer T F r`，候选分母为 `F^(1+3*r)`。`Three.degrees` 已核验分子次数 `(9-p)*r` 和非零首项，`read_row` 给任意插入多项式的局部读数接口。下一步分别在三个八重根取值。
- [EightScale](../J2/ThreeEightyNine/EightScale.lean) 的 `Three.polar` 已核验三个八重根 z 处的同向式。记 `m=entry (T 2) 3 65 ≠ 0`，`v=numer T F 1`，`w=numer T F 2`。每点有 `v(z)≠0`、`4L(z)v(z)^3=−m^4`、`m w(z)=k v(z)^2`、`48J v(z)^2=13(4−3k)m^7 F′(z)`，`k^2−3k+3=0`。`EightGather` 和 `EightCut` 已对 r≤2 证明 `Three.full_denominator`，任意 `F^(1+3*r)` 的倍数在该行矩上为零。模块与主要结论的公理检查通过。下一步算八重角第一变分，读取两个导数。
- [EightDerivative](../J2/ThreeEightyNine/EightDerivative.lean) 的 `Three.derivatives` 已构建并检查公理。对三个八重根 z 同时有 `5F′Lv′=−(2F″L+3F′L′)v` 和 `2F′Lw′=−(F″L+2F′L′)w`。`Eightfold.First` 由十七次格确定 `15aH=H′`，`H=f/(X−z)^8`。`Eightfold.FirstRead` 把第一行余式换成对应零阶式。下一步把导数条件用于三点消元。
- [EightThin](../J2/ThreeEightyNine/EightThin.lean) 的 `Three.fourth` 已构建并检查公理。二旋 n=4 若非零点重数至多 18，则指标和至多 15 的任意四阶子式第 13 格为零。通用 `Minors.Table.two_rates` 从每个主要位置只能取一次最小阶推出这一下界。下一步取首行 F、首列 F X^j（j≤3）得 `row T 4 (F² X^j)=0`。
- [EightSquare](../J2/ThreeEightyNine/EightSquare.lean) 的 `Three.affine` 已通过构建和公理检查。把四阶子式的首行、首列换为 `F`、`F X^j`，消掉 `j ≤ 3` 的四个平方矩。`p=2,n=4,Thin P` 时第一行分子在 `F²` 下的一次余式与原分子在三点同值、同导。下一步结合 `Three.polar`、`Three.derivatives` 和母方程消元。
- [EightFrames](../J2/ThreeEightyNine/EightFrames.lean) 的 `Three.frames` 已构建并检查公理。`Eightfold.InverseSums` 给出两个倒数和，第一次矩分子的一次余式必非常数，用它平移并缩放使第三点为 1。`Eightfold.Frame` 与 `Coordinate` 把 `Thin P` 的正端归为 `X³−1` 或 `mixed e`（`e²+e+7=0`）。各有九次 `L` 和十次 `W`，时钟为 13，三处 `z³ L(z)=1`，一阶导数也已确定。接下来取 `L,W` 模 `F²` 的余式，时钟在 `F²`、`F³` 两层将给六条线性式。
- [EightThick](../J2/ThreeEightyNine/EightThick.lean) `Three.no_affine` 排除了第一行分子在三个重根的模平方余式为一次以下的情形，因而 `Three.not_thin` 完全排除 `(p,n)=(2,4)` 的 `Thin P` 分支。合并构建和两项公理检查通过。`Eightfold/Clock/` 两套消元在特征零由 `linear_combination` 核验。`tools/certificates/generate387_clocks.py` 用 SymPy 重生成十个文件，另目录比对一致。接下来仍有 `(2,4)` 的零 18、外各 24，`(2,3)` 的零 30、外各 18，`(5,2)` 的零 6、外各 12。三者均在第 5 条内。
- [EightRay](../J2/ThreeEightyNine/EightRay.lean) 和 [Residue.Sample](../J2/Residue/Sample.lean) 已通过模块构建。`Three.ray` 和 `Three.off_ray` 可在负端同一格读取正端各行的矩。`Three.geometric_of` 可指定轨道参数。接下来处理 `(p,n)=(5,2)`，先在第 1902 格隔离五个外点。
- [FiveChart](../J2/ThreeEightyNine/FiveChart.lean) 等三个模块的 `Three.five`、`Five.initial`、`Five.depth` 已证明零点重数 6，五个外点各 12。选取 `selector z` 隔离每个外点后，可依次剪切两次至 `Y=z+cT+dT²+T³Y`。`Five.short_zero` 判定 1905 格之前的零矩。构建和公理检查通过。下一步由 1902–1904 三个零矩在各外点推出三阶整除。
- [FivePower](../J2/ThreeEightyNine/FivePower.lean) 及其三个前置文件的构建、公理检查通过。`Five.choose` 用前五个矩构造首一二次 M，使 H=FM 满足 `Balanced T A H`。`Five.third_order` 证明五个外点的各个剪切图上 `mark A H` 被 T³ 整除，`Five.power` 读取其幂的矩差。下一步处理中心重数 6 的点并汇总零矩。
- [FiveReverse](../J2/ThreeEightyNine/FiveReverse.lean) 及 `FiveSix`、`FiveParity` 已通过构建和公理检查。反转横轴后，六重点在斜率 1 之前的分裂与重数偶性和整除式矛盾。`Five.central` 给出一个平移量 z 使中心在 `Y=zT+T⁶Y` 下有六阶界。现在可连同五个外点一起读取高次幂矩。
- [FiveTests](../J2/ThreeEightyNine/FiveTests.lean) 的 `Five.tests` 已构建并检查公理。存在中心 z 和首一二次 M，H=FM。对 r≤2、k≤3+r、j+2k<2+5r、k≤j+r，`difference T A H k (3+r) ((X-C z)^j) = 0`。含 r=2、k=4、j=2,3 这两条较强条件。下一步将这些等式化为正端分子系数约束，同 `Three.polar`、`Three.derivatives` 联立。
- [FiveQuadratic](../J2/ThreeEightyNine/FiveQuadratic.lean) 及相关文件的 `Five.relations` 已通过构建和公理检查。记 m 为种子、v,w 为 `numer T F 1,2`，则 `m w−v²` 次数至多 2，且有首一三次 D 及 z 使 `D v−A m (X−z)F²` 次数至多 1。下一步联立三个根上的值与导数，先用同标的两个点归一化。
- [FiveQuadratic](../J2/ThreeEightyNine/FiveQuadratic.lean) 的后续消元推导已写到[五旋笔记](lean-387-five.md)。独立模块 [Partial](../J2/Eightfold/Partial.lean)、[Point](../J2/Eightfold/Point.lean)、[Products](../J2/Eightfold/Products.lean) 构建通过，给出了三点插值、`Point.slope` 和 `LowProduct.mass`、`LowProduct.equation`。下一步连接 `Three.polar` 与 `Three.derivatives`，再归一化并核验四行消元。
- [FivePencil](../J2/ThreeEightyNine/FivePencil.lean) 的 `Five.pencil` 已从 `Five.relations`、`Three.polar` 和 `Three.derivatives` 得到 `Eightfold.Pencil`，模块及公理检查通过。后续可单独证明 `Pencil` 不可满足。
- [FivePencil](../J2/ThreeEightyNine/FivePencil.lean) 的消元前置模块 [Place](../J2/Eightfold/Place.lean)、[Ordinates](../J2/Eightfold/Ordinates.lean)、[Secant](../J2/Eightfold/Secant.lean)、[FourRows](../J2/Eightfold/FourRows.lean) 均已单独构建。`Pencil.coordinate`、`coords`、`compatibility`、`rows` 给出笔记中的两种标签、相容条件和四行系统。下一步可在 `Check.Exact.Form` 中核验四行线性组合。
- [FiveEnd](../J2/ThreeEightyNine/FiveEnd.lean) 的 `Three.no_orbit_five` 已构建并通过三公理检查。用 [四列证书](../J2/Eightfold/Elimination/Final.lean) 排除 `(5,2)`，详见[五旋笔记](lean-387-five.md)。第 5 条还剩 `(2,4)` 非 `Thin` 和 `(2,3)`，先处理 `(2,4)` 的中央十八及两外各二十四。
- [EightSixth](../J2/ThreeEightyNine/EightSixth.lean) 的 `Three.sixth` 已构建和核验三公理，所有三点情形都有 `row T 5 (F^6) ≠ 0`。[二旋笔记](lean-387-twin.md) 保存 `(2,4)` 的新路线，利用六个一次零矩迫 `p=0`，再立方取二次格，统一处理所有标签。尚需形式化负端权的深度和消元。
- [TwoErase](../J2/ThreeEightyNine/TwoErase.lean) 的 `Three.erase` 与 `Three.cube_test` 已通过构建和公理检查。给定六个一次零矩可迫使二次因子的修正量为零，首项为 F² 的立方二次格不能消失。尚需在 (2,4) 用负端深度证明这些零矩。
- [TwoDepth](../J2/ThreeEightyNine/TwoDepth.lean) 的 `Twin.depth` 已用局部种子排除 24 重外点的早分裂，得移心后深度至少 3/2。`Twin.middle` 给 `(2,4)` 的中心 `Y=bτ+O(τ³)`，二阶共移由奇偶性消掉。`Twin.depth₃` 给 `(2,3)` 外点深度 3。三个定理均通过构建和三公理检查。下一步用 `pack 3 F - A*(y - b*x)` 消外点的一阶项。
- [TwoSeed](../J2/ThreeEightyNine/TwoSeed.lean) 的 `Twin.initial` 在两个外点各自读到第 723 格非零，`Three.twin` 同时涵盖 `(2,3)` 和 `(2,4)`。`Twin.region` 继承步 6，`Region.translate` 和 `Region.beyond` 从整格界得到 24 重外点的共移和 3/2 深度界，前提是先排除 1/2 分裂。上述入口已构建并核验标准公理，接着从非零读数排除 1/2。
- [TwoJet](../J2/ThreeEightyNine/TwoJet.lean) 的 `Jet.probe`、`Jet.beside` 和 `Jet.cube` 已构建并核验三公理。用 `Jet K d G a b c` 表示 G 的前三个同奇偶齐次分量，分别读 721+d、719+d、717+d。下一步在深度 3/2 区分两外点是否分裂。
- [TwoMark](../J2/ThreeEightyNine/TwoMark.lean) 的 `Region.unsplit`、`Region.marked`、`Region.exhaust` 已通过构建和公理检查。深度 3/2 不分裂则能到 2，真分裂则有一个 12 重子点达到等号，剪切到子坐标深度 3。若它非零，其余只可能是相反点，若它为零，其余各 6 重。已备好局部读数的反射和提取公因子引理，下一步统一三类估值。
- [TwoCharts](../J2/ThreeEightyNine/TwoCharts.lean) 的 `Twin.charts`、`Twin.vanish` 及其依赖已构建并核验三公理。中心需 `x^(i+1-723)`，外侧需 `Arc.Clear`。任取 `z²=A`，`Twin.site_initial` 也给该点重数。下一步在 723+r 格用 `Z+z` 选择外点，比较 `x^r Z²`，再提升三次及五次权。
- [TwoCompare](../J2/ThreeEightyNine/TwoCompare.lean) 的 `Twin.compare_term` 已构建并核验三公理。若 G 和 `line2 b*G` 的 723+r 格都为零，中心及两外达到所需阶数，则各外点 2r 次首项系数为零。`Term i k` 约定余项阶至少 i+k，`Arc.gap` 在零子点是 2，非零子点是 1。下一步对三次权、修正平方及五次权分别应用。
- [TwoExpand](../J2/ThreeEightyNine/TwoExpand.lean) 的 `Twin.calibrate` 已构建和检查公理。由 724 格得每个外点 `m.drift (a z) = 0`，即 `2*(c-b)+B=0`，`Forms.third_H` 与 `third_q` 给三次首项。`Forms.square t` 使用 t=KA，读 726 格时取 t=μ₁(F²Z)/m。
- [TwoActive](../J2/ThreeEightyNine/TwoActive.lean) 的 `Twin.active` 及依赖均已通过构建和公理检查。726 格比较得 `(z*(2*z*w))²=t*z`。若 `t=0`，由 `q²,Zq²,Hq²,ZHq²` 的一次格排除。因此 t 非零，两个外点都有成对非零的 12 重子点。下一步证明 `Forms.Q₅ p t` 从七阶升到九阶。
- [TwoLift](../J2/ThreeEightyNine/TwoLift.lean) 的 `Twin.tune`、`Twin.ninth` 已构建和核验公理。选 p 使 `row T 4 (Z*(F*(m.quad p*F))) = 0`。五次权在两个外点均达到九阶，先比 728 再比 727。下一步用 `Gains.read` 对六个一次格应用 `Three.erase`，最后取修正平方的立方。
- [TwoFour](../J2/ThreeEightyNine/TwoFour.lean) 的 `Three.no_two_four` 已排除 (2,4)，单模块构建和三公理检查通过。[二旋笔记](lean-387-twin.md) 已链接实现。387 第 5 条只剩 (2,3)，原点 30 重，两外各 18 重。从 `Twin.depth₃`、`Twin.site_initial`、`Jet.probe`、`Three.sixth` 继续。
- [TwoRoute](../J2/ThreeEightyNine/TwoRoute.lean) 在中央 30 重根上证明连续两张正高度的面都有 6 的重数整除约束，已单独构建。后续估值及矩测试见[中央笔记](lean-387-center.md)。
- [TwoCentral](../J2/ThreeEightyNine/TwoCentral.lean) 的 `Twin.central_zero` 已排除所有满足二次式覆盖条件的中央贡献，`Twin.cover` 已构造所需首一二次式。四组早分裂由 `Central.impossible` 排除。分支构建与两个定理的三公理检查通过，下一步处理 ±z 及正端矩。
- [TwoRemainder](../J2/ThreeEightyNine/TwoRemainder.lean) 的 `Three.short_jet` 和 `Three.shifted` 已通过分支与三公理检查。(2,3) 现在归结到一个线性分母下的二次余式，详见[中央笔记](lean-387-center.md)。尚需用母方程消元。
- [三点消元](lean-387-jet.md) 已找到特征 1789 的三种角型及两个例外的完整组合，搜索脚本从头复跑并在未缩放矩阵回代通过。尚未计入 Lean 排除。下一步实现一元打包系数的稀疏验证器，核验插值等式、消元组合并接上良约化。
- [三点消元](lean-387-jet.md) 所用 [Wide](../J2/Check/Wide/Poly.lean) 验证器已通过构建及核心引理的三公理检查。使用 192 位一元系数、稀疏单项式和混项归约。临时文件中 m=193 的完整组合已通过内核，接下来封装三组特征 1789 证明。
- [三点消元](lean-387-jet.md) 的[标准形](../J2/ThreeEightyNine/Jet/Data.lean)已通过分支和三公理检查。`Input.lift` 确定 L 模 F²，`determine` 连除四次得到 W 的唯一性，`Input.coefficients` 给出证书所需的零系数。下一步将 `Wide` 连接到 `Reads` 和 `clockOp`。
- [三点消元](lean-387-jet.md) 的通用[证书接口](../J2/ThreeEightyNine/Jet/Eliminate.lean)及其依赖已通过分支构建。`Block.vanish` 由标准形和核验成功的插值表给出十条零方程，同角例外由 `exclude_extra` 接受一份合并的多项式恒等式。三份具体表另行核验。
- [三点消元](lean-387-jet.md) 中两种混角 `Case193.impossible`、`Case241.impossible` 的正式证明已通过构建。同角例外合并后改为逐段核验，`Partial` 已构建，尚需完整核验 `Case724`。
- [三点消元](lean-387-jet.md) 最后一份 `Case724` 六段核验已通过，三种 `Case*.impossible` 都只依赖标准三公理。`Packet` 已构建，用 xᵢ = dᵢ / fᵢ 作齐次坐标。下一步在剩余域统一仿射归一，随后接良约化和 `ShortJet`。
- [三点消元](lean-387-jet.md) 已合并到任意特征 1789 域的 `Jet.Source.impossible`，分支及标准三公理检查通过。`Packet.affine` 同时变换 xᵢ 和 Yᵢ。下一步用 `Signed.good` 得到带良约化的配置，归一 x₀=1，由三次式和母方程证明其余坐标为单位并约化。
- [三点消元](lean-387-jet.md) 已完成特征零桥梁 `Jet.Layout.impossible`，在二十二点配置上用 1789 处的良约化，分支构建和标准三公理检查通过。尚需从 `Three.short_jet` 推出三条交叉乘积，再由 `Three.polar` 与 `Three.derivatives` 得到 `Packet` 的其余条件。
- [三点消元](lean-387-jet.md) 已由 `Jet.offsets` 和 `Jet.assemble` 给出全部齐次条件，`Three.mother_sites` 保留良约化所需的二十二点。`Three.no_two_three` 和 [`track5`](../J2/ThreeEightyNine/Eights.lean) 已通过分支构建与标准三公理检查，387 次第 5 条完整排除。
  - [Layers](../J2/Eightfold/Layers.lean) `Frame.scaled` 已通过构建。由第一阶读数确定 `L,W` 模 `F²` 的余式，扣去后余因子 `A,B` 真次数分别是 3、4，满足 `linearPart + F² * quadraticPart = 0`。允许两个独立非零常数放大余式，便于整系数验算。
- [Eightfold.Tangent](../J2/Eightfold/Tangent.lean) 由 `integral_variation` 直接得到八重角第一变分 `U=a(2X²A′−2XA)`，`V=a(2X²B′−3XB)+bA`。配套的 [AtIndex.read_tangent](../J2/Residue/ReadTangent.lean) 从一阶余式读出扣除坐标变换后的零阶余式。两结论已构建并检查公理，下一步代入三点变分。

## 384 次的合并结果

[30 条路径的证明导读](lean-384.md)列出了各个入口。第 7 条用两个四十重水平推出临界点，第 25 条的[十五张图](lean-atlas384.md)全部排除，第 27 条利用半步终角的两次变分。第 21–23 条使用 [High384.End](../J2/High384/End.lean)。

## 复核范围和命令

已通过 `J2.Degree384`、`J2` 构建、384 次独立题面和 1,369 条 `#print axioms` 检查，公理依赖限于 `propext`、`Classical.choice`、`Quot.sound` 或其子集。新会话在仓库根目录使用[受限构建命令](lean-memory.md)，按下列顺序串行复核。

```sh
python3 tools/lean_memory.py --wait lake build J2.ThreeEightyFour.Table J2.ThreeEightyFour.Atlas J2.ThreeEightyFour.Half J2.ThreeEightyFour.Triad J2.High384.End
python3 tools/lean_memory.py --wait lake build J2.Degree384 J2
python3 tools/lean_memory.py --wait lean -DautoImplicit=false Checks/Degree384.lean
python3 tools/lean_memory.py --wait lean -DautoImplicit=false Checks/Axioms.lean
```
