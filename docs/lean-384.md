# 384 次的分支证明

[路径表](../J2/ThreeEightyFour/Table.lean)以 `Sieve.to384` 核验 `afterNine 384 384` 的 30 行。以下行号从 1 开始。已逐条验证 23 行，余 7 行，尚未合并次数定理。

| 行号 | 次数对 | 排除证明 |
| --- | --- | --- |
| 1 | (288,384) | [First](../J2/ThreeEightyFour/First.lean)。两处非零四重根与原点的三个零矩矛盾，见下文。 |
| 2 | (288,384) | [Second](../J2/ThreeEightyFour/Second.lean)。把原点四重根的重数也用于八重根分裂，外层第 28 格和内层第 10 格的比较给出矛盾。 |
| 3 | (288,384) | [Third](../J2/ThreeEightyFour/Third.lean)。三处非零四重根在两道留数中各自等值，与原点的四重根比较得矛盾。 |
| 4 | (160,384) | [Fourth](../J2/ThreeEightyFour/Fourth.lean)。[五重根计算](../J2/ThreeEightyFour/Five.lean)表明第 57 格非零。斜率降至 1 后，对分母平方取一次权，第 19 格为零，与末角一次系数非零矛盾。 |
| 5 | (288,384) | [Fifth](../J2/ThreeEightyFour/Fifth.lean)。斜率 7 处的公共指标是 208。将外侧斜率降至 2，比较两处八重根的第 37 格与一次权。[原点](../J2/ThreeEightyFour/AtSix.lean)降到 128 次证明中的六重根第 10 格，非零。 |
| 6 | (256,384) | [Sixth](../J2/ThreeEightyFour/Sixth.lean)。方向 $(19,4)$ 到 $(4,1)$ 的间距为 3。以原点七重根的末角确定公共指标 170，外侧四重根没有相容的分裂。 |
| 8、10、13 | (288,384) | [Eleven](../J2/ThreeEightyFour/Eleven.lean)。十一重根以外均为单根。中间边分别有方向 $(10,3),(7,2),(4,1)$，传递三阶极点后，水平比恰为 3。平移给出梯形支撑，三次权的第四格为零，与十一重角矛盾。 |
| 9 | (288,384) | [Ninth](../J2/ThreeEightyFour/Ninth.lean)。在斜率 9 的中间边将第 70 格降至第 5 格，应用 [224 次的三重根比较](../J2/TwoTwentyFour/Eighth.lean)。 |
| 12 | (256,384) | [Eight](../J2/ThreeEightyFour/Eight.lean)。两处水平重心的质量都是 56。重选重心只能回到同一分支，分别应用八重根的第九格，合并极点界。 |
| 14 | (288,384) | [Eleven](../J2/ThreeEightyFour/Eleven.lean)。在十八重根和二重根上检查两层共同指标，候选列表为空。 |
| 15 | (288,384) | [Twenty](../J2/ThreeEightyFour/Twenty.lean)。二十重根在 $1/2$ 处分裂，两个轻水平根仍允许用 `ThreeSixty.controlled`。逐阶证明第 13 格及以前各点的矩都为零，再读第 14 格二次权。经双覆盖降到 [TripleTwenty](../J2/TripleTwenty/Read.lean) 的第 5 格零次权和二次权。 |
| 16 | (288,384) | [Double](../J2/ThreeEightyFour/Double.lean)。一个十一重根时用 `ElevenLink.frame_direct`。两个时平移并伸缩到 0 和 1，复用 [372 次的局部比较](../J2/Eleven372/End.lean) 得到第三格非零。水平平移给出横向次数界 9、12，`Moment.Box.cutoff` 把零至六次权的第四格全部截掉。两点上以 $Y^3(Y-1)^3$ 为权的值相反，与特征 19 的比较矛盾。 |
| 18 | (288,384) | [Eighteen](../J2/ThreeEightyFour/Eighteen.lean)。双值等号情形给出五或六个三重根。分别由母钟分解和十四阶消元排除。 |
| 19 | (256,384) | [Nineteen](../J2/ThreeEightyFour/Nineteen.lean)。[SideRead](../J2/ThreeEightyFour/SideRead.lean) 读出前三行权的平移量 58、60、62，[SideDet](../J2/ThreeEightyFour/SideDet.lean) 把二阶主子式第 17 格的非零性传到第 137 格，违反 [侧边界](../J2/RationalMinors/Side.lean)。 |
| 21–23 | (256,384) | [High384](../J2/High384/End.lean)。额外水平根上第二个主子式无极点。第 22、23 条的水平重数列分别为 `[88,4,4]` 和 `[88,8]`，对应同一个 `Routed` 命题。 |
| 24 | (256,384) | [TwentyFour](../J2/ThreeEightyFour/TwentyFour.lean)。公共指标使斜率降为 1。第 35 格一次权降至二十重根 $3/2$ 分裂的第 4 格。[Twins](../J2/ThreeEightyFour/Twins.lean) 证明六处单根没有贡献，两处七重根贡献相同且非零。 |
| 26 | (256,384) | [TwentySix](../J2/ThreeEightyFour/TwentySix.lean)。指标 80，五个四重根处均分出斜率 $23/3$ 的三旋单根。公共行乘四次根误差的立方，与母钟插值矛盾。 |
| 28 | (256,384) | [TwentySix](../J2/ThreeEightyFour/TwentySix.lean)。指标 40，四重根处斜率 $11/3$。与第 26 条共用 [ThirdOrbit](../J2/ThreeEightyFour/ThirdOrbit.lean)、[ThirdLift](../J2/ThreeEightyFour/ThirdLift.lean) 和 [SeventhClock](../J2/ThreeEightyFour/SeventhClock.lean)。 |
| 29 | (256,384) | [TwentyNine](../J2/ThreeEightyFour/TwentyNine.lean)。公共指标只有 8，除八重根外只有四个双根。四次根首个误差行在各轻根处至少三重，合计次数后在重根处至少十二重，故可提升至 $x^{14}$。斜率 $13/7$ 处的第九项与此矛盾。 |

第 26、28 条共用 $m=8,4$ 的 [clock_conflict](../J2/ThreeEightyFour/SeventhClock.lean) 及 [三分支源方程](../J2/ThreeEightyFour/ThirdSource.lean)。令 $f=g^2$ 为首一 $4m$ 次列，$V$ 为指标 $10m$ 的公共行，$R$ 为四次根提升的第 $3m-1$ 行误差。$D=VR^3$ 次数至多 $29m+3$，在双根处至少十六重。通过四重根处的 $(3m-1)/3$ 分面用 [Third.response](../J2/ThreeEightyFour/ThirdOrbit.lean) 证明 $D$ 的 29 次局部系数等于 $-32J/3$ 乘 $f$ 的四次局部系数的七次方，由此 $g^{15}$ 整除 $D+128J S f^7$，与双根处阶数冲突。

第 18 条的 [TripleColumn.input](../J2/ThreeEightyFour/TripleColumn.lean) 已由四个零矩归约到两种情形。令 $A$ 为三重根的首一位置多项式，次数 $n$ 只能为 5 或 6，轻根多项式 $H$ 的次数为 $20-3n$。插值分子 $T$ 非零且次数小于 $n-4$。`Model` 给出角的二次关系与原母钟，`Mother.primitive` 给出额外的原函数关系。[TripleVariation](../J2/ThreeEightyFour/TripleVariation.lean) 的 `Face.flat` 已核验。一次整体修正使 $x^5∣Q^3-P^4$ 后，末角第一变分两项都为零。[TripleCorrection.corrected](../J2/ThreeEightyFour/TripleCorrection.lean) 已在原点为单根时用 $Q-\lambda x^4P$ 实现整体修正，保留 `Poles.Data`。[TripleFlat.terminal](../J2/ThreeEightyFour/TripleFlat.lean) 已将 `Face.flat` 接到三重根。[TripleSquare](../J2/ThreeEightyFour/TripleSquare.lean) 的 `Terminal.early` 消掉平方商第 0 至 9 格，`Terminal.tenth` 将在节点处取零的权归约到导数与末角二阶系数的乘积。[TripleShade](../J2/ThreeEightyFour/TripleShade.lean) 已核验二阶系数 $tv^2$，其中 $3t^2-6t+1=0$，$J=-10tu^2v^5$，$u$ 为三重根处的首系数，$v$ 为一次商的第 5 格。[TripleDoubleMoments.derivative_moments](../J2/ThreeEightyFour/TripleDoubleMoments.lean) 已证明次数至多 8、在全部三重根处消失的首一权给出第 10 格的导数零矩。[TripleUniform.uniform](../J2/ThreeEightyFour/TripleUniform.lean) 已用三个导数零矩和最初四个零矩证明所有角值相同。`TripleColumn.locate` 现在保留节点分解和插值等式。[TripleSystem.system](../J2/ThreeEightyFour/TripleSystem.lean) 给出 $HT^5=\alpha L+A R$，其中 $T$ 首一，$\alpha\ne0$，$\deg T,\deg R\le n-5$。`Mother.gap` 独立给出 $A^5-HL^4$ 非零且次数为 $5n-14$。[TripleFive.System.five](../J2/ThreeEightyFour/TripleFive.lean) 已排除五节点。常数余式使母钟分解，从而四次的导数 $A'$ 整除非零常数。六节点的 [TripleDirection](../J2/ThreeEightyFour/TripleDirection.lean) 和 [TripleContact](../J2/ThreeEightyFour/TripleContact.lean) 已核验。令 $r=A/L$、$w=rT$，则 $w^5-\alpha-rR=T^5(A^5-HL^4)/L^5$ 与 $r^6A-r^2H$ 在无穷远至少消失 14 阶。用一次式和非零常数作齐次基，把 $A,H$ 展成六次和二次二元齐次式，归约为 14 个系数等式。[TripleCertificate](../J2/ThreeEightyFour/TripleCertificate.lean) 由 [生成器](../tools/certificates/generate384_triple.py) 写出两份分离泛函，Lean 逐列验证。$T=1$ 时以 $w$ 作参数，$T$ 一次时以 $w-1$ 作参数，两种情形都迫使六次式的非零首系数为零，见 [TripleSix](../J2/ThreeEightyFour/TripleSix.lean)。

另有独立引理 [Light.regular](../J2/ThreeEightyFour/Light.lean)，用 [Fraction.regular_below_ratio](../J2/RationalMoment/BelowRatio.lean) 证明第 16 条零至六次权在水平轻点正规。上述排除直接用横向次数界，未依赖这一引理。

尚余第 7、11、17、20、25、27、30 条。

第 3 条的 [Cycle.input](../J2/ThreeEightyFour/Cycle.lean) 已核验。从方向 $(17,3)$ 到 $(4,1)$ 的间距为 5。推广 `Index.ramified_four` 后得到公共指标 200，用 `Exterior.lower_rows` 将外侧斜率从 20 降到 2，并保留模 3 的格点条件。四处子分裂都在斜率 5 处，末角与 [FourClusters.Site](../J2/FourClusters/Site.lean) 相同。第 40、165 格降至末角的第 15、60 格。[Wheel.traces_mod](../J2/FourClusters/Orbit.lean) 给出原点两项的值分别为同轨非零根的 $-3$ 倍，代入 `TwinLaw` 与 `FourClusters.conflict` 矛盾。

第 1、2 条共用 [Origin.input](../J2/ThreeEightyFour/Origin.lean)。中间边的公共指标为 150，原方程和[修正公共行](../J2/CommonRow/Exterior.lean)给出外侧重数同时是 9、12 的倍数。用 [Exterior.lower](../J2/CommonRow/Lower.lean) 逐次平移将外侧斜率从 10 降到 2，保留原点在第 30、125 格的 `TwinLaw`。第 1 条的[四重根局部比较](../J2/ThreeEightyFour/Quartet.lean)已通过，公共指标只允许三种整数分裂。[Triangle](../J2/ThreeEightyFour/Triangle.lean) 从 `Clock 8 24` 得出非零根满足 $a^2-ab+b^2=0$。第 30 格的零次权和一次权使三处首幅的立方相同。由第 125 格的零次权，三个反向幅的平方必须两两不同，却都满足同一个二次式。

第 2 条在深度 2 的八次式上已有[三重根角方程](../J2/ThreeEightyFour/Angle.lean)。[Ratio](../J2/ThreeEightyFour/Ratio.lean) 从第 7–9 格消去辅助系数，得到第 10 格首幅与雅可比常数的关系 `Half.triple`。[Numbers](../J2/ThreeEightyFour/Numbers.lean) 验证该比值只能取一个二次式或一个五次式的根，并证明任意两根 $j,k$ 都不满足 $j^2+98jk+k^2=0$。[Pair](../J2/ThreeEightyFour/Pair.lean) 用四个矩证明两处首幅相消会导致此式。[Half.impossible](../J2/ThreeEightyFour/Octave.lean) 已证明，八次式只有单根和三重根且两者都有时，第 10 格不为零。[SplitEight](../J2/ThreeEightyFour/SplitEight.lean) 用 `parent_of_order` 把原点的重数 4 带到八重根处，排除斜率 $1/2$，其余六种分裂都在斜率 2 处。此时第 28 格降为第 10 格，故八重根的贡献不为零。四重根处第 28 格降为第 3 格，单根由权重界排除，三重根由下一次分裂排除。两点的贡献不能相消，与 `above_level` 矛盾。

```sh
python3 tools/lean_memory.py --wait lake build J2.ThreeEightyFour.First J2.ThreeEightyFour.Eleven J2.ThreeEightyFour.Eight J2.ThreeEightyFour.Twenty J2.ThreeEightyFour.Double J2.ThreeEightyFour.Light J2.ThreeEightyFour.Second J2.ThreeEightyFour.Third J2.ThreeEightyFour.TripleColumn J2.ThreeEightyFour.Fourth J2.ThreeEightyFour.Fifth J2.ThreeEightyFour.Sixth J2.ThreeEightyFour.Ninth J2.ThreeEightyFour.Nineteen J2.ThreeEightyFour.TwentyFour J2.ThreeEightyFour.Eighteen J2.ThreeEightyFour.TwentyNine J2.ThreeEightyFour.TwentySix J2.High384.End
```
