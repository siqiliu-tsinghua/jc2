# 384 次的分支证明

[路径表](../J2/ThreeEightyFour/Table.lean)以 `Sieve.to384` 核验 `afterNine 384 384` 的 30 行。以下行号从 1 开始。全部 30 行已并入 [J2.jc2_le_384](../J2/Degree384.lean)。[独立题面](../Checks/Degree384.lean)和公理依赖检查通过。

| 行号 | 次数对 | 排除证明 |
| --- | --- | --- |
| 1 | (288,384) | [First](../J2/ThreeEightyFour/First.lean)。两处非零四重根与原点的三个零矩矛盾，见下文。 |
| 2 | (288,384) | [Second](../J2/ThreeEightyFour/Second.lean)。把原点四重根的重数也用于八重根分裂，外层第 28 格和内层第 10 格的比较给出矛盾。 |
| 3 | (288,384) | [Third](../J2/ThreeEightyFour/Third.lean)。三处非零四重根在两道留数中各自等值，与原点的四重根比较得矛盾。 |
| 4 | (160,384) | [Fourth](../J2/ThreeEightyFour/Fourth.lean)。[五重根计算](../J2/ThreeEightyFour/Five.lean)表明第 57 格非零。斜率降至 1 后，对分母平方取一次权，第 19 格为零，与末角一次系数非零矛盾。 |
| 5 | (288,384) | [Fifth](../J2/ThreeEightyFour/Fifth.lean)。斜率 7 处的公共指标是 208。将外侧斜率降至 2，比较两处八重根的第 37 格与一次权。[原点](../J2/ThreeEightyFour/AtSix.lean)降到 128 次证明中的六重根第 10 格，非零。 |
| 6 | (256,384) | [Sixth](../J2/ThreeEightyFour/Sixth.lean)。方向 $(19,4)$ 到 $(4,1)$ 的间距为 3。以原点七重根的末角确定公共指标 170，外侧四重根没有相容的分裂。 |
| 7 | (288,384) | [Triad](../J2/ThreeEightyFour/Triad.lean)。用共同三次坐标递归分解小输出，从两处次行确定系数比例，再构造小输出的临界点。见下文。 |
| 8、10、13 | (288,384) | [Eleven](../J2/ThreeEightyFour/Eleven.lean)。十一重根以外均为单根。中间边分别有方向 $(10,3),(7,2),(4,1)$，传递三阶极点后，水平比恰为 3。平移给出梯形支撑，三次权的第四格为零，与十一重角矛盾。 |
| 9 | (288,384) | [Ninth](../J2/ThreeEightyFour/Ninth.lean)。在斜率 9 的中间边将第 70 格降至第 5 格，应用 [224 次的三重根比较](../J2/TwoTwentyFour/Eighth.lean)。 |
| 11 | (320,384) | [Quintic](../J2/ThreeEightyFour/Quintic.lean)。单五重根首行的三倍次支撑和前九行的五组线性方程。 |
| 12 | (256,384) | [Eight](../J2/ThreeEightyFour/Eight.lean)。两处水平重心的质量都是 56。重选重心只能回到同一分支，分别应用八重根的第九格，合并极点界。 |
| 14 | (288,384) | [Eleven](../J2/ThreeEightyFour/Eleven.lean)。在十八重根和二重根上检查两层共同指标，候选列表为空。 |
| 15 | (288,384) | [Twenty](../J2/ThreeEightyFour/Twenty.lean)。二十重根在 $1/2$ 处分裂，两个轻水平根仍允许用 `ThreeSixty.controlled`。逐阶证明第 13 格及以前各点的矩都为零，再读第 14 格二次权。经双覆盖降到 [TripleTwenty](../J2/TripleTwenty/Read.lean) 的第 5 格零次权和二次权。 |
| 16 | (288,384) | [Double](../J2/ThreeEightyFour/Double.lean)。一个十一重根时用 `ElevenLink.frame_direct`。两个时平移并伸缩到 0 和 1，复用 [372 次的局部比较](../J2/Eleven372/End.lean) 得到第三格非零。水平平移给出横向次数界 9、12，`Moment.Box.cutoff` 把零至六次权的第四格全部截掉。两点上以 $Y^3(Y-1)^3$ 为权的值相反，与特征 19 的比较矛盾。 |
| 17 | (288,384) | [Seventeen](../J2/ThreeEightyFour/Seventeen.lean)。十八重根先分裂为四个外侧三重根和原点六重根，再在外侧终角用第四行变分排除。 |
| 18 | (288,384) | [Eighteen](../J2/ThreeEightyFour/Eighteen.lean)。双值等号情形给出五或六个三重根。分别由母钟分解和十四阶消元排除。 |
| 19 | (256,384) | [Nineteen](../J2/ThreeEightyFour/Nineteen.lean)。[SideRead](../J2/ThreeEightyFour/SideRead.lean) 读出前三行权的平移量 58、60、62，[SideDet](../J2/ThreeEightyFour/SideDet.lean) 把二阶主子式第 17 格的非零性传到第 137 格，违反 [侧边界](../J2/RationalMinors/Side.lean)。 |
| 20 | (288,384) | [FourOrbitEnd](../J2/ThreeEightyFour/FourOrbitEnd.lean)。三处四重共用三次坐标，反向四个轻点给出四组负幂矩，公共行和雅可比变分迫使第十一行的非零源消失。 |
| 21–23 | (256,384) | [High384](../J2/High384/End.lean)。额外水平根上第二个主子式无极点。第 22、23 条的水平重数列分别为 `[88,4,4]` 和 `[88,8]`，对应同一个 `Routed` 命题。 |
| 24 | (256,384) | [TwentyFour](../J2/ThreeEightyFour/TwentyFour.lean)。公共指标使斜率降为 1。第 35 格一次权降至二十重根 $3/2$ 分裂的第 4 格。[Twins](../J2/ThreeEightyFour/Twins.lean) 证明六处单根没有贡献，两处七重根贡献相同且非零。 |
| 25 | (256,384) | [Atlas](../J2/ThreeEightyFour/Atlas.lean)。分为[十五张图](lean-atlas384.md)。最后三图经两次降次与平移，化为八个标量方程，用整系数恒等式排除。 |
| 26 | (256,384) | [TwentySix](../J2/ThreeEightyFour/TwentySix.lean)。指标 80，五个四重根处均分出斜率 $23/3$ 的三旋单根。公共行乘四次根误差的立方，与母钟插值矛盾。 |
| 27 | (256,384) | [Half](../J2/ThreeEightyFour/Half.lean)。二十三重根的两次变分、四个主行列式与模 19 的抽取方程矛盾。 |
| 28 | (256,384) | [TwentySix](../J2/ThreeEightyFour/TwentySix.lean)。指标 40，四重根处斜率 $11/3$。与第 26 条共用 [ThirdOrbit](../J2/ThreeEightyFour/ThirdOrbit.lean)、[ThirdLift](../J2/ThreeEightyFour/ThirdLift.lean) 和 [SeventhClock](../J2/ThreeEightyFour/SeventhClock.lean)。 |
| 29 | (256,384) | [TwentyNine](../J2/ThreeEightyFour/TwentyNine.lean)。公共指标只有 8，除八重根外只有四个双根。四次根首个误差行在各轻根处至少三重，合计次数后在重根处至少十二重，故可提升至 $x^{14}$。斜率 $13/7$ 处的第九项与此矛盾。 |
| 30 | (256,384) | [Thirty](../J2/ThreeEightyFour/Thirty.lean)。指标 72 由四次平移权排除。指标 56 的偶数个三重根由反射与六次因子排除，三个三重根由同一剩余域的五格消元与两个整除式排除。 |

第 20 条已排除。[FourOrbit.input](../J2/ThreeEightyFour/FourOrbit.lean) 由原点单根强制末端斜率 11/3，合并三处四重根，得到有三侧次数界和已知角点的两张表，雅可比是非零常数乘三次坐标的立方。由同一斜率处的真实首项读出非零角点，已在 [FourGrid.pair](../J2/ThreeEightyFour/FourGrid.lean) 核验首一化后的 `E=s^12 M(Y/s^3,s^2)`、`G=s^16 N(Y/s^3,s^2)` 的奇偶格、两侧次数界和精确雅可比源。[FourLight.tail](../J2/ThreeEightyFour/FourLight.lean) 已用 (3,11) 方向首行所有根重数至多 3 和雅可比被 198 次幂整除，证明 `y^j*(G/E)^p` 的负一次系数在 `12p+11(j+1)<3n+32` 时第 n 格为零。对 (p,j)=(1,0),(2,0),(1,2),(2,2) 分别从奇数格 1、3、5、9 起成立。[FourSpectrum.cutoff](../J2/ThreeEightyFour/FourSpectrum.lean) 已在反向公共母的原点单根上用 `Normalized.select_simple`，得到首格恰为 198；转回后 `F 4 E G` 的 (3,11) 加权次数至多 330，其中 `F` 是 `CommonRow.Expansion 3 4`。[FourOdd.swing_pair](../J2/ThreeEightyFour/FourOdd.lean) 已核验首个奇行 `U,V` 满足 `T=12 A V-16 B U=D X^6(kX^3+mX)`，其中 `A=border E,B=border G`，D 是任意非零常数，n<7 时 m=0。由 `B^2 T=4 A(3B^2 V-4A^3 U)-16(B^3-A^4)U` 直接得到次数界。[FourResponse.response](../J2/ThreeEightyFour/FourResponse.lean) 取 `D=d*a^3` 得到 `Response A B U V n r k m w u`，其中 `(28-n)w=-9k`、`(28-n)u=r-7m`。由 [FourDivision.moments](../J2/ThreeEightyFour/FourDivision.lean) 已证 `X^j B^p` 除以 `A^p` 所得商 L 满足 `(4pw-jk)L₀+(4pu+(2-j)m)L₂=0`。[FourParameters.parameters](../J2/ThreeEightyFour/FourParameters.lean) 已从九格雅可比方程刻画首一角为 `fixed p t a b`、`upperForm p t a b`，且 `Config p t a b` 含非零尺度 t 和三条参数关系，无需另开平方根。[FourScalar.scalar](../J2/ThreeEightyFour/FourScalar.lean) 已验证四个商的顶端系数及相应的标量条件。[FourEliminate.extinguish](../J2/ThreeEightyFour/FourEliminate.lean) 从四次方程与三个低次必要式的多项式恒等式排除各个奇行。第 9 行要求平移常数为零，第 11 行要求 3/a 为零，矛盾。

第 26、28 条共用 $m=8,4$ 的 [clock_conflict](../J2/ThreeEightyFour/SeventhClock.lean) 及 [三分支源方程](../J2/ThreeEightyFour/ThirdSource.lean)。令 $f=g^2$ 为首一 $4m$ 次列，$V$ 为指标 $10m$ 的公共行，$R$ 为四次根提升的第 $3m-1$ 行误差。$D=VR^3$ 次数至多 $29m+3$，在双根处至少十六重。通过四重根处的 $(3m-1)/3$ 分面用 [Third.response](../J2/ThreeEightyFour/ThirdOrbit.lean) 证明 $D$ 的 29 次局部系数等于 $-32J/3$ 乘 $f$ 的四次局部系数的七次方，由此 $g^{15}$ 整除 $D+128J S f^7$，与双根处阶数冲突。

第 18 条的 [TripleColumn.input](../J2/ThreeEightyFour/TripleColumn.lean) 已由四个零矩归约到两种情形。令 $A$ 为三重根的首一位置多项式，次数 $n$ 只能为 5 或 6，轻根多项式 $H$ 的次数为 $20-3n$。插值分子 $T$ 非零且次数小于 $n-4$。`Model` 给出角的二次关系与原母钟，`Mother.primitive` 给出额外的原函数关系。[TripleVariation](../J2/ThreeEightyFour/TripleVariation.lean) 的 `Face.flat` 已核验。一次整体修正使 $x^5∣Q^3-P^4$ 后，末角第一变分两项都为零。[TripleCorrection.corrected](../J2/ThreeEightyFour/TripleCorrection.lean) 已在原点为单根时用 $Q-\lambda x^4P$ 实现整体修正，保留 `Poles.Data`。[TripleFlat.terminal](../J2/ThreeEightyFour/TripleFlat.lean) 已将 `Face.flat` 接到三重根。[TripleSquare](../J2/ThreeEightyFour/TripleSquare.lean) 的 `Terminal.early` 消掉平方商第 0 至 9 格，`Terminal.tenth` 将在节点处取零的权归约到导数与末角二阶系数的乘积。[TripleShade](../J2/ThreeEightyFour/TripleShade.lean) 已核验二阶系数 $tv^2$，其中 $3t^2-6t+1=0$，$J=-10tu^2v^5$，$u$ 为三重根处的首系数，$v$ 为一次商的第 5 格。[TripleDoubleMoments.derivative_moments](../J2/ThreeEightyFour/TripleDoubleMoments.lean) 已证明次数至多 8、在全部三重根处消失的首一权给出第 10 格的导数零矩。[TripleUniform.uniform](../J2/ThreeEightyFour/TripleUniform.lean) 已用三个导数零矩和最初四个零矩证明所有角值相同。`TripleColumn.locate` 现在保留节点分解和插值等式。[TripleSystem.system](../J2/ThreeEightyFour/TripleSystem.lean) 给出 $HT^5=\alpha L+A R$，其中 $T$ 首一，$\alpha\ne0$，$\deg T,\deg R\le n-5$。`Mother.gap` 独立给出 $A^5-HL^4$ 非零且次数为 $5n-14$。[TripleFive.System.five](../J2/ThreeEightyFour/TripleFive.lean) 已排除五节点。常数余式使母钟分解，从而四次的导数 $A'$ 整除非零常数。六节点的 [TripleDirection](../J2/ThreeEightyFour/TripleDirection.lean) 和 [TripleContact](../J2/ThreeEightyFour/TripleContact.lean) 已核验。令 $r=A/L$、$w=rT$，则 $w^5-\alpha-rR=T^5(A^5-HL^4)/L^5$ 与 $r^6A-r^2H$ 在无穷远至少消失 14 阶。用一次式和非零常数作齐次基，把 $A,H$ 展成六次和二次二元齐次式，归约为 14 个系数等式。[TripleCertificate](../J2/ThreeEightyFour/TripleCertificate.lean) 由 [生成器](../tools/certificates/generate384_triple.py) 写出两份分离泛函，Lean 逐列验证。$T=1$ 时以 $w$ 作参数，$T$ 一次时以 $w-1$ 作参数，两种情形都迫使六次式的非零首系数为零，见 [TripleSix](../J2/ThreeEightyFour/TripleSix.lean)。

另有独立引理 [Light.regular](../J2/ThreeEightyFour/Light.lean)，用 [Fraction.regular_below_ratio](../J2/RationalMoment/BelowRatio.lean) 证明第 16 条零至六次权在水平轻点正规。上述排除直接用横向次数界，未依赖这一引理。

第 3 条的 [Cycle.input](../J2/ThreeEightyFour/Cycle.lean) 已核验。从方向 $(17,3)$ 到 $(4,1)$ 的间距为 5。推广 `Index.ramified_four` 后得到公共指标 200，用 `Exterior.lower_rows` 将外侧斜率从 20 降到 2，并保留模 3 的格点条件。四处子分裂都在斜率 5 处，末角与 [FourClusters.Site](../J2/FourClusters/Site.lean) 相同。第 40、165 格降至末角的第 15、60 格。[Wheel.traces_mod](../J2/FourClusters/Orbit.lean) 给出原点两项的值分别为同轨非零根的 $-3$ 倍，代入 `TwinLaw` 与 `FourClusters.conflict` 矛盾。

第 1、2 条共用 [Origin.input](../J2/ThreeEightyFour/Origin.lean)。中间边的公共指标为 150，原方程和[修正公共行](../J2/CommonRow/Exterior.lean)给出外侧重数同时是 9、12 的倍数。用 [Exterior.lower](../J2/CommonRow/Lower.lean) 逐次平移将外侧斜率从 10 降到 2，保留原点在第 30、125 格的 `TwinLaw`。第 1 条的[四重根局部比较](../J2/ThreeEightyFour/Quartet.lean)已通过，公共指标只允许三种整数分裂。[Triangle](../J2/ThreeEightyFour/Triangle.lean) 从 `Clock 8 24` 得出非零根满足 $a^2-ab+b^2=0$。第 30 格的零次权和一次权使三处首幅的立方相同。由第 125 格的零次权，三个反向幅的平方必须两两不同，却都满足同一个二次式。

第 2 条在深度 2 的八次式上已有[三重根角方程](../J2/ThreeEightyFour/Angle.lean)。[Ratio](../J2/ThreeEightyFour/Ratio.lean) 从第 7–9 格消去辅助系数，得到第 10 格首幅与雅可比常数的关系 `Half.triple`。[Numbers](../J2/ThreeEightyFour/Numbers.lean) 验证该比值只能取一个二次式或一个五次式的根，并证明任意两根 $j,k$ 都不满足 $j^2+98jk+k^2=0$。[Pair](../J2/ThreeEightyFour/Pair.lean) 用四个矩证明两处首幅相消会导致此式。[Half.impossible](../J2/ThreeEightyFour/Octave.lean) 已证明，八次式只有单根和三重根且两者都有时，第 10 格不为零。[SplitEight](../J2/ThreeEightyFour/SplitEight.lean) 用 `parent_of_order` 把原点的重数 4 带到八重根处，排除斜率 $1/2$，其余六种分裂都在斜率 2 处。此时第 28 格降为第 10 格，故八重根的贡献不为零。四重根处第 28 格降为第 3 格，单根由权重界排除，三重根由下一次分裂排除。两点的贡献不能相消，与 `above_level` 矛盾。

## 第 30 条的十二重根

第 30 条有一个十二重根和两个轻双根，公共指标只可能为 56 或 72。[CommonRow.Quartic](../J2/CommonRow/Quartic.lean) 已证缩放后公共行次数为 3 或 5 时，六次式除以四次式的余式必有三次项。[LightSixteen](../J2/ThreeEightyFour/LightSixteen.lean) 的 `Twelve.response` 已在两指标下证明，任一总次数至多 5 且首行是 `X*(X-C z)^4` 的权，乘 `Q/P` 后在十二重根 `z` 处第 24 格留数非零。[FiveTwelve](../J2/ThreeEightyFour/FiveTwelve.lean) 的 `Twelve.five` 已取四次平移权排除指标 72。[IntegralTwelve.integral](../J2/ThreeEightyFour/IntegralTwelve.lean) 已把指标 56 的八个整数分裂归一到 `Twelve.Column`。十二次首行只含二至四个三重根及单根。对 `i>4` 且 `i+deg A≤10`，多项式权 `A` 乘 `Q/P` 的第 i 格留数为零。

[TwelveAngles](../J2/ThreeEightyFour/TwelveAngles.lean) 的 `Column.even` 已证至多三个三重根时，各末角均无平移；`Column.pair` 已从第 6 格得两点首幅八次方互为相反数。[TwelveClock](../J2/ThreeEightyFour/TwelveClock.lean) 的 `Column.model` 已由 `Clock 6 4` 得平方差次数，`Column.contact` 在两点情形归一到十次式 `R` 与三次式 `B`，`R²−B` 在 0、1 都有至少七重零，`R(0)=1`，`R(1)^8=−1`。

[TwelveCertificate](../J2/ThreeEightyFour/TwelveCertificate.lean) 的 `Jet.slope` 已在特征零核验三式推出首端斜率等于 `u−1` 的整数恒等式，见 [Exact](../J2/Check/Exact.lean) 和[生成器](../tools/certificates/generate384_twelve.py)。[TwelveHermite](../J2/ThreeEightyFour/TwelveHermite.lean) 已把 `Contact` 的两组系数接到证书。交换两端后同得另一斜率，三次项消失，矛盾。`Column.many` 因而已排除所有两三重根分裂，余三个三重根加三个单根，或四个三重根。

[IntegralTwelve.Attached](../J2/ThreeEightyFour/IntegralTwelve.lean) 保留母表和缩放常数。[TwelveSquare.tighten](../J2/ThreeEightyFour/TwelveSquare.lean) 把第 56 格记为 $T$，这里已从展开式中除去 $x^{56}$。$T$ 与小表的括号被 $x^{17}$ 整除。两个轻双根给出八格间距，依次用 $P Q$ 和 $x^8 P T$ 的常数倍修正 $T^2$ 后得到 $x^{16}$ 整除。[TwelveLift](../J2/ThreeEightyFour/TwelveLift.lean) 的 `Attached.lift` 已把修正后的平方带到子表，除去公共的 $x^{14}$ 后所得多项式 $H$ 首行次数为 30，修正平方 $H^2-aP Q-bx^2P H$ 的第 $i$ 行次数至多 $44+i$。

[TwelveOdd](../J2/ThreeEightyFour/TwelveOdd.lean) 和 [TwelveFlow](../J2/ThreeEightyFour/TwelveFlow.lean) 求出首个奇数行的变分。满足 `Flat` 时变分由次数至多 `2+n` 的多项式 `R` 决定，且 `Flow.degree` 再限制最高项。[TwelveFlat](../J2/ThreeEightyFour/TwelveFlat.lean) 的 `Column.first_flow` 对两种剩余分裂均给出 `n=1` 时 `R` 至多二次，`Column.no_first` 已证明三个三重根时两张表第 1 行都为零。

[TwelveRigidity](../J2/ThreeEightyFour/TwelveRigidity.lean) 与 [TwelveMirror](../J2/ThreeEightyFour/TwelveMirror.lean) 用末角相反奇偶部分的线性方程证明了反射差在低阶消失。[TwelveContact](../J2/ThreeEightyFour/TwelveContact.lean) 的 `Column.deep` 给出第 3、5、7 行在三重根处至少五重零的条件，`Column.third` 在首行已消失时给出三次变分。

[TwelveMiddle](../J2/ThreeEightyFour/TwelveMiddle.lean) 和 [TwelveLight](../J2/ThreeEightyFour/TwelveLight.lean) 证明两轻根关于十二重根对称，且在相应低奇数行消失时两条弧的一次项相等、二次项互为相反数。[TwelveSharp](../J2/ThreeEightyFour/TwelveSharp.lean) 的 `Column.sharp_third` 已把第三行变分多项式次数上界降到 2，四个三重根时 `Column.later` 同样给出第五和第七行变分至多七次。

[TwelveSlide](../J2/ThreeEightyFour/TwelveSlide.lean)、[TwelveTangent](../J2/ThreeEightyFour/TwelveTangent.lean) 和 [TwelveMotion](../J2/ThreeEightyFour/TwelveMotion.lean) 的 `Column.moves` 已经沿 `-R(z)` 平移，给出非零末角幅及由 `-R'(z)/(6-n)` 决定的反射差全行。

[Residue.Combine](../J2/Residue/Combine.lean) 把两个边界次数完整的局部留数通分，`AtIndex.reflection` 读奇数格反射差。[TwelveTrace](../J2/ThreeEightyFour/TwelveTrace.lean) 和 [TwelveWeight](../J2/ThreeEightyFour/TwelveWeight.lean) 的 `Column.contribution` 给出每个三重根的非零幅 $u_z$。首个奇数行为 $n\le 7$ 且变分多项式为 $R$ 时，权 $A(1+x^2 L)^d$ 对第 $4+n$ 格的贡献恰为 $-u_z(AR)'(z)$。

[TwelveMask](../J2/ThreeEightyFour/TwelveMask.lean)、[TwelveOuter](../J2/ThreeEightyFour/TwelveOuter.lean) 和 [TwelveTests](../J2/ThreeEightyFour/TwelveTests.lean) 已借两侧轻根弧消去母表带权贡献。`Column.tests` 对第 5、7 格给五次测试权，第 9、11 格给七次测试权，`Column.moments` 已得到四三重根时的有向矩方程。[TwelveSeven](../J2/ThreeEightyFour/TwelveSeven.lean) 的 `Moments.seven` 已证明七次测试时变分全零，[TwelveMean](../J2/ThreeEightyFour/TwelveMean.lean) 与 [TwelveLegendre](../J2/ThreeEightyFour/TwelveLegendre.lean) 的 `Moments.quartic` 已证明五次测试如有非零方向则节点多项式平移后为 `legendre d e`，其中 `d ≠ 0`。[TwelveBinomial](../J2/ThreeEightyFour/TwelveBinomial.lean) 和 [TwelveQuartic](../J2/ThreeEightyFour/TwelveQuartic.lean) 从平方差推得四次母的两式 `Gaps`，[TwelveNoDirection](../J2/ThreeEightyFour/TwelveNoDirection.lean) 用有理恒等式排除非零方向，`Column.odd_rows` 已证四个三重根时两表第 1、3、5、7 行全零。[TwelveEven](../J2/ThreeEightyFour/TwelveEven.lean) 的 `Column.even_table` 进一步排除了全部奇数行。[四个三重根的偶表](lean-384-even.md)已完成。`Column.three` 给出指标 56 必有三个三重根。

[TwelveSimple](../J2/ThreeEightyFour/TwelveSimple.lean) 和 [TwelveInterpolate](../J2/ThreeEightyFour/TwelveInterpolate.lean) 把三重根与单根的第 7 格合并为六个矩，插值得到平方与方向整除式。[TwelveSigned](../J2/ThreeEightyFour/TwelveSigned.lean) 的 `Column.reduce31` 将十八个位置的符号权、非零常数和两条整除式一起约到特征 31。三组三次、三次、十二次首一多项式 $A,L,M$ 满足 $7A'LM+AL'M-2ALM'=c\ne0$。

[TwelveNormalize](../J2/ThreeEightyFour/TwelveNormalize.lean) 的 `System31.trichotomy` 在剩余域平移伸缩，使 $L-A$ 为常数、$vX$ 或 $X^2+v$。[TwelveWindow](../J2/ThreeEightyFour/TwelveWindow.lean) 和 [TwelveCertify](../J2/ThreeEightyFour/TwelveCertify.lean) 从最高格递推 $M$，每步的系数为 $2j$，$1\le j\le12$。余下 $X^4$ 至常数格依次记为 $g_{13},\ldots,g_{17}$，前四个为零，最后一个等于 $c$。[TwelveConstant31](../J2/ThreeEightyFour/TwelveConstant31.lean) 和 [TwelveLinear31](../J2/ThreeEightyFour/TwelveLinear31.lean) 分别把 $g_{17}^2$ 写成前四格的组合，已排除前两种差式。二次差的五格见 [TwelveProject](../J2/ThreeEightyFour/TwelveProject.lean) 的 `Project.necessary`。[生成脚本](../tools/certificates/generate384_cubics.py) 给出候选系数和证书，由 [Check.BoxForm](../J2/Check/BoxForm.lean) 在内核中检查混合进制的指数范围、无进位界和所有系数的整除性。

[TwelveSaturated](../J2/ThreeEightyFour/TwelveSaturated.lean) 给出七个权八的关系，每个乘 $g_{17}$ 都是前四格的组合。[TwelveClosure](../J2/ThreeEightyFour/TwelveClosure.lean) 验证包含 $1,a,b,d$ 的 82 个单项式在乘 $v$ 后仍能写成这些单项式的线性组合。36 个非平凡余式都有前十一式的组合证书。[TwelveProjection](../J2/ThreeEightyFour/TwelveProjection.lean) 的 `Project.projection` 用这 36 条式子的多项式组合给出 $G(v)=0$ 及三个系数 $a,b,d$ 的一元表示，其中 $G$ 首一、次数 82。所用恒等式不要求先证明单项式线性无关，也不依赖外部因式分解。

[TwelveTrio](../J2/ThreeEightyFour/TwelveTrio.lean) 和 [TwelveRemainder](../J2/ThreeEightyFour/TwelveRemainder.lean) 把平方整除式转成两个齐次二次式，把方向整除式转成关于非零方向的三列齐次线性方程。其行列式是 $B$ 三个系数的齐次三次式，必为零。[TwelveRows31](../J2/ThreeEightyFour/TwelveRows31.lean) 核验坐标代入后模 $G$ 的余式，[TwelveMacaulay](../J2/ThreeEightyFour/TwelveMacaulay.lean) 分别把三个系数的五次幂写成这三个齐次式与 $G$ 的组合。[TwelveResolve](../J2/ThreeEightyFour/TwelveResolve.lean) 的 `Project.exclude` 由 $B\ne0$ 得到矛盾，排除最后一张图。

```sh
python3 tools/lean_memory.py --wait lake build J2.ThreeEightyFour.First J2.ThreeEightyFour.Eleven J2.ThreeEightyFour.Eight J2.ThreeEightyFour.Twenty J2.ThreeEightyFour.Double J2.ThreeEightyFour.Light J2.ThreeEightyFour.Second J2.ThreeEightyFour.Third J2.ThreeEightyFour.TripleColumn J2.ThreeEightyFour.Fourth J2.ThreeEightyFour.Fifth J2.ThreeEightyFour.Sixth J2.ThreeEightyFour.Ninth J2.ThreeEightyFour.Nineteen J2.ThreeEightyFour.TwentyFour J2.ThreeEightyFour.Eighteen J2.ThreeEightyFour.TwentyNine J2.ThreeEightyFour.TwentySix J2.ThreeEightyFour.FourOrbitEnd J2.ThreeEightyFour.Thirty J2.ThreeEightyFour.Seventeen J2.ThreeEightyFour.Quintic J2.ThreeEightyFour.Half J2.ThreeEightyFour.Triad J2.ThreeEightyFour.Atlas J2.High384.End
```

## 第 17 条的十八重根

[WheelStart](../J2/ThreeEightyFour/WheelStart.lean) 的六重轻点在第 27 格没有留数，故十八重根对任意一次权的这一格也为零。[WheelStage](../J2/ThreeEightyFour/WheelStage.lean) 沿 $5/4$ 换元得到子表 $P,Q$，其首行为 $f^3,f^4$，其中 $f=Y^6(Y^4-\theta)^3$，$\theta=z^4\ne0$。原来的一次权可取为平移后的纵坐标，换元后读 $YQ/P$ 的第 8 格。[WheelSplit](../J2/ThreeEightyFour/WheelSplit.lean) 定出子表指标 32。零点在 $1/3$ 分成两个三旋单根，每个单根的末宽都是 $32/3$。[WheelMoment](../J2/ThreeEightyFour/WheelMoment.lean) 由此排除零点贡献，再按四次旋转恢复每个外根的第 8 格留数为零。

[WheelApprox](../J2/ThreeEightyFour/WheelApprox.lean) 证明存在 $b$ 使 $x^{12}\mid(Q-bx^6P)^3-P^4$。由 [WheelFirst](../J2/ThreeEightyFour/WheelFirst.lean) 和 [WheelInner](../J2/ThreeEightyFour/WheelInner.lean)，

$P_1=Y^{15}(Y^4-\theta)^8(s+uY^4)\ne0,\qquad 3Q_1=4fP_1.$

[FirstQuotient](../J2/Residue/FirstQuotient.lean) 把局部雅可比方程乘以 $2P/Q$ 后清分母，取径向项消失的第 36 行。得到 $P/Q$ 的一阶系数有有理原函数。[WheelExact](../J2/ThreeEightyFour/WheelExact.lean) 用有理导数在各极点的阶数界推出 $5s+2u\theta=0$。

### 外侧终角与第四行矛盾

对 $z$ 取 $x=t^4,\ Y=z+cx+hx^2+t^7W$。设 $p=P/t^{63},\ q=(Q-bx^6P)/t^{84}$，用下标表示 $t$ 的行。[WheelPlace](../J2/ThreeEightyFour/WheelPlace.lean) 选 $h$ 消去 $p_1$ 的八次项。由第一个非零变分的行号 $n\le4$，写 $A=p_0,B=q_0,R=p_n,S=q_n$，$U=9AS-12BR$。常雅可比项为 $J_*=9AB'-12A'B$。[WheelLinear](../J2/ThreeEightyFour/WheelLinear.lean) 线性化得

$(21-n)J_*R=(21-n)A'U-9AU',\qquad
(21-n)J_*S=(21-n)B'U-12BU'.$

由上述十二阶整除，$q^3-p^4$ 前五行的 $W$ 次数至多 29。对 $B^2U=3A(3B^2S-4A^3R)-12R(B^3-A^4)$ 取次数，得 $\deg U\le14$。用 GD.theta_degree 排除 $\deg U\ge2$，从而前三层全零，第四层只剩一次项。[WheelLink](../J2/ThreeEightyFour/WheelLink.lean) 由 $Y=z$ 处 $P_1+cP_0'$ 的八、九次项得 $c=-u/(60z^2)\ne0$ 及 $z[W^9]p_4=12c[W^9]A$。[WheelResidue](../J2/ThreeEightyFour/WheelResidue.lean) 利用 $YQ/P$ 的第 8 格留数为零，得到 $(-2c/3)[W^{-1}](B/A)=0$，与终角常雅可比矛盾。[WheelZoom](../J2/ThreeEightyFour/WheelZoom.lean) 完成缩放、次数界和留数的传递，[WheelEnd](../J2/ThreeEightyFour/WheelEnd.lean) 的 `Angle.exclude` 给出矛盾。

## 第 11 条的单五重根

以下四步均已通过 Lean 核验。

1. 用公共指标 81 降到总次界 40、48。把唯一五重根移到原点，沿 $3/2$ 终角作一次线性平移。原表 $P,Q$ 的支撑满足 $2i+3j\ge75,90$。令 $U,V$ 为 $x=s^2,\ y=s^3Y$ 后分别除以 $s^{75},s^{90}$ 的两表。它们的局部雅可比参数为 5、6，右端为非零常数。第 $m$ 行的幂 $Y^j$ 满足 $j\equiv m+5,m+6\bmod 2$，上下界为 $m-5\le j\le25+m/3$ 和 $m-6\le j\le30+m/3$。
2. 对 $1\le b\le4$，令 $d=5$（$b=1$）或 $d=6$（$b>1$）。[QuinticLift](../J2/ThreeEightyFour/QuinticLift.lean) 用轻根处深度 8 的弧和重根处的权界，构造总次不超过 $d+8b$ 的 $T$ 满足 $T^5\equiv y^{5d}P^b\bmod x^{8(b+1)}$。由总次界，缩放后的第 $m$ 行没有 $Y^j$ 项当 $j<m+d-9b$。除去补入的 $Y^d$ 后，首行 $U_0$ 按 $Y^{25}f(Y^{-2})$ 归一，$R=f^{1/5}$ 满足 $r_4=r_5=[z^7]R^2=[z^{10}]R^3=[z^{13}]R^4=0$。
3. 另一首行归一为 $Y^{30}g(Y^{-2})$。由常雅可比得 $f,g$ 次数为 12、15，$g=f^{6/5}\bmod z^{27}$。用这五个空格和第 16 至 26 项排除 $r_1\ne0$ 及 $r_2\ne0$，推出 $f,g$ 只含三倍次。见 [QuinticSpacing](../J2/ThreeEightyFour/QuinticSpacing.lean) 的 `Seed.spacing`。[QuinticTaylor](../J2/ThreeEightyFour/QuinticTaylor.lean) 取 $Z=R\bmod z^{13}$，由 $5G\equiv6Zf-Z^6\bmod z^{26}$ 计算第 15 至 22 项。若 $r_1\ne0$，令 $r_1=1$，消去第 6、9、11、12 项后得到四个带权齐次约束。按四次方程的两个因子分支，分别由 [QuinticBezout](../J2/ThreeEightyFour/QuinticBezout.lean) 得到 $5079360000=0$ 与 $15120000=0$。
4. **只看前九层的奇数行。** 以 $Q$ 减去 $x^8P$ 的常倍，消去 $V_1$ 的 25 次项。以 $P$ 减去 $x^{40}$ 的常倍，消去 $U_5$ 常项。依次取首个非零奇行 $m=1,3,5,7,9$。雅可比和步骤 2 对 $b=1,2$ 的空格在该行都是线性式。令小表列号为 $i=(j+5-m)/2$，大表用 6 替换 5。[QuinticStage](../J2/ThreeEightyFour/QuinticStage.lean) 把各行化为同型的 `Layer` 方程。[QuinticSpecialize](../J2/ThreeEightyFour/QuinticSpecialize.lean) 降到特征 43，同时保留非常数首行和非零奇行。[QuinticCoordinates](../J2/ThreeEightyFour/QuinticCoordinates.lean) 用首小表第 6–8 格的空位把三次系数归一到 1，六次系数满足十四次方程，其他系数由它确定。

   [QuinticShort](../J2/ThreeEightyFour/QuinticShort.lean) 利用行首的零项，将两条辅助表条件缩成各自截断范围内的 $t p = 5 f r$ 和 $2 u p = 5 f s$。四张表分别取 16、19、4、7 项。[生成脚本](../tools/certificates/generate384_quintic.py) 为每个奇行给出十四次商环上 46 列的左逆，[QuinticMatrix](../J2/ThreeEightyFour/QuinticMatrix.lean) 等文件由内核逐一核验这 230 条恒等式。[QuinticKernel](../J2/ThreeEightyFour/QuinticKernel.lean) 证明每行的作用为零，所以奇行全零。第 3、9 行与 `Board.anchor` 矛盾。

## 第 27 条的二十三重半步终角

[HalfSite](../J2/ThreeEightyFour/HalfSite.lean) 在覆盖层数 5 的表中将二十三重根移到原点。首母 $H$ 次数为 28，其余根重数至多 3。斜率 $1/2$ 的终角有两行 $A,B$，次数为 46 和 69。令 $h=H_{23}\ne0$。由 [两次变分](../J2/ThreeEightyFour/HalfRows.lean) 的首项取 $u,v$，满足
$
45hu=2H_{24},\qquad h(270u^2+22v)=H_{25},\qquad u\ne0.
$

令 $M_j$ 是 $Y^jQ/P$ 在无穷远处的 $Y^{-1}$ 系数。反向次数界给出前四个主 Hankel 行列式次数至多 12、25、39、54。[HalfMoments](../J2/ThreeEightyFour/HalfMoments.lean) 证明第 15 格以内的矩仅由重根贡献。取压缩小行 $f$ 的平方根 $s$ 至模 $X^{16}$，偶数权的四个对角读数为 $(x,y,z,t)=h(s_{12},s_{13},s_{14},s_{15})$。

[SecondAmplitude](../J2/Residue/SecondAmplitude.lean) 给出分母同时变化时的二阶有理留数。[HalfParts](../J2/ThreeEightyFour/HalfParts.lean) 分部积分得到 [五个非对角读数](../J2/ThreeEightyFour/HalfReadings.lean)。前三个行列式在 13、26、40 格消失，直接消去平移参数。写 $U=u^2,\ L=11U-6v,\ N=21U-10v$，得到
$
Lxz=Ny^2,\qquad
2y\big((45U-16v)x^2t-(182U-32v)xyz+147Uy^3\big)=U(21y^2-11xz)^2.
$
若 $xy\ne0$，第二式乘 $L^2$ 后可约去 $y$。若 $x\ne0$ 且 $y=0$，则 $z=0$，[HalfMinors](../J2/ThreeEightyFour/HalfMinors.lean) 用第二至第四个行列式依次推出 $M_j=M_0(M_1/M_0)^j$ 至 $j=4$，所以 $M_4$ 第 15 格也为零。两种情形及 $x=0$ 都满足 [Bend](../J2/ThreeEightyFour/HalfBend.lean)。

[HalfIntegral](../J2/ThreeEightyFour/HalfIntegral.lean) 在同一赋值环中约化母钟和终角到特征 19。母钟限定参数，四格条件化成 $x=0$ 或同时有 $xz=16y^2$、$x^2t=5y^3$。由 $f^3-g^2$ 的带权方程[逐十九阶抽取](../J2/ThreeEightyFour/HalfContract.lean)，再作[三次因子分解](../J2/ThreeEightyFour/HalfFactors.lean)。[七组参数的证书](../J2/ThreeEightyFour/HalfSplit.lean) 对 $f^{10}$ 的四格排除上述条件。证书由 [脚本](../tools/certificates/generate384_half.py) 生成，[BoxLayers](../J2/Check/BoxLayers.lean) 逐层交给内核核验。

## 第 7 条的两个四十重水平

[TriadSite](../J2/ThreeEightyFour/TriadSite.lean) 把两处水平移到 0 和 b。令 D=X(X−b)。[TriadRows](../J2/ThreeEightyFour/TriadRows.lean) 给出小输出 P 的第 48、47 行为 cD¹²⁰ 和 −48cD¹¹⁸φ，其中 deg φ≤2。[TriadWidth](../J2/ThreeEightyFour/TriadWidth.lean) 证明 φ 非零和宽五界。原 8 步使覆盖图各个正高内面的重数被 24 整除，真分裂要求 2(9b−a) 整除 3b+a，与三格性矛盾。

在每处端点 a 记 d=D′(a)，代入 X=a+σ⁶、Y=σ⁻¹⁶(z+eσ²+σ³U)。[TriadCorner](../J2/ThreeEightyFour/TriadCorner.lean) 证明 P 从 −3 阶起的前两行是 A 和 vA′，deg A=15。[TriadCommon](../J2/ThreeEightyFour/TriadCommon.lean) 从第 46 行得到两处共同的 k=−3d⁵ze。取 W=D²Y−φ、g 为在两处取值 d⁸z³ 的一次以下多项式。[TriadCubic](../J2/ThreeEightyFour/TriadCubic.lean) 证明 C=D²W³+kDW−g 从第 3 阶起的前两行是 3d⁸z²U 和 −3d⁶z²φ(a)。

[TriadEstimate](../J2/ThreeEightyFour/TriadEstimate.lean) 把局部消失阶转为最高行的整除性。[TriadPacket](../J2/ThreeEightyFour/TriadPacket.lean) 结合宽五界，每六行排除两行，递归分解 D⁸P=G₈。G₀ 是常数，每一层有

`Gₙ₊₁ = D Gₙ + c C²ⁿ⁺² + (l + e DW) C²ⁿ⁺¹ + r D²W² C²ⁿ`，

其中 c、e、r 是各层的常数，deg l≤1。[TriadMatching](../J2/ThreeEightyFour/TriadMatching.lean) 给出每处固定的 t，使八层都满足 r=t(2n+1)l(a)。最高层 c 非零，由 D∣G₈ 得 l=cg。若 t=0，则各层 r 均为零。[TriadNonzero](../J2/ThreeEightyFour/TriadNonzero.lean) 利用 D³∣∂ᵧG 和 D⁶∣∂ᵧ²G 消去最高两层，推出 D²∣W，与 φ≠0 矛盾。因此两处比例均非零，[TriadAligned](../J2/ThreeEightyFour/TriadAligned.lean) 由两点插值推出每层 l 都是 g 的常数倍。

[Triad](../J2/ThreeEightyFour/Triad.lean) 直接构造 P 的临界点。若 g 有根，取 g=W=0，递归式中新增项的两个偏导都为零。若 g 为常数，在 X=b/2 取 Pᵧ 的根，此时 D′=0，沿保持 W 的方向求导又得到 Pₓ=0。两种情形都与雅可比行列式为非零常数矛盾。
