# Lean 证明交接

**404 次目标已完成。** [总入口](../J2.lean)导出 [`J2.jc2_le_404`](../J2/Degree404.lean)。对任意特征零代数闭域，若两个二元多项式的总次数均不超过 404，且雅可比行列式为非零常数，则它们给出多项式自同构。[独立题面](../Checks/Degree404.lean)与[公理检查](../Checks/Axioms.lean)均已通过。复核命令见[页末](#复核范围和命令)。

进一步用[域扩张下的下降](../J2/BaseChange.lean)去掉代数闭假设。[`J2.jc2_le_404_field` 和 `J2.jc2_le_404_complex`](../J2/Field404.lean) 分别适用于任意特征零域和复数域。两者已由总入口导出。[独立检查](../Checks/Field404.lean)直接核验一般域上的双侧多项式逆和复数域上的代数自同构。

## 进度以次数定理为准

[`J2.MinBad.four_hundred_five_le`](../J2/Degree404.lean) 给出最小反例的下界 `405 ≤ Q.totalDegree`。下面的序号从各自路径表的第 1 条算起。角数取自 `cornerCases`，路径数取自 `afterNine`，同一角可以产生多条路径。

| 较大次数区间 | 候选角 | 已排除路径 / 表内路径 | 合并状态 |
| --- | ---: | ---: | --- |
| 378–379 | [38](../J2/ThreeSeventyNine/Cases.lean) | [32 / 32](../J2/ThreeSeventyNine/Table.lean) | 均在 378 次，已并入 [379 次定理](lean-379.md) |
| 380–383 | [12](../J2/ThreeEightyThree/Cases.lean) | [4 / 4](../J2/ThreeEightyThree/Table.lean) | 均在 380 次，已并入 [383 次定理](lean-383.md) |
| 384 | [44](../J2/ThreeEightyFour/Cases.lean) | [30 / 30](../J2/ThreeEightyFour/Table.lean) | 已并入 [384 次定理](lean-384.md) |
| 385–389 | [23](../J2/ThreeEightyNine/Cases.lean) | [5 / 5](../J2/ThreeEightyNine/Table.lean) | 已并入 [389 次定理](lean-389.md) |
| 390–391 | [35](../J2/ThreeNinetyOne/Cases.lean) | [15 / 15](../J2/ThreeNinetyOne/Table.lean) | [391 次的全部路径](lean-391.md)已并入 395 次定理 |
| 392–395 | [15](../J2/ThreeNinetyFive/Cases.lean) | [12 / 12](../J2/ThreeNinetyFive/Table.lean) | 已并入 [395 次定理](lean-395.md) |
| 396–398 | [54](../J2/ThreeNinetyEight/Cases.lean) | [52 / 52](../J2/ThreeNinetyEight/Table.lean) | 已并入 [398 次定理](lean-398.md) |
| 399 | [18](../J2/ThreeNinetyNine/Cases.lean) | [5 / 5](../J2/ThreeNinetyNine/Table.lean) | 已并入 [399 次定理](lean-399.md) |
| 400 | [52](../J2/FourHundred/Cases.lean) | [35 / 35](../J2/FourHundred/Table.lean) | 已并入 [400 次定理](lean-400.md) |
| 401–404 | [0](../J2/FourOhFour/Cases.lean) | [0 / 0](../J2/FourOhFour/Table.lean) | 空表已并入 [404 次定理](lean-404.md) |

390–400 次共排除 119 / 119 条路径。396–398 次横坐标 84 的[七个角](../J2/ThreeNinetyEight/FortyTwo.lean)用显式分裂见证核验，其余分段见 [LateCorners](../J2/Sieve/LateCorners.lean)。最后排除的是次数对 $(297,396)$ 的第 30 条，见[证明笔记](lean-twentyfour396.md)和 [`J2.ThreeNinetyEight.track30`](../J2/TwentyFour396/End.lean)。

[前期归约](../J2/FourOhFour/Remaining.lean)先把结论化为排除 390 和 396 次的两条路径。[Only396](../J2/FourOhFour/Only396.lean) 在完成 395 次后给出 `JC₂ 404 K ↔ ¬ FourOhFour.case396 K`。最终证明由 [395 次](../J2/Degree395.lean)起依次升至 [398](../J2/ThreeNinetyEight/Last.lean)、[399](../J2/ThreeNinetyNine/Last.lean)、[400](../J2/FourHundred/Last.lean)、[404](../J2/FourOhFour/Last.lean) 次。

## 总入口的导入复核

提交 `e4e27c9d` 在仓库的 `module` 格式下完成 404 次验收。提交 `747cf156` 还修正了直接 `import J2` 时的同名问题。[Minors.Augmented](../J2/Minors/Augmented.lean) 中表示多项式权的 `extra` 改为 `augmentedWeights`，[Minors.Borders](../J2/Minors/Borders.lean) 的行列索引仍用 `extra`。[Local.Beyond](../J2/Local/Beyond.lean) 复用 [Local.Outward](../J2/Local/Outward.lean) 的四条同名引理。

已重建 389、390 次受影响的分支，并按[页末命令](#复核范围和命令)重新验收。在带和不带 `module` 的文件中，只导入 `J2` 均可证明 [404 次独立题面](../Checks/Degree404.lean)，两次对该陈述的公理复核均只得到标准三公理。390–400 次 119 行所用的 113 条不同排除定理均在[公理清单](../Checks/Axioms.lean)中。

以下各节保留分支推进时的记录。其中的待办指当时的进度。各区间当前结论以上表和总入口为准。

## 400 次的进度

[完整导读](lean-400.md)列出 35 条路径的排除定理和归约验证结果。

- [TripleEight](../J2/FourHundred/TripleEight.lean) 第 8 条已排除。推广 `TwoFifty.two_triples_at` 的双轨三重根证明，保留原接口。3:8 终角的第 26 格满足 `8uv² = −5J`，两轨权重相反，与时钟矛盾。`track8` 及 `triple38` 单独构建与公理检查通过。第 30、32 条见 [Index](../J2/FourHundred/Index.lean)。
- [FourSide](../J2/FourHundred/FourSide.lean) 第 15 条已排除。`side_series_custom` 允许逐根验证中间层的留数消失。第 23 格在四重根分裂后落到第 3 格或第 1 格，两者都早于首项，传到内层第 5 格后与 `TwoTwentyFour.eighth_local` 矛盾。`track15` 和两个分裂引理单独构建与公理检查通过。
- [DoubleCovers](../J2/FourHundred/DoubleCovers.lean) 第 7、9 条已排除。共同的斜率 5 中间层上非零根均轻，水平零值从第 123、43 格传至二重覆盖的第 16、6 格，分别用双轨三重根与 4:5 四重根定律完成。两条单独构建与公理检查通过。
- [SixteenMoments](../J2/FourHundred/SixteenMoments.lean) 第 19 条已核验外层第 22–24 格传至内层第 5 格后给出前三个零矩，见 `Sixteen.Step.test`。用 `TripleSixteen.early` 控制较低的格。
- [Nineteen](../J2/FourHundred/Nineteen.lean) 第 19 条已排除。由三个零矩得到 `TripleSixteen.Model`，四组和五组的三种情形都与原来的有限域证书冲突。依赖的证书已重编，`track19` 和 `Sixteen.Step.test` 公理检查通过。
- [Parent](../J2/FourHundred/Parent.lean) 第 6 条的内层零点单根迫使父层公共指标为 132，非零四重中心无相容选择。已通过单模块及公理检查。
- [JointIndex](../J2/FourHundred/JointIndex.lean) 排除第 11 条。`CommonRow.joint_index` 在相邻整斜率上比较同一指标的分母，外层 4 重、内层 9 重和内层级数 12 的公因数为 1，与必需的再分裂矛盾。两模块与三公理检查通过。
- [Thirteen](../J2/FourHundred/Thirteen.lean) 排除第 14 条。推广 `CommonRow.Joined.rational` 处理分子、分母的幂，从外层第 43 行读内层 `V/U²` 的第 9 行，再接 `Thirteen.exclude_face`。第 14 条通过三公理检查，398 次表 `EightThirty` 和 `Seventeen` 已重新构建。
- [Isolated](../J2/FourHundred/Isolated.lean) 第 4、17–18 条由新引理 `RatioMoment.Heavy.read_single` 排除。它分别估算轻根并允许重根处的整次平移。第 4 条在第 13 行取一次权，另两条在第 9 行复用 `ThreeSixty.ThirteenCert.pole`。入口和公理检查通过。
- [SevenAngle](../J2/FourHundred/SevenAngle.lean) 第 13 条在 `Q²/P³` 的第 14 行用二次权，得到压缩次数 7、11 的五次根第二项消失。`SevenJet` 模 59 的 47 步消元、24495 个乘子由内核核验，入口公理检查通过。生成器另支持第 27 条的八重根终角，该条仍需处理提前分裂。
- [EightAngle](../J2/FourHundred/EightAngle.lean) 第 27 条通过八重根自身的母指标和 `Chart.forced_grid` 验证所有提前分裂都不兼容。`Heavy.read_single_at` 将同一条平移路径传递到各行的零矩，第 12 行的一次权与模 17 核验的终角平方根第二项冲突。第 4、13、17、27 条入口已同时重编并查验公理。
- [Third](../J2/FourHundred/Third.lean) 第 31 条已排除。将第 384 次的共同修正推广到局部面，用 `RatioMoment.first_test` 从原 Keller 对的剪切变换读出前四个矩和平方商的九个矩，再接五个或六个三重根的消元。该分支及原 `ThreeEightyFour.Eighteen` 重编通过，两条 `track` 均仅依赖三项标准公理。
- [Quintuples](../J2/FourHundred/Quintuples.lean) 第 20 条已排除。用 `Heavy` 的六阶矩界先逼出三个五重根，再由节点多项式平方给出权重恒等式。380 次的五重根消元已分出只用局部面的版本，保留原入口。两处构建与公理检查均通过。
- [SixthMinor](../J2/FourHundred/SixthMinor.lean) 第 21 条已排除。将 `Sixteen380` 十一重根的局部计算从整张表分离，证明六阶主子式恰从 34 阶非零。用 `RationalMinors.Profile.pair` 在质量 60 的水平中心读出 `Q²/P³` 的极点界，得到矛盾。新旧两条高度 16 分支均复查三公理。
- [Wide](../J2/FourHundred/Wide.lean) 第 2 条已接入此前单独完成的 WideTriple.Eight.exclude。定向构建和三公理检查通过。
- [FiveProbe](../J2/FourHundred/FiveProbe.lean) 排除第 3 条。两处五重根只容许斜率 5、9/2 的分裂。用一次权消去另一处的贡献，将第 67 阶的零值读成内层第 12 阶的矛盾。`Five.impossible` 已单独构建并核验公理。
- [Ten](../J2/FourHundred/Ten.lean) 第 10 条已排除。`P²/Q` 在外层第 53 阶的一次矩只来自原点的十五重根。传入内层第 10 阶，两个七重根的贡献相同，与 `SevenPair.at_seven` 的非零结论矛盾。模 29 的五次系数证书由 `generate250.py` 生成。四个模块及七项三公理检查通过。
- [TwentyFive](../J2/FourHundred/TwentyFive.lean) 第 25、26 条共用 `twentyFiveSix`。剩余水平质量 15 不影响 `Q/P` 第 6 阶的前三个矩。二次矩减去零次矩的倍数后，两根处各得到一次零矩，与 `NineBranches.seven_pole` 矛盾。两模块构建及五项三公理检查通过。
- [Twelve](../J2/FourHundred/Twelve.lean) 的 `FourHundred.track12` 排除第 12 条。六重根在斜率 3/2 分成三对单根。`SixAngle` 从 5∶8 的 7/4 终角算出每个单根第七项的三次方，推广 `TwoHundred.Pairs.no_sum_at` 后，`Six.critical` 证明原坐标第 32 项首次非零。另一侧重数至多 2，外层 `Q/P` 零次矩迫使第 32 项为零。三个新模块和复用旧接口的 `TwoFifty.Pairs` 已构建，关键引理与结论仅依赖三项标准公理。
- [AxisWidth](../J2/FourHundred/AxisWidth.lean) 第 29 条经 `Axis.input` 把两行的外侧权界同时从 11 降到 3，保留回到原坐标的多项式平移。`Side.terminal` 核验七重根必到斜率 21/5。下一步在两根间传递留数，先消去平移的四次项，再取九次和十五次的有限轴多项式。此条尚未排除。
- [AxisWeight](../J2/FourHundred/AxisWeight.lean) `Side.weight` 已用第 67 阶的两根留数和消去七重根平移的四次项。`AxisJet` 用模 23 的 60 个乘子核验终角 2/3 次幂的第三项不为零。下一步用所得一次权的平方读有限轴第 40、70、130 阶。
- [AxisFiber](../J2/FourHundred/AxisFiber.lean) `WeightData.fiber` 已核验有限轴上 `p,q` 次数 9、15，导数互素，`p²/q`、`q/p`、`q²/p²` 的负一次项同时为零。下一步从 450 权逐次减去 `P^i Q^j` 的倍数，取到 219 权使轴上余式次数至多 21。
- [AxisEquation](../J2/FourHundred/AxisEquation.lean) `Fiber.equation21` 由七重根的阶推出边界只有 30 的倍数才可能非零，逐层校正得到 `q³−p⁵−a p³q−b pq²−c p⁴−d p²q−e q²−f p³−g pq` 次数至多 21。后续只需用 `Gaps` 和导数互素排除这条一元关系。
- [AxisReflect](../J2/FourHundred/AxisReflect.lean) `Fiber.normal` 已把轴多项式首一化并消去八次项，`Normal.reverse` 得到倒序方程模 `X^24` 及 4、7、13 阶三个空格。接下来设 `w³=p`、`wv=1`，在此前精度下将 `q` 写成 `w⁵ H(X³v)`，比较 `w,w²,w⁴` 的系数。
- [AxisHoles](../J2/FourHundred/AxisHoles.lean) `Reversed.series` 核验 `w³=p, wv=1, q=w⁵ H(X³v)` 模 `X^24`，`Series.one_gap/two_gap/four_gap` 依次证明 `w[4]=(w²)[7]=(w⁴)[13]=0`。下一步用 `GD.Jet.recurrence` 得倒序 `p=T³+X⁵T(l+mX)+X⁸(r+sX)` 且 `lr=0`，其中 `T=1+aX²+bX³`。
- [AxisLate](../J2/FourHundred/AxisLate.lean) `Series.fits` 与 `Series.constraints` 核验了 `p=T³+X⁵T(l+mX)+X⁸(r+tX)`、`r=0` 且 `l=0 ∨ m=0`。四个幂的系数表在 `AxisRow{1,2,4,5}` 由递推逐项核验。非零 `l` 时用 `Series.late` 的 17–21、23 阶消元，`l=0` 时从两列都复合于同一三次多项式推出矛盾。
- [AxisEliminate](../J2/FourHundred/AxisEliminate.lean) 第 29 条的 `Series.flat` 用第 17–21 和 23 项消去逆幂与自由系数，得到 `l = r = 0`。还需把两个多项式都写成同一个首一三次式的复合，再用导数互素排除。
- [TwentyNine](../J2/FourHundred/TwentyNine.lean) 第 29 条已排除，`track29` 单独编译及公理检查通过。`Fits.compose` 从 `l = r = 0` 读出三次右因子，`Law.step` 以差商次数 30 强制任一非零余项的次数为 3 的倍数，`Normal.share` 逐次消去首项得到第二行也含该右因子，与导数互素冲突。
- [SixTenMinor](../J2/FourHundred/SixTenMinor.lean) 第 28 条已证 `SixTen.Bounds.fourth`。当第 12 阶的二次矩非零时，四阶主子式的第 51 项强制六次矩的第 15 项为零。否则从各阶主子式逐项递推。还需接入十二重根的局部界，读出有限轴的 `Orbit360.Quint.AxisZero`，并用 `Quint.obstruction` 排除。
- [SixTenLocal](../J2/FourHundred/SixTenLocal.lean) 第 28 条的局部留数已由 `Scene.vanish` 核验，十二重根落在 4/5 直达角，另两根重数为 2 与 1。新引理 [RationalMinors.cap_single](../J2/RationalMinors/Fractional.lean) 保留分母，允许单水平质量比 65/15。下一步接入原坐标并应用有限轴定理。
- [TwentyEight](../J2/FourHundred/TwentyEight.lean) 第 28 条已排除。`Setup.table` 建出以十二重根为中心的主子式表，`Setup.exclude` 在二重根处读出第 15 项消失，由此得到有限轴余式的九次项为零。单根将共同展开推到末项，调用 `Orbit360.Quint.obstruction`。`track28` 构建通过且仅用三项标准公理。
- [QuarticOrbitTip](../J2/FourHundred/QuarticOrbitTip.lean) 第 24 条三重子根的直达角已核验。`low` 给任意权第 11 阶以前的消失，`triple_linear` 在此前两种矩都为零时给第 13 阶一次矩非零，核心只用一次、三次多项式的次数和平方根一次项。下一步在三加一分裂上传回前一级。
- [QuarticOrbitHalves](../J2/FourHundred/QuarticOrbitHalves.lean) 非零根平移后只能用 `grid_one`。第 24 条除三加一外，尚有斜率 9/2 的两加二。`Half.before` 已证其第 26 阶以前任意权为零，`Half.impossible` 对第 26 阶常权为零的假设用两次共轭对称传到第 7、11 阶，单根处的首项非零给出矛盾。三模块已构建，仍需接全局矩。
- [QuarticOrbitFork](../J2/FourHundred/QuarticOrbitFork.lean) `fork_or_half` 已核验两种分裂穷尽。`Fork.before` 证明三加一时第 26 阶以前任意权为零。`Fork.first` 和 `Fork.high` 假设 0–10 次矩此前皆零，给 26–31 阶一次矩恰在第 31 阶非零、更高次矩全零。还要逐阶用水平矩分离根，解除此前为零的条件。
- [TwentyFour](../J2/FourHundred/TwentyFour.lean) 第 24 条已排除。三重覆盖中四重、二重根各有三处，原点另有一个二重根。对 Q/P² 由单个水平根给第 i 阶前 i−21 个矩消失。`Run.prior` 先在第 26、30 阶以 3、7 个矩分离所有常数项，`Run.impossible` 再于第 31 阶用 10 个矩分离出四重根的一次项。`track24` 构建通过且仅用三项标准公理。
- [FifteenTwoReduce](../J2/FourHundred/FifteenTwoReduce.lean) 第 22 条的 9 种正向分裂已排除 8 种。`FifteenTwo.Run.fourth` 由 Q/P² 第 22 阶的常数矩与第 23 阶的一次矩消失，将整数首分的八重根传到相对 3/5 终角，应用 `FourteenSix.obstruction`。单模块构建和三公理检查通过。仍须排除相对 5/4 首分的原零三重及四旋三重，尚未计入路径数。
- [FifteenTwoPhase](../J2/FourHundred/FifteenTwoPhase.lean) 第 22 条四旋分裂的[证明计划](lean-fifteen400.md)。`FifteenTwo.phase` 已证明四次方关系与零和不能同时成立，和式的归一化会迫使 11/2 为代数整数。`Residue.AtIndex.sparse_variation` 已给出若干不连续行消失时的线性留数公式。两模块构建通过。还须在 7/5 终角具体导出第 7 格、按五个三重根合并，并与上一步的原面取矩衔接。
- [FifteenTwoNormalize](../J2/FourHundred/FifteenTwoNormalize.lean) 第 22 条四旋分裂的 7/5 终角。`Jet.Data.initial` 给出首列和常数 −25b⁴/4，`Jet.normalize` 由稀疏行的雅可比等式核验第 1、2、4 格的消去与第 7 格的四个所需系数。`Jet.cut_index` 保持留数。已核验构建和 `Jet.normalize` 三公理。下一步将这两列代入 `AtIndex.sparse_variation`，读出常数项和一次矩。
- [FifteenTwoScale](../J2/FourHundred/FifteenTwoScale.lean) 对 7/5 终角，`Jet.signals` 已将归一化第 2、7 格及首列的一次矩还原到原系数。第 6 阶常数矩为零，第 7 阶常数矩为 −5km/11，一次矩为 m，并有 25(a³/b)³m⁴ = −5J/4。这里 a、b 为两列原首系数，J 为子面常数。三个模块增量构建通过。
- [FifteenTwoCarry](../J2/FourHundred/FifteenTwoCarry.lean) 第 22 条的 `Point.read` 把终角的三个读数送回每个三重根，得到平移后振幅的四次方与因子 `11-5*z*κ`。已单独构建。待用四旋根形求出这两个参数并在五点求和。
- [FifteenTwoPositions](../J2/FourHundred/FifteenTwoPositions.lean) 第 22 条四旋分支已保留两列的实际首系数和同一个非零雅可比常数。`Fourth.shape` 给出 `f = (X*(X^4-C δ))^3`，`at_root`、`outside` 核验五个三重根的读数，外圈的 `scale` 是中心的 `-64` 倍，平移因子也是 `-64`。待在第七格对五点求和。
- [TwentyTwo](../J2/FourHundred/TwentyTwo.lean) 第 22 条已全部排除。上层的第 22 阶常数矩和第 23 阶一次矩必须为零，后者落在五个三重根的第 7 阶，与 `Fourth.nonzero` 矛盾。[分支笔记](lean-fifteen400.md) 已更新。构建及 `#print axioms J2.FourHundred.track22` 通过，仅三项标准公理。下一步看第 23 条。
- [FifteenThreeDouble](../J2/FourHundred/FifteenThreeDouble.lean) 第 23 条取得 `FifteenThree.no_double`。在权 15、25 和源项指数 38 下，同一位置不能有重数 6 和 10。`7/3` 提前分裂违反第二列的幂次同余，降到 `5/2` 后两列均为偶多项式，雅可比第一行的常数项只能为零。已单独构建，待接入整数分裂。
- [FifteenThreeSplit](../J2/FourHundred/FifteenThreeSplit.lean) 第 23 条 `FifteenThree.resolve` 已接上二重根排除和完整分裂筛选。剩下的整数分支为一个十二重根及三个单根，`5/4` 分支为原点七重根和轨道四个二重根。两列首系数、源方程和逐点求和均已保留。
- [FifteenThreeIntegral](../J2/FourHundred/FifteenThreeIntegral.lean) 第 23 条整数分裂的十二重根已得读数下界 `Integral.lower` 和 24、31 两处非零的 `Integral.exact_term`，增量构建及两条公理检查通过。通用判据 `Chart.weighted_swapped` 使用特征 37 的两张证书。下一步见[两个中心](lean-fifteen-three.md)，合并轻根并接入五、六阶行列式。
- [FifteenThreeCentres](../J2/FourHundred/FifteenThreeCentres.lean) 第 23 条 `setup` 从原路径取得 `Pair` 及六阶以内的次数界，`Pair.split` 将每个读数拆成重数 5 和 15 的两项。`Pair.minor` 与 `Integral.major` 已给出两个平移中心及额外消失界。以上模块增量构建通过。下一步统一同一矩的读数，用 1–3 阶迫使轻根首项非零，再做 5、6 阶。
- [FifteenThreeRemaining](../J2/FourHundred/FifteenThreeRemaining.lean) 第 23 条整数分裂已排除。`setup`、`Pair.fourth` 通过构建和三公理检查。三阶迫使第 24 项抵消，五、六阶给出矛盾，详见[两个中心](lean-fifteen-three.md)。只余 `Fourth` 的 5/4 分裂，零点为七重，另有四个二重子根，下一步分析两组终角的读数。
- [FifteenThreeOuterPoint](../J2/FourHundred/FifteenThreeOuterPoint.lean) 已证第 23 条分数分裂的四个二重根在子图前九阶都没有贡献，`Fourth.select` 只保留原点的七重根。分支构建通过，公理检查仅三项。接下来处理第 9 阶的抵消，见[分裂笔记](lean-fifteen-three.md)。
- [FifteenThreeFourthCancel](../J2/FourHundred/FifteenThreeFourthCancel.lean) 第 23 条七重子根的两处非零项已核验。借用整数分裂的两个行列式，`Pair.cancel_seven` 证明七次权在第 9 阶必须由四个外根抵消。已重编整数分裂分支，分数分裂的新定理仅用标准三项公理。
- [FifteenThreeEleven](../J2/FourHundred/FifteenThreeEleven.lean) 已证第 23 条分数分裂下十一次权乘轻根四次权在 36 阶非零。`Pair.eleven` 构建及公理检查通过。[笔记](lean-fifteen-three.md)记录七次权、十一次权与下一步所需的矛盾。
- [FifteenThreeTurn](../J2/FourHundred/FifteenThreeTurn.lean) 已核验第 23 条简单商的 41 阶非零及无穷远深度。`Setup.turn` 将两张混合图经公共平移后的总次数降至 60 和 100。公理检查仅三项。[笔记](lean-fifteen-three.md)给出通向六、十次方程的待验证坐标替换。
- [FifteenThreeAssemble](../J2/FourHundred/FifteenThreeAssemble.lean) `frame` 从第 23 条原始路径得到两个有共同平移的多项式，同时保留总次数、两条支撑界、轻根深度和外根终角，已通过构建与公理检查。下一步见[反向坐标方案](lean-fifteen-three.md)。
- [FifteenThreeInvert](../J2/FourHundred/FifteenThreeInvert.lean) 的 `Panel.reverse` 和 `Frame.reversed_jac` 通过。第 23 条轻根分支反演到三次多项式 $c$，两张图同用 $T=c(x)+x^4y$。换元后能整除 $x^{60},x^{100}$，商的普通雅可比恰为 $JT$。待沿两条支撑界传递角点并再次换元。
- [FifteenThreeLimits](../J2/FourHundred/FifteenThreeLimits.lean) 与 `FifteenThreeExchange` 已核验第 23 条反演后两条支撑线的交点非零。`Frame.exchange_pair` 给出 6、10 次首一对及四次源项，仅依赖三项标准公理。接下来在外根求三次平移，将权 $(5,4)$ 压到 24、40。
- [FifteenThreeJet](../J2/FourHundred/FifteenThreeJet.lean) 、`FifteenThreeOuterShift` 给第 23 条外根处的两个新坐标消去前三项。记 $r=w(0)$，三次平移首项为 $r^{-4}$，余项除以 $x^{11}$ 后保留 $-4r^4y$。`FifteenThreePole.arc_bound` 已验证用这类首项从分母阶数恢复权界。还须验证换元在外根上的恒等式。
- [FifteenThreeBoard](../J2/FourHundred/FifteenThreeBoard.lean) 的 `board` 直接从第 23 条原路径给出首一六次、十次式及四次源项。已核验共同平移后的权 $(5,4)$ 上界 24、40，六次式的五次项为零，公理检查仅三项。接下来按 [§5.97](lean-fifteen-three.md) 推出高行次数限制并消去两个负奇数格。
- [FifteenThreeEdgeSolve](../J2/FourHundred/FifteenThreeEdgeSolve.lean) 在第 23 条六次式上核验 15 条最高权附近的系数关系。`System.sharp` 给 $[x^4w]p$ 非零，`gap_one`、`gap_two`、`gap_four`、`gap_seven` 给四处零。下一步用倒序括号及有限二项式取负一次、负三次两格。
- [FifteenThreeNegative](../J2/FourHundred/FifteenThreeNegative.lean) 的 `Mirror.minus_one` 和 `minus_three` 已通过。第 23 条有限二项展开式的第 11 格为非零常数，第 13 格真为六次。见[反向坐标方案](lean-fifteen-three.md)。还需计算这两格并按次数消元。
- [FifteenThree](../J2/FourHundred/FifteenThree.lean) 的 `J2.FourHundred.track23` 已排除第 23 条，单独构建及三公理检查通过。[两个中心的笔记](lean-fifteen-three.md)已更新。最后两条系数恒等式消元后，真六次多项式可被一个真四次式的平方整除，矛盾。该表还剩第 1、5、16、33、34、35 条。
- [正阶平移下的首个矩](../J2/Residue/MomentTranslate.lean) `Residue.Before.along` 已核验。若 0 至 d 次矩在 i 以前皆零，沿任意平移链在第 i 项保持各矩值，允许分母取幂。第 24 条拟用 `Q/P²`，四重根在 3 处分为三加一，三重根再走 13/5 直达角。预计局部零次矩不早于 26，一次矩首项为 31，二重根用 `MomentOrder.first_light`。水平单极点界依次尝试截止到 26、30、31，最后用 10 个矩分离三个四重根和四个二重根。此路线仍待核验。
- [NineSixteen.Input](../J2/NineSixteen/Input.lean) 第 5 条已由 `NineSixteen.input` 从原路径得到斜率 11/9 的支撑界、共同的 5 阶轻根弧及 `turn` 后的平方源。构建与三公理检查通过。下一步用权 (2,11) 反射到 9 次和 16 次多项式，再处理 §5.90 的八层。
- [NineSixteen.Low](../J2/NineSixteen/Low.lean) 第 5 条 `Side.reduced`、`Input.source` 给出 9、16 次界和平方源。`Side.leading` 给出首列最高系数非零，`Side.low_rows` 从原轴提取小表第 1、3、5 层的低端等式。指定构建与三公理检查通过。下一步归一化并消去第 1 到 8 层。
- [NineSixteen.Model](../J2/NineSixteen/Model.lean) 第 5 条的 `Input.model` 已把两表首项系数定为 1，剪切消去 `Q[7,1]`，保持三条低阶条件且雅可比为平移坐标平方的两倍。已单编并查公理。下一步核验母方程和后继各层的消元。
- [NineSixteen.Reduce](../J2/NineSixteen/Reduce.lean) 第 5 条的 `Model.reduce` 已把原式逐项编码并通过 `Zeroes.biproject` 约到特征 107。首层和第 1–15 层各保留一个非零系数，已单编并查公理。试算得到 30 维首层商，后续第 6–8 层四条余式在权 12 满秩。还需核验首层归一、所有消元式和结尾矛盾。
- [NineSixteen.Powers](../J2/NineSixteen/Powers.lean) 第 5 条的 `normalize_face` 已排除首层第一系数为零，`Unit.full`、`Unit.root`、`Unit.known` 证明首层归一后第四个系数满足 30 次方程、其余首层系数都是它的多项式。通过单编和三公理检查。证书由 `tools/certificates/generate400_nine.py` 生成。余下核验商中各层和四条余式。
- [NineSixteen.End](../J2/NineSixteen/End.lean) 第 5 条已排除。`FourHundred.track5` 在同一特征 107 的剩余域中直接核验第 1–8 层的消元，对四条余式给出三个幂的显式组合，得到三个自由量全零，再由第 9–15 层消去所有后续系数。`Check.Lanes.Multiple` 逐系数检查乘回等式，不依赖模多项式不可约。证书已再生成，`End` 单编及 `track5`、`State.finish`、`Model.impossible` 三公理检查通过。400 次余第 1、16、33–35 条。
- [Fourteen400.Child](../J2/Fourteen400/Child.lean) 已核验第 34 条的十重覆盖局部引理。单根使共同指标到达源行，四重零点只能在 $11/3$ 终止。十个单根不贡献第 22 项，零点的 $YQ/P$ 留数在该项非零。下一步将这一项传回十四重母面，并在另一端对二阶矩行列式取上界。
- [Fourteen400.End](../J2/Fourteen400/End.lean) 的 `FourHundred.track34` 已排除第 34 条。十四重母面只有 $13/10$ 一种分裂，平移后前三个矩的阶至少为 22、23、25，第二个恰为 23。二阶行列式第 46 项非零，与反端上界矛盾。分支构建通过，公理检查只含 `propext`、`Classical.choice`、`Quot.sound`。400 次还余第 1、16、33、35 条。
- [Twelve400.ElevenSignal](../J2/Twelve400/ElevenSignal.lean) 给第 33 条的 $18/11$ 分裂建立了局部矛盾。第二条雅可比方程给出修正多项式的微分式，一次矩消失会把小输出第一变分限制为模 $f^2$ 的 $a+bX^{11}$，与零根和非零根处的值及导数不容。下一步接回母面，同时处理 $13/8$。
- [Twelve400.reduce](../J2/Twelve400/Split.lean) 第 33 条的十二重轴共五种首分，已用一次矩及二阶行列式排除 13/8 和 18/11。余 1/2 的一对六重、3/2 的三对双重和一对六重。`J2.Twelve400.Split` 增量构建通过，尚未计入已排除路径。
- [Twelve400.Six](../J2/Twelve400/Six.lean) 第 33 条的 `Scene.six` 已排除 3/2 后的一对六重。每支再按 1/2 分成一对三重，三重末角给非零系数，经两次共轭求和得到一次矩的第 23 格非零。`J2.Twelve400.Six` 通过。余 1/2 下的六重分裂与 3/2 下的三对双重。
- [Twelve400.Ceiling](../J2/Twelve400/Ceiling.lean) 第 33 条的三对双重分支需要高阶矩。`before_rank` 用局部二阶子式证明，前面各格全零且 `2(E+i-F)m < 4E` 时，当前格的所有正次中心矩也为零。`ceiling` 用反向主子式得到在此前各矩全零时第 j 矩次数至多 21+j。两个模块已增量核验。
- [Twelve400.Double](../J2/Twelve400/Double.lean) 第 33 条的 `Scene.doubles` 排除 3/2 下的三对双重。`Axis.quiet` 逐格消去两处可能的轻根，`Axis.vanish` 得前八个矩通过第 29 格的零值。在第 23、26、29 格取偶次矩，`orbit_sums` 迫三组双重的首幅全零，与半斜率再分后的单根公式冲突。`J2.Twelve400.Double` 增量构建通过。只剩 `Scene … 1 28 7 [6]`，还未计入路径完成数。
- [Twelve400.End](../J2/Twelve400/End.lean) 已完成第 33 条。相对斜率 $1/2$ 下的一对六重再于 $9/2$ 分裂。全单用三组立方和，中央四重用交换后的第 43 格。五种分裂归并为 `J2.FourHundred.track33`。分支构建 2966 项通过，独立公理检查仅三项标准公理。400 次余第 1、16、35 条。
- [Sixteen400.Split](../J2/Sixteen400/Split.lean) 第 35 条的 `Sixteen400.reduce` 只余相对斜率 $6/5$ 的三个五旋单轨及一个零单。九种整数分裂都可平移到某个单根，再接第 19 条的三组矩和 `TripleSixteen`。单编 2939 项和 `integer`、`reduce` 三公理检查通过。余支在交换后的第 41 格恰取等，不能直接用 `power_top` 强制消失。
- [Sixteen400.Correction](../J2/Sixteen400/Correction.lean) 第 35 条余支的 `correction` 已核验。子面全单，末角 $7/3$ 给出 $P=T^3+x^5 U$，修正四次式的第 14 层迫 $U=T^2 A+x^2 B$。设 $p$ 为 $B$ 的首列，$3Q/P$ 的第 7 层极部为 $p/f^2$，同一个 $p$ 满足 $f^2\mid 2p^2+W$ 和 $6(2f W'-5f'W)=9J$。单编 2304 项、三公理检查通过。下一步将一次权的第 23 格移到这里，求值与求导后排除五旋。
- [Sixteen400.Balance](../J2/Sixteen400/Balance.lean) 已由修正项读取二阶极点的加权留数，证明在三个五旋轨道上，归一化振幅和为 −1，平方由轨道位置与一、二阶导数确定。`Sixteen400.balance` 通过 2900 项构建和三公理检查。下一步在特征 199 排除这组等式，并从母边传递一次矩。
- [Sixteen400.Exclude](../J2/Sixteen400/Exclude.lean) 已排除最后一组五旋振幅方程。轨道位置缩放后在特征 199 分别约化到 63、106、189，振幅平方为 140、144、40。和为 −1 的必要多项式却取值 73。`Sixteen400.impossible` 通过 2989 项构建和三公理检查，三个位置与平方值均由内核核验。还需从母边传递加权一次矩。
- [Sixteen400.End](../J2/Sixteen400/End.lean) 证明母边第 23 层加权一次矩为零，传到五旋子边第 7 层。结合前面的整数分裂与三个简单轨道矛盾，`J2.FourHundred.track35` 排除第 35 条，通过 3190 项构建和三公理检查。400 次表仅余第 1、16 条。
- [Five400.End](../J2/Five400/End.lean) 已排除第 1 条。由五个三重中心的留数矩、前三层变分和公共行，得到五点同号及两组插值余式。物理坐标中沿五次曲线读出一元方程，利用奇偶重数和最后一次放大得矛盾。详见[五中心证明](lean-five400.md)。`J2.FourHundred.track1` 分支 3024 项构建通过，公理检查仅 `propext`、`Classical.choice`、`Quot.sound`。
- [Pair400.End](../J2/Pair400/End.lean) 第 16 条已排除。`Side.symmetry` 在反转固定点给出一阶导数矛盾。`track16` 的 2889 项构建和标准三公理检查通过。接续见[两角笔记](lean-pair400.md)。

## 396–398 次的进度
- 第 30 条由 [J2.ThreeNinetyEight.track30](../J2/TwentyFour396/End.lean) 排除。该定理和 `Stage.exclude` 已通过 3,039 项构建及标准三公理复核，396–398 次表已排除 52 / 52。已由 [`J2.jc2_398_of_395`](../J2/ThreeNinetyEight/Last.lean) 接入 404 次主定理。
- 第 30 条的 [read_quadratic](../J2/TwentyFour396/Degrees.lean) 已给出五个二次界，公理复核通过。局部输入齐备，接下来合并 `frame`、`prepared_layers`、`root_of_sites`、`translated_bound`、`read_quadratic`、`Quadratic.boundary` 和 `Layers.exclude`。
- 第 30 条的 [finite_bound](../J2/TwentyFour396/Finite.lean) 已从有限轴支撑界证明共同中心关系和有理函数次数界，公理复核通过。接下来将它转成倒序表沿 `shift d l v` 平移后各项次数至多 6，并提取 `Quadratic`。
- 第 30 条的 [Far.cap](../J2/TwentyFour396/Double.lean) 已证明可选择 `h,D` 使归一化小表的 `T` 次数至多 9，三种形态的公理复核通过。待由有限轴支撑界证明共同中心平移后的次数上界并接到 `Quadratic.boundary`。
- 第 30 条的 [root_of_sites](../J2/TwentyFour396/ContactRead.lean) 已把立方根和两个接触条件接到 `Cubic` 和 `Contact`，复核公理通过。待由 `Far` 证明小表 `T` 次数至多 9，并由 `Box.finite` 证明共同中心平移后的次数上界。
- 第 30 条已证明 [build_cube](../J2/TwentyFour396/LiftCube.lean)，零位及轻位支撑界保证归一化小表有模 `t⁶` 的多项式立方根。公理复核通过。下一步把这个根读作 `Cubic` 和 `Contact`，再由远端和有限轴给出 `Quadratic` 需要的次数界。
- 第 30 条的 [prepared_light、Span.zero_site](../J2/TwentyFour396/Light.lean) 已给出轻位和零位平移后的 `3i+8j ≥ 24`。公理复核通过。下一步在 `T = ε³t` 后构造模 `t⁶` 的立方根，并读取零位两项接触。
- 第 30 条的 [prepared_layers](../J2/TwentyFour396/Heavy.lean) 已从三旋子表、七重位及两张原表的支撑界和雅可比源得到前三层方程，允许任意平移参数 `h,D`。已复核公理。下一步是轻位与零位、截断立方根和远端、有限轴的次数界，详见[工作笔记](lean-twentyfour396.md)。
- 第 30 条的 [Stage.spans 与 Span.cover](../J2/TwentyFour396/Raw.lean)、[panel_source](../J2/TwentyFour396/Source.lean)、[read_layers](../J2/TwentyFour396/LayerRead.lean) 已通过编译与公理复核。已从换元后的源、首项和七重位支撑界推出 `Layers`，下一步从实际路径读出首项和七重位斜率。
- 第 30 条的 [Stage.far](../J2/TwentyFour396/Far.lean) 已给出共同的平移 $r$、两表横向次数界 27、36 和小表在无穷远处的三种形态。三个模块的编译和公理检查通过。接下来做 $t=1/x$ 与 $u=T^3t$ 的换元，提取七重位、轻位和有限轴信息，详见[笔记](lean-twentyfour396.md)。
- 第 30 条的 [frame](../J2/TwentyFour396/Frame.lean)、[Stage.backward](../J2/TwentyFour396/Backward.lean)、[Back.edge72 和 Back.edge108](../J2/TwentyFour396/Early.lean) 已通过编译和公理检查。大表反向重数只能为 72 或 108，分别得到 $i\le36$ 和 $2i+j\le108$。接着转到小表，处理另外的根的平移和次数界。
- 第 30 条的 [Quadratic.boundary](../J2/TwentyFour396/Quadratic.lean) 和 [Stage.forward](../J2/TwentyFour396/Forward.lean) 已核验。后者证明小表平方除以大表的第 18 项非零。接下来沿反向取第 37 项的极点，用剩余次数界限制反向分裂。
- 第 30 条的共同中心展开补上了反向二次位移 $D$。结合零位二阶条件，将中心关系改成三次式。[Layers.exclude](../J2/TwentyFour396/SevenClose.lean) 的一般情形已重建，两个射影情形及公理复核通过。下一步先从五个二次界与零位条件提取 `Boundary`，再接入路径。
- 第 30 条的 [Layers.exclude](../J2/TwentyFour396/SevenClose.lean) 完成模 43 消元，包括两个射影情形，编译和公理检查均已通过。剩余工作是从 [Stage.sites](../J2/TwentyFour396/Sites.lean) 提取三层行方程、立方根和中心平移后的次数条件，详见[工作笔记](lean-twentyfour396.md)。第 30 条仍未排除。
- 第 30 条的 [Seven.parameter](../J2/TwentyFour396/SevenParameter.lean) 已证明模 43 下二次项的 56 次关系及根的前五个非常数系数，包含 23 次约消，分块编译和公理检查通过。下一步在此参数关系上核验两张射影图的消元。
- 第 30 条的 [Plate.first](../J2/TwentyFour396/SevenRead.lean) 已在模 43 下排除一次项为零。17 步消去、归一化的六个缺项、根的前六项及公理已核验。继续把一次项为 1 的分支化为 56 次表，再消去两种射影情形。
- 第 30 条的 [Layers.specialize](../J2/TwentyFour396/Limit.lean) 已把七次末表、九次表、根的前六项及全部七个方程一同约化到模 43，编译和公理检查通过。下一步核验一次项非零、归一化后的 56 次表及两个射影情形的消元。几何输入仍缺。
- 第 30 条的 [Boundary](../J2/TwentyFour396/Boundary.lean) 及 [Homogeneous](../J2/TwentyFour396/Homogeneous.lean) 已核验五条中心方程、零位条件和共同中心关系的两次齐次化，公理复核通过。下一步把七次末表和两个射影参数一同约化到模 43，保留无穷远点。仍需从路径构造输入。
- 第 30 条的 [Layers](../J2/TwentyFour396/Layers.lean) 与 [Root](../J2/TwentyFour396/Root.lean) 已完成三阶换算和开立方。`Units3.exists_normal`、`Layers.response`、`Cubic.lift` 及其五个模块已编译，公理检查通过。仍需接入原路径及消元。
- [Variation](../J2/TwentyFour396/Variation.lean) 的 `Corner.first`、`second`、`third` 已由移位 Euler 方程推出，模块和公理复核通过。接下来要把原坐标的三层分别接入这些引理。
- 第 30 条的 [Sites](../J2/TwentyFour396/Sites.lean) 已从 `Stage` 得到三旋双因子和轻重比 `w` 的指定约化（模 43 为 4）。`Site`、`Clock`、`Sites` 编译完成，三公理检查通过。[三阶笔记](lean-twentyfour396.md) 中的末表和行列式还在试算。
- 第 30 条正尝试[七重位三阶比较](lean-twentyfour396.md)。已把有限根中心的平移项写入笔记，方案尚在试算，已核验的路径入口仍为 `TwentyFour396.reduce`。
- [Parent](../J2/ThreeNinetyEight/Parent.lean) 第 10、15、20 条由内层零点单根固定父层公共指标，分别为 51、143、143。非零中心的所有首层选择都不相容。通用比较见 [SideIndex](../J2/CommonRow/SideIndex.lean)，三项均已复核公理。第 37 条见 [Index](../J2/ThreeNinetyEight/Index.lean)。
- [Eight](../J2/ThreeNinetyEight/Eight.lean) 第 5、27 条已排除。第 5 条把外层低格归结到宽 5 的三重分裂，再用 18 份二重角的强制斜率 26/3 证消失。两条都接到八重极点等号排除，单模块和公理已核验。
- [EightLight](../J2/ThreeNinetyEight/EightLight.lean) 第 29 条通过 10/3 中间边传递三阶极点，用水平唯一重心的等号界得到内层 6、9 次界，再调用 `EightLight.box` 排除。已通过单模块和公理检查。
- [EightBox](../J2/ThreeNinetyEight/EightBox.lean) 第 35 条通过 [InnerBox](../J2/CommonRow/InnerBox.lean) 从 7/2 外层的公共指标 143 得到内层的 6、9 次界，双八重和三八重都已排除。通用 `branch_box` 也允许非单根，只需一个根的重数与分歧后次数互素。单模块及公理检查已通过，依赖指标引理的两个 `Parent` 模块和 `ThreeEightyFour.Cycle` 也已复编。
- [Seventeen](../J2/ThreeNinetyEight/Seventeen.lean) 排除第 25、28、31、36 条。`CommonRow.branch_join` 保留降阶后的两层方程与分歧换元，`Joined.moment` 把外层零矩传到内层。非零轨道至多三重时，十七重根处的 `M 7 2`、`M 7 1`、`M 8 4` 均消失，分别接 21、24、27、30 高度的既有消元。模块和四条路径的三公理检查通过。第 26、32 条外层含六重根，现有界不足。下一步处理第 41 条的八重根。
- [EightThirty](../J2/ThreeNinetyEight/EightThirty.lean) 排除第 41 条。两个八重根时用七次权 `(X-C z)^3*(X-C w)^4` 分离第四行的贡献。非零的第三迹与外层传入的零矩矛盾。三个八重根时用 `Joined` 给出的轴向界接 `Eight351.exclude_box`。模块与三公理检查通过。
- [JointIndex](../J2/ThreeNinetyEight/JointIndex.lean) 排除第 38 条。内层 26 重根必须分裂，内层指标不能被 6 整除。结合外层 3 重根和内层 26 重根的阶数恰好推出 6 整除该指标。三公理检查通过。
- [SeventeenThird](../J2/ThreeNinetyEight/SeventeenThird.lean) 排除第 32 条。六重外根的界只够传到外层第 38 行，恰可读出内层第 7 行的三次权。平移到十七重根后与 `Seventeen.Values.nonzero` 矛盾。第 26 条对应第 39 行，不能沿用严格界。模块与三公理检查通过。
- [MixedRow](../J2/ThreeNinetyEight/MixedRow.lean) 第 17–18、21–22 条均由 `TwoEightyEight.mixed_sites` 排除。对 36 和 44 两个水平重数分别核验同排允许的所有中心，统一使用权 3/43，满足 `43 + 3 * 120 < 43 * 10`。两条入口各覆盖两种分拆，公理检查通过。`JointIndex` 改用已有的 `Column.chart_at`，已复查两处下游模块。
- [Marked](../J2/ThreeNinetyEight/Marked.lean) 第 13 条用 `rowSites` 确认同排各重中心只能是重数 33 的八重根分支，再用 `Eightfold.marked_places` 取 `n = 16` 排除，单模块和公理检查通过。
- [Ratios](../J2/ThreeNinetyEight/Ratios.lean) 第 3、8 条均在第 7 行取局部泰勒矩，分别用二次余式和一次余式排除。第 8 条的终角余高是 2。单模块和公理检查已通过。
- [ShortAngles](../J2/ThreeNinetyEight/ShortAngles.lean) 第 4、7 条分别在 `Q³/P⁵`、`Q⁵/P⁶` 的第 5、7 行用 4、3 次权，压缩为两个 11 阶终角。模 53 和 59 的证书均由内核复算，入口公理检查通过。
- [Shifted](../J2/ThreeNinetyEight/Shifted.lean) 第 11 条的终斜率为 14/9。用 `RatioMoment.quiet_group` 分开计算重根与轻根，再由 `Selected.read_of_quiet` 通过平移读出第 14 行的一次权。压缩次数 3 和 7 的首项证书由 `generate250.py` 生成，已内核核验和检查公理。
- [Four](../J2/ThreeNinetyEight/Four.lean) 第 2 条复用了 `Four363` 的四重根消元。把证明中需要的矩界提取为 `RatioMoment.Control`，在高度 9、水平重数 24 加 3 的情形由水平行提供它。保留了 363 次的原接口。第 2 条入口、公理和原 `Four363.End` 单模块检查通过。
- [PairedFour](../J2/ThreeNinetyEight/PairedFour.lean) 第 1 条已排除。`RatioMoment.all_places` 允许水平首项有多个重根，沿指标同步归纳，将各处的稀疏界与全局留数结合。对两个质量为 15 的中心同时检查八阶的 `Q/P³`，在唯一四重根用二次权和终角线性留数收尾。分支构建和 `track1` 三公理检查通过。
- [Octuple](../J2/ThreeNinetyEight/Octuple.lean) 第 6 条已排除。将两类水平边界代入同一组四个分子，用 `Cuts` 读取 15 项后沿用 363 次的模 59 消元。`Octuple363.End` 含证书已重编，旧 `exclude`、`Board.exclude` 和新 `track6` 均已检查三公理。
- [Fractional](../J2/ThreeNinetyEight/Fractional.lean) 排除第 16、33 条。[InnerSeries](../J2/CommonRow/InnerSeries.lean) 从水平次数界读出斜率为 7/2 的外层留数，再通过零点传到内层。第 16 条的第 3 项与十一重根的非零结论矛盾。第 33 条的第 4 项在权 1、Y 下均为零，由七重根至多两个做插值。`ExtraSeven.masses` 放宽总次数参数。分支构建和两项公理检查已通过，下一步继续检查第 12、19、26 条的零点传递界。
- [Pair](../J2/ThreeNinetyEight/Pair.lean) 从公共行的二次换元得到外层的一对六重根，同时归一化内外坐标并接入 `SeventeenPair.Frame.impossible`，排除第 26 条。`J2.ThreeNinetyEight.Pair` 构建和 `track26` 三公理检查通过。
- [TripleJet](../J2/ThreeNinetyEight/TripleJet.lean) 第 23、24 条的三重根分支在 7∶2 终角有压缩次数 7 和 9。`GD.JetSome` 支持联合非消失检验，`TripleJet.test` 已在特征 47 同时检验五次根的第 2、3 个系数，7 步消元、482 项乘子。既有单系数接口保留，`FiveJet` 复编通过。待证全局矩到第 21 格都为零。
- [Fives](../J2/ThreeNinetyEight/Fives.lean) 第 23、24 条已排除。由二次轨道对二重以上和三重以上的位置分别计数，在两种重数可以共存时仍可证明第 0–21 格矩消失。读第 16 格排除二重根，读第 14、21 格与 `TripleJet` 联合检验矛盾。分支构建与两个 `track` 的三公理检查均通过。
- [TwentyTwoRead](../J2/ThreeNinetyEight/TwentyTwoRead.lean) 已核验第 51、52 条外列的公共指标、根重数界与指标 99 下的分裂。`early_four`、`late_four` 在 3+1 分裂给出第 28 阶首项，`early_six`、`late_six` 在 5+1 分裂给出第 25 阶首项。新增 [Chart.jet_gap](../J2/Poles/JetGap.lean) 可在未同步归一化的子图上应用终角证书。四个局部定理均仅依赖标准三公理。下一步是先后分离六重根与四重根，再处理第 52 条的指标 33、77。
- [FiftyOne](../J2/ThreeNinetyEight/FiftyOne.lean) `track51` 排除第 51 条。指标 99 下，先以第 25 阶矩排除六重根，再以第 28 阶矩排除四重根。`TwentyTwo.remaining` 将第 52 条归约到指标 33 或 77。两项均已增量构建并通过标准三公理检查。下一步看指标 77 的三重子根。
- [TwentyTwoThree](../J2/ThreeNinetyEight/TwentyTwoThree.lean) `TwentyTwo.no77` 排除第 52 条的指标 77。六重根分裂为 3+3 或 3+1+1+1，外层第 25、28 阶矩给出内层第 4 阶的常数和一次权重，插值分离至多两个三重根，与终角的七次关系矛盾。增量构建与标准三公理检查通过。第 52 条仅余指标 33 的 (17,5) 分裂。
- [FiftyTwo](../J2/ThreeNinetyEight/FiftyTwo.lean) `track52` 排除第 52 条。最后的指标 33 只剩斜率 17/5 分裂，第 25 阶矩对应六个单根的第 6 阶矩，原点与五个非零单根的平方关系排除抵消。第 51、52 条增量构建及标准三公理检查通过。
- [Twelve](../J2/ThreeNinetyEight/Twelve.lean) 已排除第 12 条。由两中心之和取二次截断，平移后用 `y²-p` 同时拟合两根，提升到模 `X^131`。[余式](../J2/DoubleOctuple/Forms.lean)中小表仅有 `aX^88`，大表仅有 `bX^131+cX^132`。由[雅可比方程](../J2/DoubleOctuple/End.lean)得 `C J*X^83 + C b*B*p = 0`，`p(0)≠0` 而 `deg B≤82`，与 `J≠0` 矛盾。已单独构建并核对三公理。
- [Nineteen](../J2/ThreeNinetyEight/Nineteen.lean) 第 19 条已排除。用每个中心的切线与另一处切线的三次方构造六个权，在三倍分次下首项矩阵每行每列仅一项非零。六阶 Hankel 行列式第 130 格非零，反向估计给次数至多 129，矛盾。分支构建及三公理检查通过。
- [Fourteen](../J2/ThreeNinetyEight/Fourteen.lean) 第 14 条已排除。在 8、9/2、3 三个方向依次传递第 89、45、3 阶留数。前两层的其它根不贡献，水平次数界给零，而末层唯一八重根给非零。分支构建及三公理检查通过。
- [FortySeven](../J2/ThreeNinetyEight/FortySeven.lean) 排除第 47 条。把 252 次两处七重根的判别推广到一般的二十重根，其余各根至多六重。无权留数的低阶消失使一次权第 13 阶也为零，与七重根处的非零性矛盾。已核验 `track47` 和三公理。
- [ThirtyNine](../J2/ThreeNinetyEight/ThirtyNine.lean) 排除第 39 条。三十三重根分成三处八重根和其余单根。由二次权第 13 阶和换元同余得到四个零矩，与八重组插值矛盾。新增 `Residue.Value.off_grid` 及 `Poles.split_moments`，`track39` 构建和公理检查均通过。
- [ThirtyTwoRead](../J2/ThreeNinetyEight/ThirtyTwoRead.lean) 第 48 条已核验三十二重根的两次分裂与六个三重根的非零性。`ThirtyTwo.First.exclude` 把剩余问题压到外层一、三、五次权的第 13、14、15 阶。最后一个需要处理四重根的等号。
- [FortyEight](../J2/ThreeNinetyEight/FortyEight.lean) 排除第 48 条。五、六次权的组合消除第 15 阶处四重根的等号贡献，和一、三次权一起送入 `ThirtyTwo.First.exclude`。`track48` 已通过构建和三公理检查。
- [Forty](../J2/ThreeNinetyEight/Forty.lean) 排除第 40 条。四十二重根的第一层保留模 6 条件，第二层只会出现两处或三处八重根。二次权一次给出三个零矩。用次数和原点重数直接确定余下六份，省去完整角表计算。`track40` 已通过构建和三公理检查。
- [TwoRows](../J2/ThreeNinetyEight/TwoRows.lean) 排除第 44、45 条。两种水平余量共用 `track44_45`，在高度 33 的方框里由 17 重根的三个留数等式推出 `2d+b=16`、`d+b+g=10` 的约化系统，复用 `Seventeen378.impossible`。分支构建和三公理检查通过。
- [EightExtra](../J2/ThreeNinetyEight/EightExtra.lean) 第 46 条现已归约为恰有三处八重根。`Extra.input` 和 `Extra.cases` 给出原坐标和重数表，`Input.two` 用八阶子式的总次数界排除两处，`Input.vanish` 用水平余量为 3 的方框障碍排除前两个首子式取等。`Input.cancel` 给出两个首项和为零，`Input.four` 因此排除四处。分支构建和三公理检查通过，三处的消元尚待完成。
- [EightMirror](../J2/ThreeNinetyEight/EightMirror.lean) 排除第 46 条。三处八重根使第三主子式恰在第 9 阶出现，有限处和无穷远处的次数界迫使反向三阶子式取等。`regular_three` 用 `shift_three` 保持该取等。每次分裂重数同时为 22 和 3 的倍数，直到宽 4 都只能整移，与 `Input.irregular` 矛盾。分支构建和三公理检查通过。
- [FortyNine](../J2/ThreeNinetyEight/FortyNine.lean) 排除第 49 条。[四次权](../J2/EightOrbits/Weight.lean) 在三重换元后读出位置的立方，`EightOrbits.Sheet.read` 将四个矩全送到内层第 5 格。其中常数权已经与 `EightCycles.impossible` 矛盾。分支构建及九项三公理检查通过。
- [ThirtyFour](../J2/ThreeNinetyEight/ThirtyFour.lean) 排除第 34 条。`CubicPrime.Large` 在模 37 下分离退化因子，三个一次因子均非常数时约去第 74 项中的公共幂，与第 37 项和第 6 或 7 项联立。`both37` 将两项非零提升到特征零，再用十六重根的三阶子式得到矛盾。`track34` 构建和公理检查通过。
- [ExtraEleven](../J2/ThreeNinetyEight/ExtraEleven.lean) 第 42、43 条在水平额外零点的重数为 11 时，`LightRows.tests` 给出第 16 阶的 11 个矩。`no_doubles` 排除仅有单根、二重根，`quint` 将两条都归约到一个五重轨道。抽出 `Orbit363.quint_of_doubles`，原 363 次的 `track7/8` 及新归约均已复核。尚须处理五重与二重并存或只有五重的情形。
- [ElevenInput](../J2/ThreeNinetyEight/ElevenInput.lean) 第 42、43 条共用的 `input` 已核验。`RationalMinors` 的 `origin_ramified`、`cap_ramified`、`crossing_ramified` 把极点上界推广到负横权为任意正整数的情形。四次换元后，h 阶主子式的首个非零项 i 满足 `3*i ≤ 33*h+h*h`（h 至多 12，精度 1024）。下一步按五重轨道选取移动四次权，利用七、八、十二阶子式逼出局部矩等式。
- [ElevenLeading](../J2/ThreeNinetyEight/ElevenLeading.lean) 已证明首个矩为零时的 `Input.degenerate`。在第 13、14、15 项用反对角主子式和首一四次权递推，到第 16 项得到二次权 `y²G²` 的留数为零。前提是相应局部低阶项消失，后续由轨道求和和终角公式提供。首个矩非零时还需七阶、十二阶子式。
- [ElevenSingular](../J2/ThreeNinetyEight/ElevenSingular.lean) `Input.seven` 和 `Input.twelve` 已核验。四次权的首项矩阵按列换序后为下三角矩阵，首项阶数分别为 96 和 192，超出极点上界。下一步证明 `Early`、`Skew`，并把两条主子式结论接到 `Orbit363.Polar` 或 `Orbit363.Mixed`。
- [ElevenPhase](../J2/ThreeNinetyEight/ElevenPhase.lean) 第 42、43 条的四旋相位、单轨道求和与终角公式已核验。`weight_at` 给出任意平移量的移动四次权，`Input.early`、`Input.amplitude`、`Input.transfer` 控制第 12 至 20 项，二重根可在第 16 项起贡献。下一步分首个矩是否为零建立 `Polar` 和二次权为零，再分别接合无二重根与有二重根的矛盾。
- [ElevenMixed](../J2/ThreeNinetyEight/ElevenMixed.lean) 第 42、43 条均已排除。`ExtraEleven.routes` 的公理检查只有 `propext`、`Classical.choice`、`Quot.sound`。`Input.stage` 由零阶矩分支和七阶子式给出平移后的首阶矩为零及总二次权留数为零。无二重根时由十二阶子式和 `Polar.impossible` 收尾，有二重根时保留两个轨道的第 16 项，由 `Mixed.incompatible` 得矛盾。396–398 次仅余第 9、30、50 条。
- [Fifty](../J2/ThreeNinetyEight/Fifty.lean) 第 50 条已排除。`DoubleThirteen.rear_form` 给出二次换元后的完整反向首式。两处十三重因子化成常数，五重零点和两个单根给出所需的重数界。`ThreeNinetyEight.track50` 独立构建与三公理检查通过。本表余第 9、30 条。
- [Profile.mixture](../J2/RationalMinors/Profile.lean) 第 6 条的准备。将水平极点估计推广到分子为 Keller 对的多项式组合，保留原有幂商接口。`Profile.mixture`、`pair` 和 `single` 已定向构建及检查公理。下一步把四个主子式的首项上界用于八重根的有限精度消元。
- [Cuts](../J2/Octuple363/Cuts.lean) 第 6 条所需的有限精度比例关系 `Cuts.high`、`Cuts.zero` 通过。`Minors.principal_jet` 从 140 项开始，三次按秩一行列式恒等式降至 128、58 和 15 项。待接入含额外水平根的坐标和原八重根消元。
- [SeventeenPair.Scalar](../J2/SeventeenPair/Scalar.lean) 为第 26 条核验了五次分子、三次插值的消元及[模 7 检验](../J2/SeventeenPair/Checks.lean)。两项构建、公理检查通过。仍须从外层两处六重根推出三次界及修正矩，尚未排除此条。预定取外层深度 16/3，三次权 `aY³+bXY²+cX²Y+dX³−Y` 沿两支匹配至三次。
- [SeventeenPair.Quintic](../J2/SeventeenPair/Quintic.lean) 把 `Inside` 的分子次数设为参数，分开两种外层共用的低次项和接触条件。已核验五次分子结合三次余式的矛盾 `incompatible`，原 `ThreeTwentyNine.Sixfold` 复编及新旧两项公理检查通过。仍缺两处外层给出的 77、41 次界和带权留数。
- [第 26 条的外层次数界](../J2/SeventeenPair/Degree.lean) 已通过模块构建。`Frame` 在 0、±1 三处利用重数下界剥去 x 的幂，利用二次换元使欧拉差分每步降两次。已得内层零通量、第一行次数至多 44，以及在两条 16∶3 局部弧界下第二变分次数至多 77。下一步构造共轭弧和三次修正，提取加权矩。
- [第 26 条的共轭弧](../J2/SeventeenPair/Arcs.lean) `Frame.arcs` 已从 66、99 的源方程得到 16∶3 的两条弧。`Cubic` 中构造同时通过两弧的三次多项式，已将修正第一行的次数压至 41。两模块构建通过，待以该三次式乘 y³ 取矩。
- [第 26 条的归一化矛盾](../J2/SeventeenPair/Moments.lean) `Frame.impossible` 已核验，只依赖三项标准公理。三次式乘 y³ 使两个外层留数都为零，降回内层后得到第七行的第一、二矩为零和 `T 8 4 = d * T 7 3`。与前述次数界及两个轻根的接触条件合用即矛盾。尚须从路径提取 `Frame` 并归一化内外根。
- [DoubleOctuple.Read](../J2/DoubleOctuple/Read.lean) 第 12 条的外侧公共指标为 208，已降到权 `(1,2)`。两个十一重根都在宽 3 分出一个八重根，斜率为 `4/3`。已核验每处 `Q/P` 留数在 48 阶以前为零，48 阶非零。仍待证明乘以两中心的一次因子之积后直到 52 阶为零，进而由前三个矩构造二次式，以 `P,Q` 对此式的余式和雅可比方程排除该条。第 50 条的共轭十三重根在次数界处取等号，另见文稿 §4.11。
- [DoubleOctuple.Moment](../J2/DoubleOctuple/Moment.lean) 第 12 条已证两处中心 `A,B` 的终端界分别是 `x^262 ∣ zoom 13 3 (slide A P)` 和 `x^393 ∣ zoom 13 3 (slide A Q)`，乘中心因子后留数到 52 阶均为零。全局 `M₀=0`、`M₁=vX^48` 且 `v≠0`，由 `M₂` 推出 `A+B` 的 3、4 次系数为零。下一步取 `D=(A+B)/2 mod X^5`、`p=(A-D)^2 mod X^5`，将 `P,Q` 对 `(y-D)^2-p` 取余，比较雅可比的 214 阶。
- [两个十五重根的局部矩](../J2/TwinFifteen/Read.lean) 第 19 条的共同指标为 78。两个十五重根各在深度 1 分出一个八重根和七个单根，八重根在相对深度 1/3 终止。已核验单根在所需范围内无贡献，八重根的零次与三次权由第三、四格非零证书控制。待接六阶 Hankel 行列式，比较正读 130 和反读上界 129。
- [EightBox](../J2/ThreeEightyNine/EightBox.lean) 为第 46 条证明 `no_box_of_slice`。利用平方分解约束八重根总数，用 `X^4*W ∣ D^4` 把次数下界从 163 提到 167，允许第五片次数达到 66。保留 `shift_degree` 和 `no_box`，新增引理和旧接口已构建并核对三公理。仍需从原坐标推出低阶子式消失并处理三处八重根。
- [EightOrbits.Select](../J2/EightOrbits/Select.lean) 第 49 条的公共指标为 110，`Sheet.lower` 给出二阶起的反向平移，使两总次数至多为 66、99。`inward_bound` 用第二个多项式加强原点 9 份的界至 38/11。`Sheet.select` 把修正后的第 35、39、43、47 格带权余式移到 24 重根处。
- [第 30 条的八组单根](../J2/TwentyFour396/Reduce.lean) `TwentyFour396.reduce` 已把 `3:4` 的二十四重根限制到公共指标 48、斜率 `1/3` 和三旋分布 `[7,1]`。`Simple.critical` 用 `Value.pad` 复用四次分母的终端平方律，证明八个单根轨道的 `P²/Q` 在第 19 阶首次非零。`Moment.forbid` 用单中心极点界排除该情形。三模块构建和五项公理检查通过。第 30 条仍缺 `[7,1]`，未计入整条排除。
- [DoubleThirteen.Remainders](../J2/DoubleThirteen/Remainders.lean) 第 50 条按文稿 §4.11 处理共轭十三重根。已核验 `exclude`，在 14、21 次的首行上，二至四阶主子式若全零，则有至多一次的公共分母使余式次数至多 9，与归一化后平方差立方恰为十次矛盾。只用多项式除法，公理检查通过。下一步用反向的 10、2、2 三组重数证明主子式消失。
- [DoubleThirteen.Board](../J2/DoubleThirteen/Board.lean) 第 50 条的 `Board.impossible` 及三公理检查通过。二次换元后用权 `(-2,4)` 和 `(2,1)` 读正反面。反向按十重和两处二重分开，二至四阶主子式的第 90、150、220 项都为零，正向的雅可比给出二次源。下一步从路径证明两个权界和反向首行的根重数。
- [DoubleThirteen.Ready](../J2/DoubleThirteen/Ready.lean) 第 50 条原路径已导出 `ready`，两处十三重根共用一个二次式，终斜率为 5/2。`positive_bound` 核验换元后正向权界，`Ready.jacobian` 核验源项，三者都只依赖三个标准公理。仍需把最高次齐次部分代入二次式读出反向的重数。
- [ThreeEights.Reduction](../J2/ThreeEights/Reduction.lean) 第 9 条的末端消元已核验。`no_cancel` 对三份七重角同时选特征 17 的约化，利用共同首项的五次方形式把两个射比降到五次，再用 `z = x(1+x)` 与 `w = t(1+t)` 消去位置三次式。只依赖三条标准公理。尚需从路径给出位置、共同首项和三个留数之和为零。
- [ThreeEights.End](../J2/ThreeEights/End.lean) 第 9 条已排除。母面第 51 格同时传到三处七重加单根的第 17 格，清分母后得 `3315 * D^5 * G₁₄ = -2048 * J * u`。母面第 13 格留数和为零，单点无贡献。由位置六次式和上述五次消元得矛盾。`J2.ThreeNinetyEight.track9` 通过独立构建和三公理检查。本表只余第 30 条。

## 399 次的进度
- [区间入口](../J2/ThreeNinetyNine/Last.lean)已汇总五条路径，`J2.MinBad.le_three_hundred_ninety_eight` 和 `J2.jc2_399_of_398` 通过 2833 项构建和三公理检查。已从 398 次定理推出 `J2.jc2_le_399`，参见[导读](lean-399.md)。
- [Ratios](../J2/ThreeNinetyNine/Ratios.lean) 第 1–3 条由 `FullClass.ratio` 和 `read_ratio` 排除。三条分别用第 14、5、4 行，局部泰勒权次数为 2、2、1，允许重中心数为 1、3、2。前两条用一次余式，第三条用二次余式。均已单独编译和检查公理。
- [Ten](../J2/ThreeNinetyNine/Ten.lean) 第 4 条在 `Q³/P⁴` 的第 4 行用 3 次权，得到终角五次根的第 2 项消失，和 `SevenTen.Certificate.nonzero` 的 `nu` 矛盾。已编译并检查公理。当时剩下第 5 条需处理两个四旋五重根轨道或一个五重根轨道和三个双根轨道，参见 §5.89。
- [Five399.Balance](../J2/Five399/Balance.lean) 第 5 条的母边二次权总留数在第 8 层为零，较轻各根在这一层各自为零。对五重根用终角四次方公式，得到四旋轨道振幅和为零及显式四次方。`Five399.balance` 通过构建和三公理检查。下一步由此强制恰有两个五重轨道，并将位置关系送入母边方程。
- [Five399.Orbit](../J2/Five399/Orbit.lean) 已强制有两个五重轨道。若位置为 a,b，余下首一二次式为 L，则由第 8 层得 a²L(a)+b²L(b)=0。母边方程给出不依赖常数项的四阶展开。`Balance.position`、`orbit_jet` 通过构建与三公理检查。下一步按 L 是否有重根提取前四个系数并消元。
- [Five399.End](../J2/Five399/End.lean) 对余下重根或两个单根分别使用前四个系数与位置关系，两个线性组合均给出 (ab)³ = 0，和两位置非零矛盾。`J2.ThreeNinetyNine.track5` 已覆盖三种候选，2629 项构建及三公理检查通过。399 次路径表已全部排除。

## 392–395 次的进度
- [区间入口](../J2/ThreeNinetyFive/Last.lean) 汇总 12 条路径。`J2.jc2_395_of_391` 和 `J2.MinBad.le_three_hundred_ninety_one` 已构建并通过三公理检查。合入总入口还需要 391 次定理。
- [DoubleAngle](../J2/ThreeNinetyFive/DoubleAngle.lean) 第 4 条已排除，`track4` 单独构建和公理检查通过。`Q⁴/P⁶` 第 17 格给出两个零矩，三个二重根的 `x³ F'(x)` 互异，终角的二次关系至多允许两个值。
- [ThreeOrbit](../J2/ThreeNinetyFive/ThreeOrbit.lean) 第 3 条已排除。`Q⁴/P⁵` 第 26 格的三个零矩覆盖整组三旋三重根，取根式的第 2 项并用终角第 5、6 项排除零权。`track3`、`track4` 复跑和公理检查通过。
- [TriplePair](../J2/ThreeNinetyFive/TriplePair.lean) 第 8 条已证明若三个三重根上 `W/L` 只取 `u` 与 `6u` 两值，选择两个同值点，从母方程的两次求导得到七次方程，交换两点后用 Bézout 恒等式排除。`Triples.pair` 单编和公理检查通过，仍须从零矩和时钟方程导出比值条件。
- [Triples](../J2/ThreeNinetyFive/Triples.lean) 第 8 条已排除。由直达幂商第 9 格的两个零矩得到三个三重根，另有三个单根。`TripleClock` 从时钟及 5:7 的终角定律推出两个比值，接上 `pair`。`track8` 单编和公理检查通过。
- [SevenRows](../J2/ThreeNinetyFive/SevenRows.lean) 第 5 条复用 320 次 `SevenEight` 的 7:8 终角表。特征 47 下，已证一次项非零，归一化源项被第 42 次 Frobenius 迭代固定，而四次式 `5r⁴−22r³+44r²−22r+5` 的根的四次幂不被固定。`Seventh.separate`、`fixed_lead`、`nonzero` 单编和公理通过。仍须代入母钟及零矩并提升。
- [SevenSource](../J2/ThreeNinetyFive/SevenSource.lean) 第 5 条的位置二次式 `X²+aX+b` 满足 `5a⁴−42a²b+98b²=0`。在共同的 47 进赋值下 `J/(u⁴(7v)¹¹)` 约化为非零不动点。`Seventh.point`、`conflict`、`equations` 单编及公理检查通过，待用零矩连接两点。
- [Sevens](../J2/ThreeNinetyFive/Sevens.lean) 第 5 条已排除。零矩迫使恰有两个三重根，两个权重互为相反数，归一化源项之比给出位置比的负四次幂，与 `SevenFrob` 矛盾。第 3、4、5、8 条合跑及公理检查通过。
- [ShortAngles](../J2/ThreeNinetyFive/ShortAngles.lean) 第 2 条在第 10 行取 `Q/P³` 的二次权，迫使终角平方根的第二项消失。`ElevenJet` 由 `generate250.py` 生成，模 23 消元只需约去首项的四次幂，内核已核验。单模块和公理检查通过。
- [Conjugate](../J2/ThreeNinetyFive/Conjugate.lean) 第 1 条已接入此前独立完成的 `TripleSeven.at392`，含普通角和偶角两种情形。指定模块和三公理检查均通过。
- [Ten](../J2/ThreeNinetyFive/Ten.lean) 的 `ThreeNinetyFive.track11` 排除第 11 条。十重根在平移后直达 4/3，`CubicPrime.minor` 从一次、四次权的非零振幅得到三阶主子式第 52 项非零，反向上界为 51。`CubicPrime.Crossing.sixteen` 也已验证 396–398 次第 34 条只缺 `Both K 16 37`。模块与关键引理公理检查通过。

- [幂商零矩](../J2/Poles/DirectCover.lean) `Poles.Direct.witness` 由公共直达斜率、轻根界和反端次数界提取 `Q^n/P^m` 的零矩，`Witness.complete` 在重数总和达到上界时给出位置多项式与各点权重。四个公共模块已单编并验公理。第 4 条先用 `m=6,n=4,i=17` 和两个零矩。
- [CubicPrime.Factor](../J2/CubicPrime/Factor.lean) 为本表第 11 条和 396–398 次第 34 条证明 4∶3 终角在素数 23、37 的统一分解。`factors` 提取两个一次因子，`different` 用收缩后重数上升排除重合，`model`、`shrink` 把候选压到低次共同因子 H。已单独构建并检查公理。后续要证 23 下三次根第 4、5 项和 37 下第 6、7 项分别非零，再接三阶子式。
- [CubicPrime.Lift](../J2/CubicPrime/Lift.lean) 的 `both23` 已证明十重根所需的两项振幅非零。`Shape.small` 和 `Shape.large` 分别给出模 23、37 的模型；前者由 `PairTest` 中四条二元证书覆盖，`lift` 提升到特征零。`no_first` 同时覆盖了模 37 的第一个一次因子为常数的情形。生成器 `tools/certificates/cubic_prime.py`，已构建并核验关键引理公理。
- [CubicPrime.Quadratic](../J2/CubicPrime/Quadratic.lean) 为 396–398 次表第 34 条处理第二个一次因子为常数的情形。模 37 在第 6、7 项分别解出二次余因子的最高系数，代回收缩方程的第 37、74 项。`pair37_rows` 和 `quad6/7` 通过构建及公理检查。三个一次因子的情形待接。
- [Sixfold392.Table](../J2/Sixfold392/Table.lean) 第 6、7 条已共用二次换元入口。第 7 条的六重根在 11/5 分为固定单根与五个共轭单根，固定端立即到达 19/6。`Input.table` 给出上界 24、28 的两行，平移固定端后每个单项满足 5i+19j≥19e，并保留从 x³⁸ 起的雅可比源。下一步在另一端提取根的前三项，再做消元。两条均未关闭。
- [Sixfold392.Balance](../J2/Sixfold392/Balance.lean) 第 7 条的两行首项均为二次式 y(y−a) 的幂乘非零标量。另一根处用 `Perturbed.reach` 得共同三次平移后的 6i+19j≥19e。`Wedge.layers` 控制第一非零层在两端的阶，`balance` 由第 3 层的 y 次数界证明两处三次平移相消。`Band.trim` 选择二次式 V 的常数，使首一 P−V⁶ 从 x⁵ 起。下一步将两行余项写成 V 和 y 的线性组合，直接比较雅可比系数。
- [Sixfold392.Strip](../J2/Sixfold392/Strip.lean) 已化为 `System`。记 V=quad，R=P−V⁶，S=6(Q−V⁷−zx⁴P)−7VR。两行余项从 x⁵ 起，`Band.built` 证明 R 和 S 分别由 `cells6` 的 17 项、`cells7` 的 23 项线性生成。每个单项满足两端所有次数界，已核验精确雅可比等式。下一步把等式按 V 和 y 一次列投影，比较高次系数。
- [Sixfold392.End](../J2/Sixfold392/End.lean) 第 7 条已排除。直接按二次式和 y 的一次列比较 27 次系数，消去 22 项，最后三式推出非零乘积为零。见[推导和读取方法](lean-sixfold392.md)。`ThreeNinetyFive.track7` 单模块构建通过，公理仅三项。第 6 条从 `Sixfold392.input5` 继续。
- [TriplePair392.Corner](../J2/TriplePair392/Corner.lean) 第 6 条的[两处三重根推导](lean-triplepair392.md)。以有限表的高次项为条件，核验反射、缩放、27 条系数式与顶层归一化。`Edge.normalize` 得五次式和两端初值，只用三公理。下一步消去前三层，另须从原分支得到有限表。
- [TriplePair392.Compare](../J2/TriplePair392/Compare.lean) 第 6 条的三组线性系统 `Lin1`、`Lin2`、`Lin3` 已逐行验证有理多项式证书。`EndData.first/next/flat/diff` 核验它们在两端及两端之差上的应用。下一步用 `ratio` 和第三层两格的结式证明两端同根。
- [TriplePair392.Mirror](../J2/TriplePair392/Mirror.lean) 第 6 条 `Edge.symmetry` 已由内核核验，仅三公理。特征零直接给出多项式证书，证明同根、同尺度并比较最后三对系数。还缺从原分支构造有限表，以及由对称性导出矛盾。
- [TriplePair392.Jac](../J2/TriplePair392/Jac.lean) 第 6 条从 `Sixfold392.Input 5` 已核验第一次分裂、两处 3/5 斜率、双根整除界、清分母的坐标和新雅可比等式。`coord f` 中 `f` 为笔记里 $-N$。待由 `Sixfold.Last.Test` 取得另一端次数界，展开有限表并取系数。
- [TriplePair392.Shape](../J2/TriplePair392/Shape.lean) 第 6 条 `TriplePair392.system` 已核验到两行首一多项式的 `Shape` 和雅可比 `op` 等式，仅三公理。远端 `Test 0` 使用平移后的首项比较，取得两行第 i 列次数上界 20+i、28+i。下一步在 $(X+1)^m(X-1)^n$ 基底展开并和 `Edge.symmetry` 对接。
- [TriplePair392.Expand](../J2/TriplePair392/Expand.lean) 第 6 条已证明 `Shape.expand`，用根重数和次数界按列展开，并由 `sites5/sites7` 核对 22、40 格精确列表及首格。待证 `op` 的系数读取和对称性的矛盾。
- [TriplePair392.End](../J2/TriplePair392/End.lean) 第 6 条已排除。`slot_op` 通过两线性因子的齐次变换读取行列式，顶层系数为 $a/128$。`Edge.symmetry` 推出两行在同时取负下不变，强制右端一次系数为零。`ThreeNinetyFive.track6` 独立构建及三公理检查通过，见[推导](lean-triplepair392.md)。本表只余第 9、10、12 条。
- [Fourteen392.Eight](../J2/Fourteen392/Eight.lean) 第 9、10、12 条同在 14 次首列。`input` 证明前两条的公共指标为 91，最后一条为 63，普通次数可同时降至 42、56。指标 91 时，四重根在第 16 阶无贡献，第 18 阶检测权在该根的值。八重根在第 16 阶通过三重覆盖读出五重根第 39 阶，由 `ThreeSixty.QuinticCert.pole` 检测。三模块已构建，下一步用至多二次的权隔开各点。
- [Fourteen392.Pair](../J2/Fourteen392/Pair.lean) 第 9、10 条已排除。次数界让权为 1 的第 16 阶总留数消失，轻根到第 18 阶仍无贡献，故八重根不可能存在。每个四重根用其余四重根的一次因子之积作权，次数至多二，第 18 阶同样矛盾。`track9`、`track10` 已单独构建并通过三公理检查。表内只余第 12 条，从 `Fourteen392.input` 指标 63 的十二重根继续。
- [Fourteen392.Trace](../J2/Fourteen392/Trace.lean) 第 12 条已由 `Column.twelve` 归约到 `Face 3 4 2 5 12`，只可能有单根与四重根且至少有一个单根。`Twelve.trace` 得到第 0–4 个留数矩为零，`Trace.cube` 核验单根处的三次律。两模块已单独构建。下一步在全单根时模 29 约化，正权类含 11 个单根和 2 个补点。含四重根的情形仍需另证。
- [Fourteen392.Project](../J2/Fourteen392/Project.lean) 第 12 条全单根分支的正权类已核验为 11 个单根加 2 个补点。`descend` 把五个矩及三次律传到剩余域。`Project.project` 用三条模幂余式证书给出只取中心点的多项式组合。下一步证明 11 点的规范式，并把这三步串起来。
- [Fourteen392.Pure](../J2/Fourteen392/Pure.lean) 第 12 条的全单根情形已排除。`Twelve.four` 只依赖三条标准公理。正权类中的两个补点化为 ±12，`eleven_unique` 定出 11 个单根。对三个偶次矩取两次弗罗贝尼乌斯像，由 `Project.project` 单独取出中心点，和三次律矛盾。仍余一个或两个四重根的情形，尚不能计作整条排除。
- [Fourteen392.Sum](../J2/Fourteen392/Sum.lean) 第 12 条若只有一个四重根，`Twelve.move` 平移到原点后，`Twelve.sum` 已证 `v i ^ 3 = (Orbit360.mass u i) ^ 4` 且 `FivePairs.Quartic (2*(∑ i ∈ u, v i)^3)`，其中 `u` 为八个单根。下一步模 29 保留近组的 5 或 7 个单根。试算表明 7 个近单根均可用域次数矛盾，5 个时一个例外需取四次弗罗贝尼乌斯的迹。
- [Fourteen392.Near](../J2/Fourteen392/Near.lean) `Twelve.group` 与 `Group29.reduce` 已把单四重根分支的留数和方程约到正权类的 5 或 7 个单根。`compare_powers` 同时估计所有近点的因子，容许远点组成总权零的类。接下来用 `Group29.close.signed` 的分子恢复近组的位置方程。
- [Fourteen392.FormRows](../J2/Fourteen392/FormRows.lean) 第 12 条的单四重根情形。约化后近处的单根、附加点数只能是 (5, 2) 或 (7, 5)，对应首一多项式 `F, G` 满足 `18FG + 3XF'G - 2XFG'` 为常数。将 `G` 的次高项归一到 1 或保留零值，已核验两套系数方程。下一步在特征 29 下消元，结合留数和的四次方程排除这两种分布。
- [Fourteen392.FiveSites](../J2/Fourteen392/FiveSites.lean) 第 12 条单四重根的 (5, 2) 近点分布已排除。`Support.five` 利用常数项非零排除零归一化，再分线性、二次两支。前者的留数均被四次 Frobenius 固定，后者的单根位置均被十次 Frobenius 固定，均与角四次方程冲突。`noFive` 仅依赖标准三公理。余下 (7, 5) 已递推到 `RowsSeven.solve`，需做四个方程的消元。两个四重根的情形另计。
- [Fourteen392.SevenSplit](../J2/Fourteen392/SevenSplit.lean) 第 12 条单四重根的七点情形。`nonflat` 排除了次高项为零的分支。对次高项为一的分支，`sat6`、`sat19` 逐次用常数项非零消元，`span` 及 `split` 已核验参数 b 满足 1、6、7、10 次四个因子之一。仍需把根坐标方程分别投影到单变量并核验 Frobenius 周期。
- [Fourteen392.Double](../J2/Fourteen392/Double.lean) 第 12 条的单四重根情形已完全排除。`noSeven` 对 1、6、7、10 次因子分别从范数得到单根位置的第 6、18、42、50 次 Frobenius 固定性，与角方程矛盾。`Twelve.double` 已把十二重点归约到四重根 0 和另一个非零四重根，公理检查仅有标准三项。下一步使用总次数 12 和 `single` 得到四个单根，处理这最后一种分解。
- [Fourteen392.Twin](../J2/Fourteen392/Twin.lean) 第 12 条双四重根。`Twelve` 补齐由 `Cluster.top` 传下的两条次数界，已重编译经过 `Double` 的依赖链。`Twelve.twin` 同时缩放两输出及所有根，在 0 和 1 各有一个四重根，其余单根集 `u` 恰有四个元素，保留五条留数约束。下一步做第一变分原函数和双点的角展开。
- [Fourteen392.CommonFourth](../J2/Fourteen392/CommonFourth.lean) 第 12 条双四重根。`Twin.polynomial` 把第一变分写成两点共用的次数至多 6 的多项式 H。`Twin.normal` 消掉前三阶差，`Normal.fourth` 给出第四阶差为同一个常数乘 f 的十次幂。两模块已单独构建。接下来在 0 和 1 处各取角展开，用这两个公共量和五条留数方程连接。
- [Fourteen392.Duet](../J2/Fourteen392/Duet.lean) 第 12 条双四重根。`Normal.duet` 同时给出两处角展开和五条留数方程，第一变分共用次数至多 6 的 S，第四阶共用 c。四单根的立方律及平移引入的二项式系数均已核对。模块构建通过且定理仅三公理。下一步按首角正规化两点，消元到各阶系数的线性关系。
- [Fourteen392.Jet4](../J2/Fourteen392/Jet4.lean) 第 12 条双四重根。`Panel.normalize` 给出各自的四次角，`panel_solution` 给出不依赖 H 的输入行。`Jet.solved4` 已在特征零下用整数线性组合模四次角消到第四阶，证书分块核验通过。读取线性结果见后续 `JetRead`。
- [Fourteen392.Joined](../J2/Fourteen392/Joined.lean) 第 12 条双四重根。`Jet.law` 已读出 0 至 4 阶线性关系，`Duet.prepare` 给出同尺度的 `Prepared`。A 在 0 处归一，h=A(1)，η 为正规化换标的比值。未知 S（次数至多 6）、d 和常数项 t 共九个坐标，两个 `LinearJet` 的四条 `first` 加上代入 `ratio` 后的五条 `moment` 对这些坐标线性。`mir` 输入是单根倒数与四次加权留数。两定理仅三公理。下一步用 `Good.projective` 统一缩放 t、d 和 S 后约到 29，接两种位置方程。消元证书及读出由 [脚本](../tools/certificates/generate392_jet.py) 生成。
- [Fourteen392.JoinedMod](../J2/Fourteen392/JoinedMod.lean) 第 12 条双四重根。`Joined.project` 已证明可以把九个坐标一起缩放到 29 的剩余域，仍保留非零解 `Compatible`。各局部角的 J 为单位，`uDiv` 五个分母均非零。下一步在 29 位确定两重的近单集合，证明归一化 A 和 `mir` 的特化，再对位置消元。
- [Fourteen392.Chord](../J2/Fourteen392/Chord.lean) 第 12 条双四重根。`Twin.group` 将 29 位分为同组 1 单 5 补或 3 单 8 补两型。`Paired29.chord` 保留近单根的实际立方幅、位置和五个矩，已构建且仅三公理。远端可能有 2 单 3 补的总权零组，故 `Paired29.far` 证明带 (i−1)⁻⁴ 的乘积为小量，不要求无权质量为小量。接下来保留同组位置多项式的常数分子方程。
- [Fourteen392.Positions](../J2/Fourteen392/Positions.lean) 第 12 条双四重根已由 `Twelve.paired` 归约为如下两个剩余域问题（仅三公理）。在特征 29，给定 `Chord V Y R j`，令 L = sites V Y，须排除 `V.card=1` 与 `Positions 1 5 L`，或 `V.card=3` 与 `Positions 3 8 L`。`pairedForm` 给出位置分子恒定且非零。下一步用反序缺项消去补点多项式，再把公共方程和立方律消至矛盾。
- [Fourteen392.PlaceRows](../J2/Fourteen392/PlaceRows.lean) 第 12 条的两种位置方程已消去补点多项式。`Place.Single.data` 取一次式的常数项得到六次关系，`Place.Three.data` 取三次式的三个系数得到三条关系。两者构建通过且只用三项标准公理。下一步核验三元消元，再用 `Chord.joint` 和近单根立方等式排除两个分支。
- [Fourteen392.PlaceResult](../J2/Fourteen392/PlaceResult.lean) 第 12 条双四重的位置消元完成。`Place.three` 证明三次式的一次项系数满足 81 次首一方程，并显式恢复另两个系数。`Place.single` 给出单点六次首一方程。生成脚本复跑逐文件一致，两条定理单独构建及公理检查通过。仍须排除带两个角、相对九次尺度和单根立方幅的线性系统。
- [Check.Lanes.QuotientSeries](../J2/Check/Lanes/QuotientSeries.lean) 为第 12 条新增特征 29 商运算检验。`Rep.mul` 核验商余关系，`Rep.unit` 用逆元见证非零，`Rep.derived` 可验无重根，均只用三项标准公理。试算将另一角取为首角的四种 Frobenius 像。令 b 为 `Place` 的一元参数、z 为首角，选 `(η*(b+z))^9` 分离位置和首角。两分支分别得到 24 和 324 次首一多项式。矩方程取序 1,0,3,2,4，初步试算八组的主元和最终条件都可逆。仍待生成证书和接回 `Chord`。
- [Fourteen392.Charts](../J2/Fourteen392/Charts.lean) 第 12 条八组一元参数都已通过内核检验。`rotation` 列出第二角，`Chart.cover` 用 `Dense.triples` 和参数式导数的逆元证明全覆盖，`chart10` 至 `chart13` 各有 24 个参数，`chart30` 至 `chart33` 各有 324 个参数。`(η*(b+z))^9` 满足相应首一式后，直接在 `D.plan 9` 核验线性方程。覆盖和最后一项证书的公理检查通过，矩阵与三次幅的核验仍待做。
- [Fourteen392.Amplitudes](../J2/Fourteen392/Amplitudes.lean) 第 12 条已证明前八坐标的无除法消元 `solve_ok`，以及最后一行的必要条件 `Amps.zero`。三个幅的立方在位置三次商中取初等对称式，先消掉原幅的第二对称式，再按原幅乘积的立方关系取范数。单点直接取立方。两项公理检查通过。接下来把 `Chord.simple` 和 `Joined` 分别接到这两个引理。
- [Fourteen392.Actual](../J2/Fourteen392/Actual.lean) `Place.positions` 将位置证书还原为实际首一多项式。`amps_one`、`amps_three` 分别由 `Chord.simple` 推出 `Amps`，其中实际幅是 `Y⁻⁴ R`。三项公理检查通过。
- [Fourteen392.LocalRows](../J2/Fourteen392/LocalRows.lean) 末行的 `OnShape.residue` 已核验。`Mix` 保留八个待消坐标、齐次坐标和五个带系数的矩。`LocalRows` 从 `Laws` 生成特征 29 下的局部方程，证明原式化简、线性组合和商运算代入。`read_u`、`mix_u`、`rep_u` 等的公理检查通过。下一步用移位系数与卷积构造九行矩阵。
- [Fourteen392.System](../J2/Fourteen392/System.lean) 第 12 条的 `Joined_rows` 将两处 `AtRoot` 和五行矩条件转成九行，并已证明对任意非零解，主元乘积非零时有 `Joined_block` 给出的末行关系。两者独立构建与公理检查通过。用 `system p u z w h h⁻¹ η` 计算，其中 `u=p.c⁻¹`。下一步验证此矩阵在商中的值。
- [Fourteen392.Block](../J2/Fourteen392/Block.lean) 第 12 条八份九行证书均已单独构建通过，最大一组采样约 3996 MiB。`Trial.eliminate` 已验证主元乘积和末行两份逆元足以排除 `Joined` 的非零解。该定理和末组证书公理检查通过。下一步用 `Chart.cover` 和 `Chord.joint` 给出 `Trial.eliminate` 的全部输入，再把矛盾接回 `Twelve.paired`。
- [Fourteen392.Last](../J2/Fourteen392/Last.lean) 第 12 条已排除。`Place.chord_false` 由八份证书排除特征 29 下的两种位置。`Twelve.false` 接回特征零，`ThreeNinetyFive.track12` 关闭整条路径。两者构建通过，公理仅三项。本表 12 条至此均已排除。

## 390–391 次的进度

第 11 条已排除，390–391 次的 15 条均已通过。`ShortFinish` 用 $F_6=F_1-F_2-F_5$ 及 $x_0=2F_0+F_1+3F_3+3F_5-F_7$ 得出 $1=0$。`ShortEliminate` 接回 `Conditions`，`Eleven.Last` 对外仅导入 `Path.Witness`，防止 `Local.Beyond` 和 `Local.Outward` 公开的 `Tall.right_rotate` 冲突。已核验 `Short.Profile.impossible`、`Lifted.no_seven`、`Conditions.impossible` 和 `J2.ThreeNinetyOne.track11` 均只用标准三公理。下文按时间倒序保留各次推导记录。

七次幂的第三响应高列已通过 `ShortUpper` 增量构建，`Short.Fine.sample.outer_linear`、`Short.Profile.direction`、`Short.Sixth.upper`、`Short.Sixth.columns` 均仅用标准三公理。接下来用中列确定第三响应公因子的缩放，再用两侧列和八行变分表消元。

指数 7 的 [`Short.Fine.refined`](../J2/ThreeNinetyOne/Eleven/ShortRefined.lean) 证得按速度幂缩放后的前五项和间距可在 7 的尺度比较。增量构建 3293 项和四个关键定理的公理检查通过。余下需要控制第三响应的三个高列，才能使用已经核验的八行表。详细接手位置在[分支记录末尾](lean-eleven390.md)。

指数 7 的 [`Short.Window.triangular`](../J2/ThreeNinetyOne/Eleven/ShortTriangular.lean) 已将两组第二响应的比较化为前三项的三个条件，增量构建 3288 项和四个定理的公理检查通过。假设中的三个差仍须从高列和比例常数的界导出。后续公用的第一组未知数改用原四次根按速度缩放后的前五项，见[分支记录末尾](lean-eleven390.md)。

指数 7 的 [`Short.Profile.solid`](../J2/ThreeNinetyOne/Eleven/ShortSolid.lean) 已证第二响应的比例常数为整元，外因子及其四次根第 1–6 项均为 7 的倍数。增量构建 3281 项通过，五个关键定理仅用标准三公理。接下来按各项次数除以速度的相应幂，证明更强的整除性。390 次仍缺矛盾。

指数 7 已核验到 [`Short.Profile.bands`](../J2/ThreeNinetyOne/Eleven/ShortBlock.lean)。内因子四次根在模主理想 (7) 下每七项只有前三项可能非零，且比例固定。增量构建 3276 项通过，四个关键定理仅依赖标准三公理。接下来比较第二响应的重复列和三阶误差，见[分支记录末尾](lean-eleven390.md)。尚未排除第 11 条。

指数 7 的归一化内形状已唯一。`Short.profile` 输出 `Profile`，两因子形状、$7/v^{21}$ 余 1、外偏差比 $v^5$ 更小均已核验。增量 3272 项通过，`Solve.finish`、`Full.form`、`Stage.renormalize`、`profile` 仅三个标准公理。接下来从[笔记末段](lean-eleven390.md)的七重根导数估计继续。390 次第 11 条仍开放。

`ShortMean` 增量 3262 项通过，`Common.narrow`、`Stage.fifth`、`Fifth.low`、`Fifth.mean` 仅三个标准公理。共同比较已得到第五阶界和内因子的三条低列方程。下一步用缩放后的三次式方程消元，先看[笔记末段](lean-eleven390.md)。

指数 7 已验证共同尺度、两组低列和均值的齐次性，以及相隔七项的重复公式。`ShortGraded` 与 `ShortRestore` 各自通过，`Stage.zoom`、`Graded.mean`、`Echo.second/third`、`Parallel.extract` 仅三个标准公理。下一步把它们和前三组重复式合并。

指数 7 已由 `Short.stage` 归约到 `Stage`，含归一化后的 `Red O v 0`、`Red O z 0`。`ShortVelocity` 增量构建 3252 项通过，`Roots.high`、`velocity`、`stage` 仅三个标准公理。下一步按[笔记第 4 步](lean-eleven390.md)比较第二低列和外偏差。仍未排除指数 7。

指数 7 的 `Short.Edge.root` 和 `Short.Edge.rows` 已证外因子的一阶响应表。3244 项构建及公理检查通过。接下来将四张表和内因子叠加，先排除 `V,Z` 非零。见[外因子的响应表](lean-eleven390.md#外因子的响应表)。

指数 7 的 `Short.prepare`、`Split.inner`、`Split.roots` 已证，先归一化七次因子，再选尺度。两部分的四次根乘积与 `h` 一致到第 54 项。3241 项构建及三处公理检查通过。下一步计算外因子四次根的一阶偏差，见[分离七次因子](lean-eleven390.md#分离七次因子)。

指数 7 的 `Short.Frame.cubic` 已证，得到 `P Q² = R⁷` 及三次式 `R` 与 `Q` 的微分方程，源项非零。3239 项构建和两处公理检查通过。接下来分离常数项为 1 的七次因子，控制第二、第三响应的高端和低端。详见[第 11 条笔记](lean-eleven390.md)。

390 次第 11 条，指数 7 的 `Short.Frame.nonzero` 已证，`7δ²¹` 的余数非零。3237 项构建及三处公理检查通过。下一步将 `5D_X(fg²)` 方程的七倍项除 7，利用 `Good.contract_power_euler` 和 `Good.contract_mul_power` 得压缩后的三次式方程。详见[指数 7 后续试算](lean-eleven390.md)。

指数 7 已建立 [ShortScale](../J2/ThreeNinetyOne/Eleven/ShortScale.lean) 的 `Short.Frame`，见[第 11 条笔记末尾](lean-eleven390.md)。已核验共同尺度与源项系数，接着用非零根处分出的首一因子证明 $7δ^{21}$ 余数非零。后续低项消元尚在试算阶段。

**390 次第 11 条现只剩指数 7。** [`ThirteenOne`](../J2/ThreeNinetyOne/Eleven/ThirteenOne.lean) 的 `Lifted.no_thirteen` 和 `Conditions.one_shape` 已通过 3298 项构建及标准三公理检查。指数 13 的双极点由第 42、43、51 行的第二阶比较排除。下一步从 `Septic.normalize (tall:=false)` 和[第 11 条笔记](lean-eleven390.md)的指数 7 段继续。

指数 13 的双极点已推进到 [`Dual.Far.Frame.slopes`](../J2/ThreeNinetyOne/Eleven/ThirteenDualFarSlopes.lean)，剩下两种倒数比例，下一步用第 42、43、51 行的下一阶项排除。3232 项构建和公理检查通过。

指数 13 的双极点情形已有 [`Dual.Stage.not_bounded`](../J2/ThreeNinetyOne/Eleven/ThirteenDualQuartics.lean)，排除两个倒数乘 $δ^2$ 都整的情况。3227 项构建与标准三公理检查通过。下一步按[第 11 条笔记末尾](lean-eleven390.md)对至少一个不整的情形分两次读首项。

390.11 的 `Dual.Stage.axis` 在两个倒数乘 $δ^2$ 均整时把根的方向约束为第二轴，继续做该轴加权放大。见分支笔记末尾。

390.11 指数 13 双极点 `Dual.adjust` 已证明七阶比较的无条件结论，见 `ThirteenDualStage`。接着在 `Stage` 下做乘子倒数的大小比较。

390.11 双极点已从实际 `Setup` 接入参考根比较，`ThirteenDualApply` 通过。继续证明 `Fold.Frame` 中根的缩放差 `H` 是 `ray`。

390.11 双极点参考根的比较引理 `Dual.Compare.same`、`remainder`、`cross` 已通过。下一步把实际 `Setup` 接到这些引理上。

390.11 的 `ThirteenDualTable` 已在 `Dual.Bound` 下核验 60 个参考展开式。继续证明实际根和参考根在同一精度下一致，详见分支笔记末尾。

390.11 指数 13 双极点分支的七变量截断检查器已通过，见 `ThirteenDualRead`。接着验证 42 个主方程的参考根。仍未排除此分支。

`Thirteen.Fold.choose` 已证明平移缩放与根差缩放可同时取到，三组余数至少有一个非平凡。3196 项增量构建和公理检查通过。下一步在该尺度上用两组响应行和均值条件约束根的前两阶。

指数 13 的双极点分支推进到 `Thirteen.Fold.order` 与 `Thirteen.Fold.pure`。已内核核验七阶系数的平移、回卷及三次幂空段约束。尚须接回指定尺度的根形及二阶系数，详见 [第 11 条笔记](lean-eleven390.md)末。3195 项构建与四条主要定理的公理检查通过。

指数 13 的双极点分支已证 `Thirteen.Setup.coupling`。记 `y = z/u²`，则 `y*c⁻¹ = d*h₆⁷ + 7a`，其中 `d` 的余数为 4 且 `a` 整。结合 `Setup.resonance` 给出的 `y*e⁻¹/7` 余数为 4，下一步控制扰动尺度。3189 项构建通过，公理检查仅标准三项。具体试算路线及待验证之处记在 [390 第 11 条笔记](lean-eleven390.md)末。完整次数仍为 389。

指数 13 的双极点分支已由 `ThirteenResonance` 推出 $z\ne0$、$z/(7u^2 e)$ 余数为 4 和两行交叉等式。见 [双极点笔记](lean-eleven390.md#双极点下的两条共振行)。3185 项构建和公理检查通过。继续用交叉等式控制第七项，尚未排除该分支。

指数 13 的 [ThirteenChord](../J2/ThreeNinetyOne/Eleven/ThirteenChord.lean) 已通过，`Setup.both_poles` 得 $c,e$ 都有极点。现仅余 $U=V\ne0,Z=0$ 的双极情形。见 [390 第 11 条](lean-eleven390.md) 末尾，接下来对这个情形比较两列的高阶项。

指数 13 的 [ThirteenSyncBase](../J2/ThreeNinetyOne/Eleven/ThirteenSyncBase.lean) 已通过。`Setup.base` 把 `Setup` 送入等速比较，`Setup.pole` 证明第一个乘子 $c$ 必有极点。还需处理第二乘子 $e$ 为整元或也有极点的情况。

指数 13 等速方向的 [ThirteenSyncProject](../J2/ThreeNinetyOne/Eleven/ThirteenSyncProject.lean) 已通过。`Sync.scale` 同时支持初次缩放和乘子余数为 3、2 时的二次缩放。62 个坐标缩为 16 个，保留 21 行响应。接下来在剩余域处理乘子，先做整元情形。

390 第 11 条，`Thirteen.Setup.diagonal` 已排除指数 13 的第一、第三种方向，只剩 $U=V\ne0,Z=0$。`ThirteenDiagonal` 构建及三项标准公理检查通过。第 98 项的 18 权证书、生成命令及等速方向试算见[分支笔记](lean-eleven390.md)。指数 7 和 396 次第 30 条也仍未排除。

指数 13 的第一、第三种方向，`ThirteenSevenOnly` 已核验只余 $c\ne0$，`Seven.mixed`、`Seven.reduce`、`Residual.vanish`、`Seven.only_c` 均只依赖三项标准公理。接下来用分段刷新和第 98 项在 18 权消去 $c$。

指数 13 七坐标的四个低权组合、每组三次式的六个取值及插值证明已核验，见 `ThirteenSevenForms` 到 `ThirteenSevenCubic`。下一步接回 `Window.link`，先消两个平方再消去共同的 $rs$。完整次数仍为 389。

390 第 11 条指数 13 的第一、三种速度方向已核验到 `ThirteenSevenPoles`。`Seven.scale`、`Seven.upper`、`Seven.Off.pair`、`Seven.poles` 均只依赖三项标准公理。21 权层已得首组乘子倒数、第二个坐标和全部根系数误差的放大余数为零。下一步核验低权和第 98 项，详见[分支笔记](lean-eleven390.md)。

390 第 11 条指数 13 的七坐标 46 行表已逐项核验，`ThirteenSevenApply` 构建通过，`Seven.apply_row`、`Seven.full`、`Seven.Control.frame` 只依赖三项标准公理。下一步构造真实系数的加权放大，先取前 37 行再接其余行。仍有三个速度方向，试算和已证范围见[分支笔记](lean-eleven390.md)。

七坐标截断读取已核验。第一、三种方向的完整试算方案见[分支笔记](lean-eleven390.md)末段，下一步做 46 维矩阵，先核对相应生成器的输出。

`07fcd9de` 之后新增 `ThirteenCenter`、`ThirteenMean`、`ThirteenDirections`。`Setup.directions` 已核验指数 13 的三种剩余速度方向，见[分支笔记末段](lean-eleven390.md)。继续比较两组响应，尚未闭合指数 13。

`ThirteenBeta` 已核验 `Thirteen.Window.beta_zero`，指数 13 的 $(3A+2B)Z\ne0$ 已排除。第 98 项的核验过程见[分支笔记](lean-eleven390.md)末段。下一步结合 `Window.origin` 的均值方程处理 $(3A+2B)Z=0$。完整次数仍到 389。

`ThirteenLower` 已把 $(3A+2B)Z\ne0$ 的情形降至最后一个坐标。下一步在 `ThirteenFrame` 的六权层读取第 98 项。此处尚未涉及 $(3A+2B)Z=0$。

五变量比较已核验 47 行、左逆和两条较低权重的投影，见 `ThirteenTableApply` 和 `ThirteenPair`。接下来先做局部坐标和 `Good.weighted` 的缩放，再将窗口接入 `Jet.apply_row`。注意 $7b$ 非零余数在此处仍是假设。

指数 13 的五变量截断读取和赋值界已存于 `ThirteenJet` 至 `ThirteenFrame`，`Jet.eval`、`Jet.Control.frame` 仅依赖标准三公理。仍须生成并核验实际系数和投影，先处理 $7b$ 为单位的情形。

指数 13 已经由 `Thirteen.window` 归一化两个乘子。`ThirteenInitial` 的 `Window.integral`、`Window.beta` 和 `Window.poles` 及 `window` 已单独构建并核对标准三公理。详见[分支笔记末段](lean-eleven390.md)。仍须排除指数 7、13。

`Thirteen98`、`ThirteenRoot` 和 `Thirteen.setup` 已通过受限构建及公理检查，取得指数 13 的 55 项根形和第 98 项恒等式。初步试算中 $A=1+X$，当两列高项同时消失且 $h_1$ 固定时，根的一阶自由方向为 $A^{38}X^2,A^{39}X^2,A^{40}X^2,A^{40}X^3,A^{40}X^7$。第 98 格对最后一种微扰出现非零三次项。下一步要先证明两个乘子的界，处理低端响应退化的例外。

已排除指数 21。`SepticTwo` 构建通过（3149 项），`Septic.Deep.impossible`、`Lifted.no_twenty_one`、`Conditions.two_shapes` 只用标准三公理。第 11 条还剩指数 7 和 13，尚不能合并 391 次。下一步先看指数 13，可复用 `Septic.simultaneous`、`TangentRows`、`Cut.coordinates`。原稿 §5.79 附加了较早系数消失的条件，引用前先核对现有假设。

`SepticBlockZero` 及其依赖构建通过，核心定理仅用标准三公理。已证明高阶矩阵前 68 行及第 0、6 坐标消失，有极情形第 4 坐标也消失。下一步代入 `Joint.flat_joint` 得到 15 行尾部约束。

`SepticBlockProof` 和 `SepticBlockRules` 已通过构建及公理检查。指数 21 的高阶展开表共 104 行，下一步给出实际缩放并由 `Deep` 推出矩阵关系，分第二乘子整和有极两种情况消元。

`SepticSeries` 到 `SepticFrame` 已构建并查过 `Series.Control.frame`、`Series.eval` 的公理。`Septic.deep` 新增 `high2/7` 的余数。`docs/lean-eleven390.md` 末节记录了合并两次高阶消元的缩放。下一步生成并证明公共 61 列表，然后再按第二乘子有无极分支。

`Septic.deep` 已把 `F = L(1)^21` 直接归约到 `Deep`，构建和三公理检查通过。已核验 `7/p^14`、速度和间隙的比值及第一乘子余零。尚未排除指数 21。下一步做 `7p^5` 及 `7p^7` 两轮高阶消元。参考列和下一轮试算值已写入 `docs/lean-eleven390.md` 末节。

`SepticEntries` 已完成 6 组残余线性消元证书，`integral`、`first_pole`、`second_pole`、`second_zero`、`double_pole` 均已构建且只依赖标准三公理。下一步用 `Joint.project2`、`project3`、`joint` 将 `Slice.reduce` 给出的坐标代入 `Slice.Relations`，再推得第一乘子余零及 `7/p^14` 的余数。

`SepticSlice` 的 `Septic.Slice.reduce` 已通过单模块构建和标准三公理检查。指数 21、`V=Z=0` 的 58 个量降至 14 个坐标，见 `docs/lean-eleven390.md` 末节。下一步把 `Joint.project2`、`project3` 和 `joint` 接到这 66 行投影，按两个乘子有无极分情况消元。指数 7、13 及 396 次最后一条仍未闭合。

修改 `Lifted` 后已重建 `SingleThree` 和 `SepticGapEnd`（3,111 项）。`SepticJointReduction`、`SepticProjection`、`SepticFourthOrder`、`SepticExtend` 已核验双退化分支的比例消去、三项高阶修正和后六项余数，相关公理检查通过。下一步把特征 7 一阶方程投影到 14 个坐标，分别处理两个乘子有极或为整的情形。

`SepticResidual` 和 `SepticJoint` 已核验第 12 至 17 项的六条联合等式。`Septic.simultaneous` 恢复归一化后的全部 25 条响应式，四项公理检查通过。下一步用这些等式消去指数 21 的双退化分支，系数和下标约定见 `docs/lean-eleven390.md`。

为指数 21 的双退化分支补回联合方程。`Lifted.origin` 保留 `Conditions`，`Septic.from_origin` 恢复四次幂的前 55 项和两尾项的共同非零源。`SepticJoined` 和 `TangentDirection` 已重建，六个入口的依赖只有标准三公理。下一步核验第 12 至 17 项的联合系数等式。变更 `Lifted` 后仍须重建 `SepticGapEnd` 和 `SingleThree`。

- [SepticGapEnd](../J2/ThreeNinetyOne/Eleven/SepticGapEnd.lean) 由六个自由坐标恢复第三组响应比例，`Septic.Gap.zero` 已证指数 21 必有 $V=Z=0$。3090 项增量构建和七条公理检查通过。下一步对 $U\ne 0$ 归一化，比较同时退化的两组响应。

- [SepticTallEnd](../J2/ThreeNinetyOne/Eleven/SepticTallEnd.lean) 已证指数 21 必有 $V=0$，两组高项若同时符合 `Septic.Pattern` 则矛盾。3082 项增量构建和五条公理检查通过。余 $V=0$ 的两种情形及指数 7、13。

- [SepticPattern](../J2/ThreeNinetyOne/Eleven/SepticPattern.lean) 为指数 7、21 完成第七项归一化和 $V\ne 0$ 时两组响应的比例约化。3067 项增量构建、`Septic.normalize`、`directions`、`patterns` 公理检查通过。下一步先做指数 21 的两列消元，尚无新增整条路径排除。

**390 次第 11 条只余指数 7、13、21。** [SingleThree](../J2/ThreeNinetyOne/Eleven/SingleThree.lean) 的 `Conditions.three_shapes` 已通过 3094 项增量构建、七条定理的公理检查。见[排除指数 11](lean-eleven390.md#排除指数-11)。接下来从 `Lifted` 的方程筛另外三种根形。

**390 次第 11 条已排除双因子型，余指数 7、11、13、21。** [SingleFour](../J2/ThreeNinetyOne/Eleven/SingleFour.lean) 的 `Conditions.four` 已通过 3089 项增量构建，五条关键定理公理检查通过。下一步为指数 11 型排除 `Small O true true`，等速双因子型的矩阵和缩放见[笔记](lean-eleven390.md#等速方向的多参数检查器)。

390 次第 11 条的两种一次因子根形均只剩等速情形。`SingleBundle` 等四个模块已核验多参数打包与截断规则。下一步见[等速方向笔记](lean-eleven390.md)，先做双因子型的比较矩阵。

`Single.equal` 已排除指数 11 及双因子型的二次剩余方向，两个根形各仅余 `Small O plain true`（$v=1,U=1,Z=0$）。`SingleEqual` 3081 项增量构建、两份 50 阶证书及五条公理检查通过。下一步攻两型的等速方向。其余指数 7、13、21 尚未处理，整体仍余五个根形。

`Single.no_flat` 已排除指数 11 与双因子型的 $U=0$ 方向，`Single.two` 余 `Small O plain true` 和 `Quadratic O plain`。`SingleNoFlat` 3074 项增量构建、两张 53 阶左逆及五条公理检查通过。下一步研究 $U=1,V=0,3+Z-Z^2=0$ 的二次剩余方向。根形数仍为五。

一次因子三类的通用检查器 `SingleExpansion`、`SingleCollect`、`SinglePrune`、`SingleScale` 已通过构建和公理检查。$U=0$ 的 `SingleFlat` 两张 53 列表仍在分段验算，不计作排除。稀疏展开不宜用单个 `decide +kernel` 处理整表。

`Single.branches` 已将指数 11 和双因子型分别归约到三类 65 行方程。详见[一次因子](lean-eleven390.md#负-49-的一次因子)。`SingleNormal` 3064 项增量构建、六个定理公理检查通过。下一步消去 `Small O plain false`，再试 `Small O plain true` 及 `Quadratic`。完整次数仍为 389，`Conditions.five` 的五型均未因此删除。

`SingleMean`、`SingleThird` 已核验一次因子型所需的方向限制 `Single.active`。若根的前六项与 $1+X$ 一致，第三组高端首项非零、次项为零，则 $VZ=0$ 且 $U,V$ 至少一个非零。3060 项增量构建和三条公理检查通过。下一步把指数 11 和双因子型归一化到这些假设，计算均值缺项的限制。

`Lifted.nonzero` 已补入 $u\ne0$。`TangentEnd` 重建 3058 项通过，`Conditions.five` 重查只用标准三公理。先推进 $i=11$ 及双因子型，两者均有 $F=L_1^7 L_b^4$，$b=1$ 或 $-2$。

指数 3 和 17 已排除。`TangentEnd` 通过 3058 项增量构建。`Tangent.mean_eq`、`second_rows`、`third_rows`、`normal`、`Lifted.no_sixth`、`Conditions.five` 均只用标准三公理。第 11 条还余 $i=7,11,13,21$ 和 $L_1^7 L_{-2}^4$。下一步从 `Conditions.five` 逐型分析有限行的主项和初式。完整次数仍为 389。

`TangentCompare` 通过 3053 项增量构建，`Tangent.Normal.impossible` 及 `Tangent.Rules.all_rows` 已审公理。原式与 `Normal` 的联系现已补齐。

指数 3 与 17 的共同尺度判据已构建。`Tangent.Tracks.mul` 和 `Tangent.checked_kernel` 只用标准三公理。`TangentRows`、`TangentTable` 给出有限系数运算和参考方向。`TangentThree`、`TangentSeventeen` 分别通过 3050 项增量构建，两个 `trivial_kernel` 定理均只用标准三公理。脚本 `tools/certificates/generate390_tangent.py` 可重建两份证书。

正 98 型已排除。`Positive98` 的 3043 项增量构建通过，`DoublePlus.projective_system`、`projective_rank`、`Lifted.no_positive`、`Conditions.seven` 均只用标准三公理。这一步留下六个纯幂 $i=3,7,11,13,17,21$ 和 $L_1^7 L_{-2}^4$，接下来利用第二、第三组各自的尾项条件进一步排除。

`CubicRows`、`ProjectiveScale` 构建通过，`DoublePlus.near_front`、`near_tail`、`Basis.scale` 已查公理。取 $B,D$ 为 $dp,dq$ 的余数，$w$ 为 $p^3/q^2$ 的余数。下一步取出 $d^k/q^l$ 缩放后次数齐次的项，并验算矩阵。

`SeventhCongruence`、`CubicProducts` 已构建，`DoublePlus.root_forms`、`eval_deriv`、`eval_convolution` 只用标准三公理。非中心型改取 $e=5d/q^4$，先将六行化成关于 $p,q$ 的整系数和，再核验射影缩放后的余数和秩。

正 98 的中心型已排除。`NoCentral` 构建通过，`DoublePlus.central_rank`、`no_central`、`noncentral` 只用标准三公理。非中心型下一步用 $d$ 将 $p,q$ 射影化，取 $e=d/q^4$，核验前六行的约化。

`CentralSeven` 和 `ColumnLimit` 已构建，`DoublePlus.low_read`、`high_read`、`Visible.slots`、`DoublePlus.row_kernel`、`specialize` 通过三公理检查。中心型取 $d=e=1/7$，待验证五列的约化和无非零解。

正 98 中心型已经核验第二次修正 `secondPoly`。`CentralUnique` 构建通过，`DoublePlus.rows_correct`、`Chart.precision`、`read_power` 只用标准三公理。接下来对七的倍数次幂多保留一层，取 $n=1921,13447$ 读取 $h$ 和 $D(h^7)/7$。

`CubicCorrection`、`CentralRow`、`CentralHigh`、`Central` 已核验。`DoublePlus.Chart.first_correction` 给出 $(g-S)/7$，`Chart.central` 给出中心型 $p/7,q/7$ 的余数为 4、3。两定理与 `Chart.next_gap`、`Basis.next_row` 只用标准三公理。后续需用第二导数方程排除中心型和非中心型，见[接续笔记](lean-eleven390.md)。

正 98 型已由 `DoublePlus.normal`、`Chart.restrict` 得到中心和非中心两类，以及 $7\mid(g-S)$。`CubicNormal` 构建通过，与 `high_rest`、`next_power` 一起只用标准三公理。接下来在中心型计算 $(g-S)/7$ 的余数，再比较第 47、48 项。

`Conditions.eight` 完成第 11 条的分类。只剩 $F=(1+X)^i$（$i=3,7,11,13,17,21,22$）和 $F=(1+X)^7(1-2X)^4$。`Eight` 构建通过，`Response.minor_zero`、`TestRow.contact`、`Model.contact_parameter`、`Model.remnant` 与 `Conditions.eight` 只用标准三公理。四份二次因子的证书及解释均已内核核验。接续正 98 型 $i=22$。

正 98 型的 `CubicGap` 已构建。`DoublePlus.Basis.bound` 给出 $t^{21}$ 整除 $g-S$，与 `Basis.first`、`Basis.second`、`first_equations` 均通过标准三公理检查。尚需说明代入 $g$ 后第 47、48 项的初式仍成立，再处理中心和非中心情形。

`DoubleMinus.no_square` 排除了首行 $f$ 约化为 $(1+X)^2$ 的负 98 型。`Negative98` 模块已构建，`Response.visible`、`DoubleMinus.lifted`、`DoubleMinus.high` 和 `DoubleMinus.no_square` 经独立探针核验只用标准三公理。证明用到的两次整除及第 39–41 项见[第 11 条笔记](lean-eleven390.md)。

已核验 `Model.no_mixed`。第二方程的对数导数极点和第 98 项一起排除了混合型。`Response.clear`、`Mixed.exclude` 和该定理均只用标准三公理。接着处理二次因子和纯幂型。

`Conditions.lift` 通过特征 7 的射影约化得到 `Direction`，同时保留特征零的两组非零源方程。`Conditions.specialize`、`Response.scale`、`Lifted.scale` 一并通过单独构建和三公理检查。接续位置见[笔记](lean-eleven390.md)中的混合型和负 98 型。

2026-12-21 [第 11 条](lean-eleven390.md)的 `conditions` 已从 `Routed` 取得均值第 5 项的缺项条件和两组方程。`Coupled.second`、`Coupled.third` 保留函数和除过整数的导数，方便同时作射影约化。与 `symmetric_mean`、`reduce_rows` 一起通过构建及标准三公理检查。下一步核验 `Direction` 的特征 7 约化。

- [Parent](../J2/ThreeNinetyOne/Parent.lean) 由内侧原点的单根强制外侧公共指标为 42，与十重根及十五重根的分裂不相容。第 2、3、5、6 条通过单独构建和公理检查。第 1、4 条的四个五重根（含原点）见下。
- [Fives](../J2/ThreeNinetyOne/Fives.lean) 推广 [Small360](../J2/Small360/End.lean) 到 `v=1`，按外层次数的五分之一计算点数。四个点给出八阶行列式的第 116 格非零，反向次数至多 112。第 1、4 条已通过分支构建，前六条的公理检查均通过。
- [Single](../J2/ThreeNinetyOne/Single.lean) 第 15 条在第 62 项用 `singleVanishing` 选出五重根，再由 `NineTwelve.five_test` 推出非零，已过构建及公理检查。推广五重根引理后，总入口、389 次独立题面和 1,377 项公理检查均已复跑通过。
- [Thirteen](../J2/ThreeNinetyOne/Thirteen.lean) 第 14 条也可用 `singleVanishing`，指标改为 21。`OddAngle.thirteen` 去掉固定总重数 20 的限制后可直接用于总重数 25。分支构建及公理检查已过。
- [Quint](../J2/ThreeNinetyOne/Quint.lean) 第 13 条的第 30 项在三处对称点上消失。`quintFull` 由 `Orbit363.Rows` 的次数条件证明第二余式满次，`quintResidue` 得出终角的第一留数非零。已通过分支构建和公理检查，尚余第 7–12 条。
- [FourSplit](../J2/ThreeNinetyOne/FourSplit.lean) 第 12 条的四重根在第一步以斜率 3 分成三重根和单根。子面的第 18 项非零，回到母面是第 33 项。至多六个点的零矩与此矛盾。`Four`、`FourSplit` 构建和公理检查通过。余第 7–11 条。
- [Seventh](../J2/ThreeNinetyOne/Seventh.lean) 为第 9、10 条的三次与四次压缩终角给出共同的五条递推和归一化。`Seventh.double` 与 `Seventh.four` 均已编译并核对三公理。两式分别把留数七次幂乘局部首系数的四次幂、二次幂与源项联系起来，参数各满足一个显式五次方程。尚须处理两个轨道之间的相容性和全局矩。
- [DoubleRatio](../J2/ThreeNinetyOne/DoubleRatio.lean) 给出第 9 条两个双根轨道的矛盾。若母多项式为 `X*((X^3−a)*(X^3−b))^2`，则时钟方程强制 `3*a^2−7*a*b+3*b^2 = 0`。`Doubles.conflict` 用特征 11 下立方映射在候选权重上的显式逆排除二阶矩相消，编译及三公理检查通过。待接五个矩和轨道形状。
- [SeventhMoments](../J2/ThreeNinetyOne/SeventhMoments.lean) 给出第 9 条的五个零矩，强制六处双根及三次轨道分解。核函数为常数，两个轨道的加权留数相消，与 `Doubles.conflict` 矛盾。`track9` 已单独核对三公理。第 10 条可沿用 `Seventh.moments` 的一个零矩及 `Seventh.four`，剩下两个四重根的母方程。
- [FourResultant](../J2/ThreeNinetyOne/FourResultant.lean) 核验消去第 10 条两端四次式中一阶系数的整系数 Bézout 恒等式，得到 52 次多项式 `FourPair.constraint`，`consequence` 仅依赖三公理。待从母方程导出 `upper`、`lower`，再与两个 `Seventh.four` 终角比较。
- [FourRows](../J2/ThreeNinetyOne/FourRows.lean) 从两端四次式的八条方程导出 52 次约束，整式消元未除以可能为零的中间量。`FourPair.no_pair` 在特征 883 逐一核验 25 对终角参数，排除首系数比的平方等于负权重比的情形。`System.elim`、`no_pair` 三公理检查通过。下一步对两个四重根取齐次基，把时钟方程接到 `System`。
- [FourBasis](../J2/ThreeNinetyOne/FourBasis.lean) 完成第 10 条。唯一的零矩迫使两处四重根留数相反，余下四个单根。以两根处的线性因子为齐次基，时钟方程化为 `System`，由 `no_pair` 排除。`track10` 单独编译并核对三公理。390–391 次尚余第 7、8、11 条，优先比较第 8 条和 `Seven360.Cubic`、`ThreeHundred.SevenGap` 的母层。
- [SevenSide](../J2/ThreeNinetyOne/SevenSide.lean) 与 [Seven](../J2/ThreeNinetyOne/Seven.lean) 排除第 8 条。父面斜率 9/2，经过步长 3 的缩放，父面交换矩的第 47、50、53 阶分别给出子面三个第 4 阶零矩。用 `SevenGap.Isolated.exclude` 得到矛盾。`track8` 及 `Seven.SideChart.low` 已单独核对公理。剩第 7、11 条。
- [RatioSixth](../J2/ThreeNinetyOne/RatioSixth.lean) 排除第 7 条 (60,390)。对 Q/P⁶ 取测试多项式 (X−z)⁵X。[RatioPoint](../J2/ThreeNinetyOne/RatioPoint.lean) 用原平面次数界使二重原点到第 11 阶都没有贡献。[RatioTests](../J2/ThreeNinetyOne/RatioTests.lean) 在斜率 11/13 读出七重根，[RatioAngle](../J2/ThreeNinetyOne/RatioAngle.lean) 用压缩终角平方根的一次项非零得矛盾。`track7`、`Ratio.Point.origin_zero`、`Ratio.no_gap` 已单独核对公理。剩第 11 条 (312,390)，正面一个十一重根和原点单根，终角 1/2。
- [Eleven/Contract](../J2/ThreeNinetyOne/Eleven/Contract.lean) 及 [Pure](../J2/ThreeNinetyOne/Eleven/Pure.lean) 为第 11 条保留 49 倍格的欧拉方程，并在特征 7 排除非恒定的纯幂对 (t⁴,t⁵)。`Eleven.relation`、`Eleven.pure` 已核验公理。目标是从终角 5 f′g−4 fg′=λX⁴⁸、次数 22、27，证明 f 的四次根第 6、7 格不同时为零，用于排除反向早分裂。还要处理保持至零高和晚分裂。
- [Eleven/Orders](../J2/ThreeNinetyOne/Eleven/Orders.lean) 及 [Shapes](../J2/ThreeNinetyOne/Eleven/Shapes.lean) 已核验 `Model.shape`。49 整除每处 5i−4j，正负各至多一处。写 L=1+aX，M=1+bX，余部是 t⁴、t⁵。小行的额外因子可能为 L²²、L²、L¹³、L³ 或 L¹³M³。接下来核验四次根第 6、7 格，L¹³ 需再用收缩方程。
- [Eleven/Seventh](../J2/ThreeNinetyOne/Eleven/Seventh.lean) 及 `Quadratic`、`Plus` 合并五类，证明特征七下 `Model.detect`，即 `f^37` 的第 6、7 项不同时消失。正差 49 时两项为零给出 `t=1+4aX+2a²X²`，收缩方程的第 2 项回读原第 98 项，得 `20a^98=2a^98` 矛盾。三文件构建和关键定理公理检查通过。下一步用整化传回特征零的四次根，再处理反向分裂。
- [Eleven/Nonzero](../J2/ThreeNinetyOne/Eleven/Nonzero.lean) 用 `G/F` 在八阶截断中整化四次根，传回特征零的 `nonzero`。对 `Terminal 4 5 11 2 49` 和任一 `Jet 1 4 8 f s`，有 `s.coeff 6 ≠ 0 ∨ s.coeff 7 ≠ 0`。构建及公理检查通过。要继续把这两个系数与早分裂的零矩相接，保留整组不分、宽 5 分两组两种情况。
- [Eleven/Input](../J2/ThreeNinetyOne/Eleven/Input.lean) 和 `Support` 归一化正面为 `y^11(y+β)`，用 `Light` 跟踪原点单根。`Input.split` 把反向首分裂归为两类。晚分或整组都给 `TwoTen.Ten.Box` 一对，参数 `δ` 可以为零。早分的斜率只能是 2，首面有一个 24 重根。构建及公理检查通过。早分还需压低两组的支撑并求矩，晚分可用 `Five357.Pull` 的二次换元。
- [Eleven/Right](../J2/ThreeNinetyOne/Eleven/Right.lean) 借 [Local.Beyond](../J2/Local/Beyond.lean) 把双重整除从上半平面延拓到第一权重为正的所有方向。`Right.pure` 给出早分裂后、第二权重和第一权重之比在 (-1,2) 内接触 (48,24) 时只能有一个 24 重根。`Right.partner` 在 (1,-1) 传递另一分量的上界。构建及公理核验通过。
- [Eleven/Sweep](../J2/ThreeNinetyOne/Eleven/Sweep.lean) 与 `Windows` 将斜率 2 的两组各自平移到权重 (1,-1)。`Input.pair` 取出两条二次式 `a x²+b x+c`、`d x²+e x+s`，`d ≠ a`，在每条式子上平移后 `P,Q` 的上界为 24、30。编译及公理检查通过。接着反转权重 (1,2)，按宽 3 读 `Q/P` 及乘以两条线性因子之积的留数。
- [Eleven/Flip](../J2/ThreeNinetyOne/Eleven/Flip.lean) 和 `Interpolate`、`Mean`、`Vanish` 以 `test=(y−A(x))(y−B(x))` 同时读早分的两组。`Input.mean` 由权重 94 至 96 的三层求得 `6*(c+s)=-β`，其中 `c,s` 是两中心的常数项。`vanish` 给出 `Q/P` 第 6、7 格的零矩，`vanish_second` 给出 `test*Q/P` 第 7 格的零矩。四文件和公理核验通过。下一步在正面用单根的 `Light`、十一重的第一变分和 `nonzero` 得矛盾。
- [Eleven/Light](../J2/ThreeNinetyOne/Eleven/Light.lean) 及 `Signal` 已由 `Input.signal` 把早分裂的三个零矩在正面拼成两式。单根处的留数到第 7 项都为零，十一重根处得到 `Q` 的第 6 项与 `(test-C(c*s))*Q` 的第 7 项。检查通过且仅依赖三条标准公理。下一步缩放到终角，取第一变分。
- [Eleven/Site](../J2/ThreeNinetyOne/Eleven/Site.lean) 及 `Rows` 把十一重根压缩成 `Terminal 4 5 11 2 49`。`Site.moves` 给出第一变分场 `u+wX²`，`Input.quadratic` 已由原边首项证明 `43*β*w=4`。二者编译并验公理通过。
- [Eleven/Probe](../J2/ThreeNinetyOne/Eleven/Probe.lean) 及 `Read`、`Combine` 已完成第 11 条早分裂的矛盾。`Drift.separate` 积分分部后第二个矩的系数为 `245/258`，从而四次根第 6、7 项同时消失，与 `nonzero` 冲突。`Input.late` 只留下 `Box U 24 4 δ`、`Box V 30 5 δ`，含 `δ=0` 整组未分情形。编译及三公理检查通过。下一步研究二次变换 `Five357.Pull` 下的雅可比方程与单根条件。
- [Eleven/Quartic](../J2/ThreeNinetyOne/Eleven/Quartic.lean) 已推广 `Five357.Pull.scaled`，利用 `Box` 同时二次反演，再平移至两个位置的中点。`move_size` 给两表的纵次数上界 4、5 和总次数上界 26、32。`move_equation` 的右端为 `-J x^49 (y²-(δ/2)²x²)^4`，也覆盖 `δ=0`。受限编译及公理检查通过。
- [Eleven/Evaluate](../J2/ThreeNinetyOne/Eleven/Evaluate.lean) 由 `cleared` 和 `evaluate` 得到任意代数上的反演公式，`pull_border` 证明边界变成 `(1+βX)^r`。检查通过且只用标准三公理。
- [Eleven/Finite](../J2/ThreeNinetyOne/Eleven/Finite.lean) 经截断代入将单根的共同六阶平移传过反演。`Input.model4` 给出 `Model4 A B β ((δ/2)^2) (-J)`，包含两条边界、两个次数界、共同平移和雅可比方程。受限构建及三公理检查通过。下一步按纵幂取各行，利用平移后的方差和三阶中心矩。
- [Eleven/Layers](../J2/ThreeNinetyOne/Eleven/Layers.lean) 取得纵向四行 `Model4.layers`，`centered` 给出消去三次项后的三条整除式，`Model4.system` 收集为八个一元多项式的 `System`。检查均通过。下一步求解第一、第二变分，参数 `z` 是中点半差的平方。
- [Eleven/Resonance](../J2/ThreeNinetyOne/Eleven/Resonance.lean) 已解 `System.moves`。记 `D=X∂X`，各行的漂移算子为 `8(u+vX)(D-E)+i(5u+4vX)`，`43βu=-1`。五次式仅需先减去 `dX^6` 倍的四次式。`resonant` 在任意指定阶数扣除共振项。受限构建和公理检查均通过。下一步沿漂移消去第二、三行的混合项。
- [Eleven/Transport](../J2/ThreeNinetyOne/Eleven/Transport.lean) 建立漂移与括号的恒等式 `transport`。`System.tower` 消去 `dX^6` 倍数，`Tower.two` 和 `Tower.three` 分别将二、三行改成无低阶混合项的线性方程。源项均保留 `z` 的修正，编译及公理检查通过。下一步从反演读出四次式最高齐次部分 `f₂₂ x^22 (y²-zx²)^2`，以确定两条方程的首项。
- [Eleven/Quartic](../J2/ThreeNinetyOne/Eleven/Quartic.lean) 新增 `pull_high` 与 `Model4.leading`，从唯一贡献 26 次的原格取得 `a₂₃=t₂₅=0` 及 `p₂₄=-2z f₂₂`，已接入 `System`。重新构建到 `Tower.three` 并验公理通过。
- [Eleven/Lead](../J2/ThreeNinetyOne/Eleven/Lead.lean) `System.corrections` 两个修正行次数至多为 23、24。`System.reduced` 已消去伙伴行，得到 `θ(7,4;f,r)=7 J X^37 corrected₂` 与 `θ(6,4;f,l)=6 J X^31 corrected₃`，其中 `deg r≤38, deg l≤33`。编译与公理检查通过。`System.even,odd` 仍需用来消去低格的 `p,t` 并完成特征零排除。
- [Eleven/Critical](../J2/ThreeNinetyOne/Eleven/Critical.lean) `System.sharp` 利用 `6×22=4×33` 压掉第三变分第 24 项，两个修正行的次数均至多 23。编译并验公理通过。需要把 `System.even` 与 `System.odd` 用于两个修正行的低阶项。
- [Eleven/Root](../J2/ThreeNinetyOne/Eleven/Root.lean) 与 `Drive` 的 `System.power`、`System.driven` 已单编并核验公理。取 `h⁴ ≡ f (mod X^49)`，令 `d = drift 6 1 u v h`。模 `X^12` 前四行分别是 `h⁴,4h³d,6h²d²,4hd³`，两修正行分别是 `-4h³ drive₂`、`4h³ drive₃`。下一步用 `resonant` 把 `r,l` 超出次数上界的系数换成 `h⁷,h⁶` 的尾项。
- [Eleven/Tail](../J2/ThreeNinetyOne/Eleven/Tail.lean) `System.tails` 已单编并核验公理。`g ≡ h⁵ (mod X^49)`，二、三阶各得到 `Tail 7 37 38`、`Tail 6 31 33`，即十二格径向方程和超出界的全部尾系数约束。尚缺用这些条件做特征零消元。
- [Eleven/Root](../J2/ThreeNinetyOne/Eleven/Root.lean) `System.coupled` 从第三中心矩再提取第 12–17 项，得 `7h E₃ + 9 drift 12 0 u v (h E₂) ≡ 0 (mod X^18)`，单编和公理检查通过。详见[第 11 条的尾项笔记](lean-eleven390.md)，保留待解的特征零消元。

## 385–389 次的合并结果

[五条路径的证明导读](lean-389.md)列出入口及各阶段记录。第 5 条在 387 次，三处八重根的最后一种分裂使用特征 1789 的[三点消元](lean-387-jet.md)。

## 384 次的合并结果

[30 条路径的证明导读](lean-384.md)列出了各个入口。第 7 条用两个四十重水平推出临界点，第 25 条的[十五张图](lean-atlas384.md)全部排除，第 27 条利用半步终角的两次变分。第 21–23 条使用 [High384.End](../J2/High384/End.lean)。

## 复核范围和命令

2026-12-22 使用既有 Lake 缓存串行复核。分支合并通过 10,423 项构建，`J2.Degree404` 与 `J2` 通过 10,427 项构建。389、395、404 次独立题面、GD 和路径回归检查通过。加入域扩张引理和复数推论后，`J2.Degree404`、`J2.Field404` 与 `J2` 通过 10,441 项构建。两份 404 次独立题面、389 与 395 次题面、GD 和路径回归均复跑通过。带和不带 `module` 的文件仅用 `import J2` 即可使用代数闭域、一般域和复数域三个结论。`Checks/Axioms.lean` 的 1,529 个不同声明与输出逐项匹配，公理依赖均限于 `propext`、`Classical.choice`、`Quot.sound` 或其子集。主定理、405 次下界、域扩张的两个引理、一般域和复数域推论均只用这三条公理。

[392 次第 12 条的消元](lean-395.md#第-12-条的消元)在正常构建中通过，最初单独重放 `J2.Fourteen392.Eliminate` 时触及 5 GiB 保护线。将 `OnTable.solve` 的归纳提取为关于一般关系的 `solve_rel`，保持原陈述。重新构建后该模块重放通过，按启动器记录，进程树匿名内存与交换用量之和的采样峰值为 181.3 MiB。395 次入口、404 次总入口、395 与 404 次题面、一般域题面及 1,529 项公理清单均复核通过。

[315 次两处八重根](lean-319.md#另两种一般性约束)与 [360 次两处七重根](lean-360.md#第-117-条的主子式)共用 [`Minors.Table.order_of_entries`](../J2/Minors/Weights.lean)，先在任意矩阵大小下联系首项与主子式，再取八阶。`J2.Octuple.Eight`、`J2.Seven360.Pair` 此前单独重放触及保护线，改后分别通过，采样峰值为 169.3 与 185.5 MiB。两个通用引理及四个分支声明只用标准三公理。已重建 319、360 次入口（7,596 项）及 404 次和一般域总入口（10,441 项），复跑 319、360、389、395、404 次题面、一般域题面、GD、路径、两种总入口导入与 1,529 项公理检查，均通过。对照本次重建前后的 Lake 哈希，只有改动的三个模块的公开或私有编译结果发生变化，三者均已单独重放通过。

[345 次十阶主子式](lean-347.md#五个三重根)的 `Input.ten` 也先在一般阶数下比较首项和次数上界。原陈述不变，`J2.Twenty345.Minor` 单独重放的采样峰值由触及 5 GiB 保护线降至 158.8 MiB。`Input.sharp`、`Input.ten` 和 `Input.three_zero` 仅用三公理。347 与 404 次构建、两份次数题面、一般域题面及 1,529 项公理清单复核通过。与上一段构建相比，只有该模块的私有证明和编辑器信息变化。

288 次四重根的第 0 行仅用首项，第 1 行用到一次修正，第 2 行用到二次修正。[读取前三行](../J2/OuterFour/Contacts.lean)时显式用行多项式相等推出系数相等，[三次修正](../J2/MixedOrbit/Angular.lean)沿用这些等式。[一次修正的缩放](../J2/OuterFour/Truncation.lean)取未用的二次修正为零。原定理陈述不变。三个模块此前单独重放均触及 5 GiB 保护线，修改后依次为 179.6、189.6 和 183.6 MiB。三个系数引理及四个分支声明只用三公理。重建 293 次入口（5,213 项）和 404 次、一般域及总入口（10,441 项），复跑 293 与 404 次题面、一般域题面及 1,529 项公理检查，均通过。只有这三个模块的编译结果变化，均已单独重放通过。

**`J2.Degree404` 的 7,831 个仓库内模块已全部重放通过。** 用 `leanchecker --verbose` 分 262 批完成，成功日志与[编译文件清单](lean-404.md#逐模块复核)、源码递归导入逐项相符，无遗漏或重复。首行包括入口本身和全部仓库内依赖，其余各行统计两个入口之间新增的模块。

| 较早入口 | 后续入口 | 新增模块重放通过 |
| --- | --- | ---: |
| — | `J2.Degree111` | 208 / 208 |
| `J2.Degree111` | `J2.Degree143` | 189 / 189 |
| `J2.Degree143` | `J2.Degree164` | 194 / 194 |
| `J2.Degree164` | `J2.Degree188` | 274 / 274 |
| `J2.Degree188` | `J2.Degree209` | 194 / 194 |
| `J2.Degree209` | `J2.Degree224` | 279 / 279 |
| `J2.Degree224` | `J2.Degree239` | 218 / 218 |
| `J2.Degree239` | `J2.Degree251` | 228 / 228 |
| `J2.Degree251` | `J2.Degree255` | 273 / 273 |
| `J2.Degree255` | `J2.Degree278` | 208 / 208 |
| `J2.Degree278` | `J2.Degree284` | 182 / 182 |
| `J2.Degree284` | `J2.Degree287` | 140 / 140 |
| `J2.Degree287` | `J2.Degree293` | 418 / 418 |
| `J2.Degree293` | `J2.Degree300` | 359 / 359 |
| `J2.Degree300` | `J2.Degree339` | 962 / 962 |
| `J2.Degree339` | `J2.Degree347` | 255 / 255 |
| `J2.Degree347` | `J2.Degree359` | 175 / 175 |
| `J2.Degree359` | `J2.Degree360` | 627 / 627 |
| `J2.Degree360` | `J2.Degree374` | 212 / 212 |
| `J2.Degree374` | `J2.Degree379` | 203 / 203 |
| `J2.Degree379` | `J2.Degree384` | 615 / 615 |
| `J2.Degree384` | `J2.Degree389` | 197 / 197 |
| `J2.Degree389` | `J2.Degree395` | 667 / 667 |
| `J2.Degree395` | `J2.Degree404` | 554 / 554 |
| **合计** | | **7,831 / 7,831** |

最后一段含 [396 次第 30 条](lean-twentyfour396.md)所在的 61 个模块。总入口额外导入的 `J2.BaseChange`、`J2.Field404`、`J2.Trace.Fiber` 也已重放通过。[`J2.lean`](../J2.lean) 本身仅含公开导入，已通过总入口构建和两种导入检查。

单次执行 `leanchecker --fresh J2.Degree404` 时触及 5 GiB 保护线，未跑完。上述分批复核使用已编译的依赖，保留了 Lake 缓存。

在仓库根目录使用[受限构建命令](lean-memory.md)，按下列顺序串行复核。新检查文件沿用仓库的 `module` 格式。

```sh
python3 tools/lean_memory.py --wait lake build J2.TwentyFour396.End
python3 tools/lean_memory.py --wait lake build J2.ThreeNinetyEight.Last J2.FourOhFour.Only396
python3 tools/lean_memory.py --wait lake build J2.BaseChange J2.Field404
python3 tools/lean_memory.py --wait lake build J2.Degree404 J2.Field404 J2
python3 tools/lean_memory.py --wait lean -DautoImplicit=false Checks/Degree404.lean
python3 tools/lean_memory.py --wait lean -DautoImplicit=false Checks/Field404.lean
python3 tools/lean_memory.py --wait lean -DautoImplicit=false Checks/Axioms.lean
python3 tools/lean_memory.py --wait lean -DautoImplicit=false Checks/GD.lean
python3 tools/lean_memory.py --wait lean -DautoImplicit=false Checks/Paths.lean
python3 tools/lean_memory.py --wait lean -DautoImplicit=false Checks/Degree389.lean
python3 tools/lean_memory.py --wait lean -DautoImplicit=false Checks/Degree395.lean
```
