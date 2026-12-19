# Lean 证明交接

**主线已合并至 383 次。** 继续处理 [384 次的 30 条路径](../J2/ThreeEightyFour/Table.lean)。按单代理、串行构建继续，最终目标是 `J2.JC₂ 404 K`。

## 进度以次数定理为准

[总入口](../J2.lean)导出 [`J2.jc2_le_383`](../J2/Degree383.lean)。对特征零代数闭域，`J2.MinBad.three_hundred_eighty_four_le` 已给出 `384 ≤ Q.totalDegree`。下面的序号从各自路径表的第 1 条算起。角数取自 `cornerCases`，路径数取自 `afterNine`，同一角可以产生多条路径。

| 较大次数区间 | 候选角 | 已排除路径 / 表内路径 | 合并状态 |
| --- | ---: | ---: | --- |
| 378–379 | [38](../J2/ThreeSeventyNine/Cases.lean) | [32 / 32](../J2/ThreeSeventyNine/Table.lean) | 均在 378 次，已并入 [379 次定理](lean-379.md) |
| 380–383 | [12](../J2/ThreeEightyThree/Cases.lean) | [4 / 4](../J2/ThreeEightyThree/Table.lean) | 均在 380 次，已并入 [383 次定理](lean-383.md) |
| 384 | [44](../J2/ThreeEightyFour/Cases.lean) | [26 / 30](../J2/ThreeEightyFour/Table.lean) | 已排除第 1–6、8–10、12–24、26、28–30 条，余 4 条 |
| 385–389 | [23](../J2/ThreeEightyNine/Cases.lean) | [0 / 5](../J2/ThreeEightyNine/Table.lean) | 表已核验，路径待排除 |
| 390–391 | [35](../J2/ThreeNinetyOne/Cases.lean) | [0 / 15](../J2/ThreeNinetyOne/Table.lean) | 表已核验，路径待排除 |
| 392–395 | [15](../J2/ThreeNinetyFive/Cases.lean) | [0 / 12](../J2/ThreeNinetyFive/Table.lean) | 表已核验，路径待排除 |
| 396–398 | [54](../J2/ThreeNinetyEight/Cases.lean) | [1 / 52](../J2/ThreeNinetyEight/Table.lean) | [已排除第 37 条](../J2/ThreeNinetyEight/Index.lean) |
| 399 | [18](../J2/ThreeNinetyNine/Cases.lean) | [0 / 5](../J2/ThreeNinetyNine/Table.lean) | 表已核验，路径待排除 |
| 400 | [52](../J2/FourHundred/Cases.lean) | [2 / 35](../J2/FourHundred/Table.lean) | [已排除第 30、32 条](../J2/FourHundred/Index.lean) |
| 401–404 | [0](../J2/FourOhFour/Cases.lean) | [0 / 0](../J2/FourOhFour/Table.lean) | 已证明从 400 次到 404 次的归约 |

**384、404 次主定理均未完成。** 385–400 次共 124 条路径，已排除 3 条。396–398 次横坐标 84 的[七个角](../J2/ThreeNinetyEight/FortyTwo.lean)用显式分裂见证核验，其余分段见 [LateCorners](../J2/Sieve/LateCorners.lean)。401–404 次的空表已经由内核核验，[`J2.jc2_404_of_400`](../J2/FourOhFour/Last.lean) 将 404 次目标归约到 400 次。

## 384 次的独立成果

[`Sieve.to384`](../J2/ThreeEightyFour/Table.lean) 核验的是 `afterNine 384 384`。导入 [`J2.High384.End`](../J2/High384/End.lean) 后可用 [`High384.track21 g`](../J2/High384/TwentySix.lean) 和 [`High384.track22 g`、`High384.track23 g`](../J2/High384/TwentyThree.lean)。这三条的次数对均为 $(256,384)$。第 22、23 条的水平重数列分别为 `[88,4,4]` 和 `[88,8]`，对应的 `Routed` 参数相同，故可共用排除证明。

另有 [ThreeEightyFour 的 23 条路径](lean-384.md)已验证。[第 17 条](lean-384.md#第-17-条的十八重根) 的第四层变分和第八矩已接入 `track17` 并单独通过构建。

[第 11 条](lean-384.md#第-11-条的单五重根) 的 [QuinticStart](../J2/ThreeEightyFour/QuinticStart.lean) 已得到 `Quintic.Parent`。`QuinticLift` 的 `Parent.lift` 完成四种带权五次根提升，[QuinticMap](../J2/ThreeEightyFour/QuinticMap.lean) 将 $x^iy^j$ 换到 $(2i+3j-3m,i+j-m)$，$m=25,30$。[QuinticJac](../J2/ThreeEightyFour/QuinticJac.lean) 验证新括号右端为 $J Y^{27}$。[QuinticBalance](../J2/ThreeEightyFour/QuinticBalance.lean) 做两处归零，[QuinticAnchor](../J2/ThreeEightyFour/QuinticAnchor.lean) 证明只要第 3、9 行的第 1、3 项为零就矛盾。[QuinticBoard](../J2/ThreeEightyFour/QuinticBoard.lean) 已将这些条件归一为 `Board`，[QuinticHead](../J2/ThreeEightyFour/QuinticHead.lean) 验证 `Board.seed` 的首行次数、27 阶逼近和五个空格。[QuinticTaylor](../J2/ThreeEightyFour/QuinticTaylor.lean) 用二阶余项将 `Seed` 截到十二次的 `Window`，[QuinticScale](../J2/ThreeEightyFour/QuinticScale.lean) 完成伸缩并解出第 7、10 项。[QuinticInput](../J2/ThreeEightyFour/QuinticInput.lean) 用 `Check.SparseForm` 验证 `Window.rows` 的十个方程，[QuinticZero](../J2/ThreeEightyFour/QuinticZero.lean) 已排除首个非零项在二次的情况，并证明前两项全零时第 8、11 项也为零。`QuinticSixth` 已排除一次项为 1 而第六项为零。非零时 [QuinticRatios](../J2/ThreeEightyFour/QuinticRatios.lean)、[QuinticHomogeneous](../J2/ThreeEightyFour/QuinticHomogeneous.lean) 消去第 12、9、11、6 项，得到 `HomogeneousRows a b X w`。[QuinticBezout](../J2/ThreeEightyFour/QuinticBezout.lean)、[QuinticCharts](../J2/ThreeEightyFour/QuinticCharts.lean) 按 `X+a` 是否为零，用两份整数恒等式分别消元。[QuinticSpacing](../J2/ThreeEightyFour/QuinticSpacing.lean) 已核验 `Seed.spacing`，两个首行都只含三倍次。[QuinticStage](../J2/ThreeEightyFour/QuinticStage.lean) 的 `Board.finish` 已归约到前九行中某个奇数行的首行数据 `Profile` 和非零线性系统 `Layer`。[QuinticSpecialize](../J2/ThreeEightyFour/QuinticSpecialize.lean) 的 `specialize` 已在剩余域同时保留非常数首行和非零奇数行。[QuinticNormalize](../J2/ThreeEightyFour/QuinticNormalize.lean) 已证明在特征 43 能令三次项为 1，[QuinticCoordinates](../J2/ThreeEightyFour/QuinticCoordinates.lean) 已核验十四次式和各系数的理想成员证书，生成器为 `tools/certificates/generate384_quintic.py`。`QuinticModel` 把四张首行表表示成同一参数的多项式，`QuinticShort` 用奇行低阶零项缩短两式。[QuinticMatrix](../J2/ThreeEightyFour/QuinticMatrix.lean) 的 46 列按 16、19、4、7 分块，五份 `QuinticMatrix{1,3,5,7,9}` 的 230 个左逆恒等式都已通过。下一步证明各行作用为零，再用左逆排除第 11 条。另余第 7、25、27 条。

## 复核范围和命令

- 已通过 `J2.Degree383`、`J2` 构建、383 次独立题面和 1,336 条 `#print axioms` 检查，公理依赖限于 `propext`、`Classical.choice`、`Quot.sound` 或其子集。380 次第 1 条证明见[分支笔记](lean-octuple380.md)。
- `CommonRow.gap` 推广后 `J2/Seven360/{Side,Fourth}` 的四个旧文件已显式传入间距 1，连同 `J2.Degree383`、`J2.FourClusters.End`、`J2.ThreeTwentyThree.Halves` 的回归构建已通过。之后为第 5 条提取的 `J2.OneTwentyEight.nonzero` 已在 `J2.OneTwentyEight.End` 通过。合并时需重跑总入口和相关检查。
- 新会话在仓库根目录使用[受限构建命令](lean-memory.md)。先编译正在修改的模块。新增文件按库内惯例使用 `module`，导入需要的上游模块。尚未合并的路径需要显式指定构建目标。

```sh
python3 tools/lean_memory.py --wait lake build J2.ThreeEightyFour.First J2.ThreeEightyFour.Second J2.ThreeEightyFour.Eleven J2.ThreeEightyFour.Eight J2.ThreeEightyFour.Twenty J2.ThreeEightyFour.Double J2.ThreeEightyFour.Third J2.ThreeEightyFour.Fourth J2.ThreeEightyFour.Fifth J2.ThreeEightyFour.Sixth J2.ThreeEightyFour.Ninth J2.ThreeEightyFour.Nineteen J2.ThreeEightyFour.TwentyFour J2.ThreeEightyFour.Eighteen J2.ThreeEightyFour.TwentyNine J2.ThreeEightyFour.TwentySix J2.ThreeEightyFour.FourOrbitEnd J2.ThreeEightyFour.Thirty J2.ThreeEightyFour.Seventeen J2.High384.End J2.FourOhFour.Last
```

复核 380 至 383 次的四条分支和主定理时，依次运行以下命令。

```sh
python3 tools/lean_memory.py --wait lake build J2.ThreeEightyThree.Table J2.Octuple380.End J2.Nineteen380.Second J2.Sixteen380.End
python3 tools/lean_memory.py --wait lake build J2.Degree383 J2
python3 tools/lean_memory.py --wait lean -DautoImplicit=false Checks/Degree383.lean
python3 tools/lean_memory.py --wait lean -DautoImplicit=false Checks/Axioms.lean
```
