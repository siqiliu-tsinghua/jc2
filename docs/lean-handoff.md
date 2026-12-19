# Lean 证明交接

**主线已合并至 383 次。** 继续处理 [384 次的 30 条路径](../J2/ThreeEightyFour/Table.lean)。按单代理、串行构建继续，最终目标是 `J2.JC₂ 404 K`。

## 进度以次数定理为准

[总入口](../J2.lean)导出 [`J2.jc2_le_383`](../J2/Degree383.lean)。对特征零代数闭域，`J2.MinBad.three_hundred_eighty_four_le` 已给出 `384 ≤ Q.totalDegree`。下面的序号从各自路径表的第 1 条算起。角数取自 `cornerCases`，路径数取自 `afterNine`，同一角可以产生多条路径。

| 较大次数区间 | 候选角 | 已排除路径 / 表内路径 | 合并状态 |
| --- | ---: | ---: | --- |
| 378–379 | [38](../J2/ThreeSeventyNine/Cases.lean) | [32 / 32](../J2/ThreeSeventyNine/Table.lean) | 均在 378 次，已并入 [379 次定理](lean-379.md) |
| 380–383 | [12](../J2/ThreeEightyThree/Cases.lean) | [4 / 4](../J2/ThreeEightyThree/Table.lean) | 均在 380 次，已并入 [383 次定理](lean-383.md) |
| 384 | [44](../J2/ThreeEightyFour/Cases.lean) | [24 / 30](../J2/ThreeEightyFour/Table.lean) | 已排除第 1–6、8–10、12–16、18–24、26、28–29 条，余 6 条 |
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

另有 [ThreeEightyFour 的 21 条路径](lean-384.md)已验证。第 20 条已核验。[第 30 条的十二重根](lean-384.md#第-30-条的十二重根) 已排除指标 72 和指标 56 下全部两三重根分裂，尚余三个三重根加三个单根，或四个三重根。首个奇数行在三重根处的带权贡献已由 [TwelveWeight](../J2/ThreeEightyFour/TwelveWeight.lean) 的 `Column.contribution` 算出。`Column.sharp_third` 给出三次变分多项式至多二次，`Column.later` 在四三重根时控制第五和第七行。[TwelveMask](../J2/ThreeEightyFour/TwelveMask.lean)、[TwelveOuter](../J2/ThreeEightyFour/TwelveOuter.lean) 和 [TwelveTests](../J2/ThreeEightyFour/TwelveTests.lean) 已借两侧轻根弧消去母表带权贡献。`Column.tests` 对第 5、7 格给五次测试权，第 9、11 格给七次测试权，`Column.moments` 已得到四三重根时的有向矩方程。[TwelveSeven](../J2/ThreeEightyFour/TwelveSeven.lean) 的 `Moments.seven` 已证明七次测试时变分全零，[TwelveMean](../J2/ThreeEightyFour/TwelveMean.lean) 与 [TwelveLegendre](../J2/ThreeEightyFour/TwelveLegendre.lean) 的 `Moments.quartic` 已证明五次测试如有非零方向则节点多项式平移后为 `legendre d e`，其中 `d ≠ 0`。[TwelveBinomial](../J2/ThreeEightyFour/TwelveBinomial.lean) 和 [TwelveQuartic](../J2/ThreeEightyFour/TwelveQuartic.lean) 从平方差推得四次母的两式 `Gaps`，[TwelveNoDirection](../J2/ThreeEightyFour/TwelveNoDirection.lean) 用有理恒等式排除非零方向，`Column.odd_rows` 已证四个三重根时两表第 1、3、5、7 行全零。[TwelveEven](../J2/ThreeEightyFour/TwelveEven.lean) 的 `Column.even_table` 进一步排除了全部奇数行。下一步按[偶表笔记](lean-384-even.md)将 `Column.even_pair` 代入 `Attached.invariants`，推出 $D$ 六次、$2F$ 八次。

接下来推进第 30 条指标 56，另余第 7、11、17、25、27 条。

## 复核范围和命令

- 已通过 `J2.Degree383`、`J2` 构建、383 次独立题面和 1,336 条 `#print axioms` 检查，公理依赖限于 `propext`、`Classical.choice`、`Quot.sound` 或其子集。380 次第 1 条证明见[分支笔记](lean-octuple380.md)。
- `CommonRow.gap` 推广后 `J2/Seven360/{Side,Fourth}` 的四个旧文件已显式传入间距 1，连同 `J2.Degree383`、`J2.FourClusters.End`、`J2.ThreeTwentyThree.Halves` 的回归构建已通过。之后为第 5 条提取的 `J2.OneTwentyEight.nonzero` 已在 `J2.OneTwentyEight.End` 通过。合并时需重跑总入口和相关检查。
- 新会话在仓库根目录使用[受限构建命令](lean-memory.md)。先编译正在修改的模块。新增文件按库内惯例使用 `module`，导入需要的上游模块。尚未合并的路径需要显式指定构建目标。

```sh
python3 tools/lean_memory.py --wait lake build J2.ThreeEightyFour.First J2.ThreeEightyFour.Second J2.ThreeEightyFour.Eleven J2.ThreeEightyFour.Eight J2.ThreeEightyFour.Twenty J2.ThreeEightyFour.Double J2.ThreeEightyFour.Third J2.ThreeEightyFour.Fourth J2.ThreeEightyFour.Fifth J2.ThreeEightyFour.Sixth J2.ThreeEightyFour.Ninth J2.ThreeEightyFour.Nineteen J2.ThreeEightyFour.TwentyFour J2.ThreeEightyFour.Eighteen J2.ThreeEightyFour.TwentyNine J2.ThreeEightyFour.TwentySix J2.ThreeEightyFour.FourOrbitEnd J2.High384.End J2.FourOhFour.Last
```

复核 380 至 383 次的四条分支和主定理时，依次运行以下命令。

```sh
python3 tools/lean_memory.py --wait lake build J2.ThreeEightyThree.Table J2.Octuple380.End J2.Nineteen380.Second J2.Sixteen380.End
python3 tools/lean_memory.py --wait lake build J2.Degree383 J2
python3 tools/lean_memory.py --wait lean -DautoImplicit=false Checks/Degree383.lean
python3 tools/lean_memory.py --wait lean -DautoImplicit=false Checks/Axioms.lean
```
