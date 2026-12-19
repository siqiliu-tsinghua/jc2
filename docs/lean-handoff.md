# Lean 证明交接

**主线已合并至 383 次。** 继续处理 [384 次的 30 条路径](../J2/ThreeEightyFour/Table.lean)。按单代理、串行构建继续，最终目标是 `J2.JC₂ 404 K`。

## 进度以次数定理为准

[总入口](../J2.lean)导出 [`J2.jc2_le_383`](../J2/Degree383.lean)。对特征零代数闭域，`J2.MinBad.three_hundred_eighty_four_le` 已给出 `384 ≤ Q.totalDegree`。下面的序号从各自路径表的第 1 条算起。角数取自 `cornerCases`，路径数取自 `afterNine`，同一角可以产生多条路径。

| 较大次数区间 | 候选角 | 已排除路径 / 表内路径 | 合并状态 |
| --- | ---: | ---: | --- |
| 378–379 | [38](../J2/ThreeSeventyNine/Cases.lean) | [32 / 32](../J2/ThreeSeventyNine/Table.lean) | 均在 378 次，已并入 [379 次定理](lean-379.md) |
| 380–383 | [12](../J2/ThreeEightyThree/Cases.lean) | [4 / 4](../J2/ThreeEightyThree/Table.lean) | 均在 380 次，已并入 [383 次定理](lean-383.md) |
| 384 | [44](../J2/ThreeEightyFour/Cases.lean) | [29 / 30](../J2/ThreeEightyFour/Table.lean) | 已排除第 1–24、26–30 条，余 1 条 |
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

另有 [ThreeEightyFour 的 26 条路径](lean-384.md)已验证。第 7 条的[两个四十重水平](lean-384.md#第-7-条的两个四十重水平)已排除。384 次只余第 25 条。

[第 11 条](lean-384.md#第-11-条的单五重根) 的 `ThreeEightyFour.track11` 已通过单独构建及公理依赖检查。

第 25 条是 (256,384) 的二十四重正角。[AtlasInput](../J2/ThreeEightyFour/AtlasInput.lean) 的 `Atlas.input` 已取得反向的非零平移、宽 3 的两侧次数界和原源。[AtlasChoices](../J2/ThreeEightyFour/AtlasChoices.lean) 已核验 11 种首次分裂选择，十二重和四重各有 3 种下一级选择。`first_list`、`dozen_list`、`four_list` 和 `input` 的公理检查已通过。[AtlasPositive](../J2/ThreeEightyFour/AtlasPositive.lean) 的 `separate` 把原路径分成六张整中心图与 `Remaining`（半步和四旋的五种首分）。二十重终角使用同层的单根和 `forced_grid`，另三种重数直接迫出 1/3 终角。整中心的 23、20、17、11 重分别给 `Atlas.System n` 的 n=8、7、6、4。二三次折回、`System.middle` 和 `System.model` 已构建并核对公理。[AtlasEight](../J2/ThreeEightyFour/AtlasEight.lean) 通过 `Discriminant.Sixteen.exclude` 排除 n=8 的三图，已构建、公理检查通过。证书由 `tools/certificates/discriminant.py` 的 `generate(8)` 产生。下一步处理 n=4 的十三旋、n=6 和 n=7 的长角及 `Remaining`。整条尚未排除。

## 复核范围和命令

- 已通过 `J2.Degree383`、`J2` 构建、383 次独立题面和 1,336 条 `#print axioms` 检查，公理依赖限于 `propext`、`Classical.choice`、`Quot.sound` 或其子集。380 次第 1 条证明见[分支笔记](lean-octuple380.md)。
- `CommonRow.gap` 推广后 `J2/Seven360/{Side,Fourth}` 的四个旧文件已显式传入间距 1，连同 `J2.Degree383`、`J2.FourClusters.End`、`J2.ThreeTwentyThree.Halves` 的回归构建已通过。之后为第 5 条提取的 `J2.OneTwentyEight.nonzero` 已在 `J2.OneTwentyEight.End` 通过。合并时需重跑总入口和相关检查。
- 新会话在仓库根目录使用[受限构建命令](lean-memory.md)。先编译正在修改的模块。新增文件按库内惯例使用 `module`，导入需要的上游模块。尚未合并的路径需要显式指定构建目标。

```sh
python3 tools/lean_memory.py --wait lake build J2.ThreeEightyFour.First J2.ThreeEightyFour.Second J2.ThreeEightyFour.Eleven J2.ThreeEightyFour.Eight J2.ThreeEightyFour.Twenty J2.ThreeEightyFour.Double J2.ThreeEightyFour.Third J2.ThreeEightyFour.Fourth J2.ThreeEightyFour.Fifth J2.ThreeEightyFour.Sixth J2.ThreeEightyFour.Ninth J2.ThreeEightyFour.Nineteen J2.ThreeEightyFour.TwentyFour J2.ThreeEightyFour.Eighteen J2.ThreeEightyFour.TwentyNine J2.ThreeEightyFour.TwentySix J2.ThreeEightyFour.FourOrbitEnd J2.ThreeEightyFour.Thirty J2.ThreeEightyFour.Seventeen J2.ThreeEightyFour.Quintic J2.ThreeEightyFour.Half J2.ThreeEightyFour.Triad J2.High384.End J2.FourOhFour.Last
```

复核 380 至 383 次的四条分支和主定理时，依次运行以下命令。

```sh
python3 tools/lean_memory.py --wait lake build J2.ThreeEightyThree.Table J2.Octuple380.End J2.Nineteen380.Second J2.Sixteen380.End
python3 tools/lean_memory.py --wait lake build J2.Degree383 J2
python3 tools/lean_memory.py --wait lean -DautoImplicit=false Checks/Degree383.lean
python3 tools/lean_memory.py --wait lean -DautoImplicit=false Checks/Axioms.lean
```
