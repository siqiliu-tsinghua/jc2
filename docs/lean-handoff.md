# Lean 证明交接

**主线已合并至 383 次。** 继续处理 [384 次的 30 条路径](../J2/ThreeEightyFour/Table.lean)。按单代理、串行构建继续，最终目标是 `J2.JC₂ 404 K`。

## 进度以次数定理为准

[总入口](../J2.lean)导出 [`J2.jc2_le_383`](../J2/Degree383.lean)。对特征零代数闭域，`J2.MinBad.three_hundred_eighty_four_le` 已给出 `384 ≤ Q.totalDegree`。下面的序号从各自路径表的第 1 条算起。角数取自 `cornerCases`，路径数取自 `afterNine`，同一角可以产生多条路径。

| 较大次数区间 | 候选角 | 已排除路径 / 表内路径 | 合并状态 |
| --- | ---: | ---: | --- |
| 378–379 | [38](../J2/ThreeSeventyNine/Cases.lean) | [32 / 32](../J2/ThreeSeventyNine/Table.lean) | 均在 378 次，已并入 [379 次定理](lean-379.md) |
| 380–383 | [12](../J2/ThreeEightyThree/Cases.lean) | [4 / 4](../J2/ThreeEightyThree/Table.lean) | 均在 380 次，已并入 [383 次定理](lean-383.md) |
| 384 | [44](../J2/ThreeEightyFour/Cases.lean) | [19 / 30](../J2/ThreeEightyFour/Table.lean) | 已排除第 1–6、8–10、12–16、19、21–24 条，余 11 条 |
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

另有 [ThreeEightyFour 的 16 条路径](lean-384.md)已验证。第 24 条已核验。第 18 条的 [TripleColumn.input](../J2/ThreeEightyFour/TripleColumn.lean) 已由四个零矩归约到两种情形。令 $A$ 为三重根的首一位置多项式，次数 $n$ 只能为 5 或 6，轻根多项式 $H$ 的次数为 $20-3n$。插值分子 $T$ 非零且次数小于 $n-4$。`Model` 给出角的二次关系与原母钟，`Mother.primitive` 给出额外的原函数关系。[TripleVariation](../J2/ThreeEightyFour/TripleVariation.lean) 的 `Face.flat` 已核验。一次整体修正使 $x^5∣Q^3-P^4$ 后，末角第一变分两项都为零。[TripleCorrection.corrected](../J2/ThreeEightyFour/TripleCorrection.lean) 已在原点为单根时用 $Q-\lambda x^4P$ 实现整体修正，保留 `Poles.Data`。[TripleFlat.terminal](../J2/ThreeEightyFour/TripleFlat.lean) 已将 `Face.flat` 接到三重根。[TripleSquare](../J2/ThreeEightyFour/TripleSquare.lean) 的 `Terminal.early` 消掉平方商第 0 至 9 格，`Terminal.tenth` 将在节点处取零的权归约到导数与末角二阶系数的乘积。[TripleShade](../J2/ThreeEightyFour/TripleShade.lean) 已核验二阶系数 $tv^2$，其中 $3t^2-6t+1=0$，$J=-10tu^2v^5$，$u$ 为三重根处的首系数，$v$ 为一次商的第 5 格。[TripleDoubleMoments.derivative_moments](../J2/ThreeEightyFour/TripleDoubleMoments.lean) 已证明次数至多 8、在全部三重根处消失的首一权给出第 10 格的导数零矩。[TripleUniform.uniform](../J2/ThreeEightyFour/TripleUniform.lean) 已用三个导数零矩和最初四个零矩证明所有角值相同。`TripleColumn.locate` 现在保留节点分解和插值等式。[TripleSystem.system](../J2/ThreeEightyFour/TripleSystem.lean) 给出 $HT^5=\alpha L+A R$，其中 $T$ 首一，$\alpha\ne0$，$\deg T,\deg R\le n-5$。`Mother.gap` 独立给出 $A^5-HL^4$ 非零且次数为 $5n-14$。[TripleFive.System.five](../J2/ThreeEightyFour/TripleFive.lean) 已排除五节点。常数余式使母钟分解，从而四次的导数 $A'$ 整除非零常数。六节点的 [TripleDirection](../J2/ThreeEightyFour/TripleDirection.lean) 和 [TripleContact](../J2/ThreeEightyFour/TripleContact.lean) 已核验。令 $r=A/L$、$w=rT$，则 $w^5-\alpha-rR=T^5(A^5-HL^4)/L^5$ 与 $r^6A-r^2H$ 在无穷远至少消失 14 阶。用一次式和非零常数作齐次基，把 $A,H$ 展成六次和二次二元齐次式，归约为 14 个系数等式。下一步核验 `tools/certificates/generate384_triple.py` 为 $w=1,0$ 两种情形生成的分离泛函，接 `TripleSix` 和 `Eighteen`。

## 复核范围和命令

- 已通过 `J2.Degree383`、`J2` 构建、383 次独立题面和 1,336 条 `#print axioms` 检查，公理依赖限于 `propext`、`Classical.choice`、`Quot.sound` 或其子集。380 次第 1 条证明见[分支笔记](lean-octuple380.md)。
- `CommonRow.gap` 推广后 `J2/Seven360/{Side,Fourth}` 的四个旧文件已显式传入间距 1，连同 `J2.Degree383`、`J2.FourClusters.End`、`J2.ThreeTwentyThree.Halves` 的回归构建已通过。之后为第 5 条提取的 `J2.OneTwentyEight.nonzero` 已在 `J2.OneTwentyEight.End` 通过。合并时需重跑总入口和相关检查。
- 新会话在仓库根目录使用[受限构建命令](lean-memory.md)。先编译正在修改的模块。新增文件按库内惯例使用 `module`，导入需要的上游模块。尚未合并的路径需要显式指定构建目标。

```sh
python3 tools/lean_memory.py --wait lake build J2.ThreeEightyFour.First J2.ThreeEightyFour.Second J2.ThreeEightyFour.Eleven J2.ThreeEightyFour.Eight J2.ThreeEightyFour.Twenty J2.ThreeEightyFour.Double J2.ThreeEightyFour.Third J2.ThreeEightyFour.Fourth J2.ThreeEightyFour.Fifth J2.ThreeEightyFour.Sixth J2.ThreeEightyFour.Ninth J2.ThreeEightyFour.Nineteen J2.ThreeEightyFour.TwentyFour J2.High384.End J2.FourOhFour.Last
```

复核 380 至 383 次的四条分支和主定理时，依次运行以下命令。

```sh
python3 tools/lean_memory.py --wait lake build J2.ThreeEightyThree.Table J2.Octuple380.End J2.Nineteen380.Second J2.Sixteen380.End
python3 tools/lean_memory.py --wait lake build J2.Degree383 J2
python3 tools/lean_memory.py --wait lean -DautoImplicit=false Checks/Degree383.lean
python3 tools/lean_memory.py --wait lean -DautoImplicit=false Checks/Axioms.lean
```
