# Lean 证明交接

**主线已合并至 383 次。** 继续处理 [384 次的 30 条路径](../J2/ThreeEightyFour/Table.lean)。按单代理、串行构建继续，最终目标是 `J2.JC₂ 404 K`。

## 进度以次数定理为准

[总入口](../J2.lean)导出 [`J2.jc2_le_383`](../J2/Degree383.lean)。对特征零代数闭域，`J2.MinBad.three_hundred_eighty_four_le` 已给出 `384 ≤ Q.totalDegree`。下面的序号从各自路径表的第 1 条算起。角数取自 `cornerCases`，路径数取自 `afterNine`，同一角可以产生多条路径。

| 较大次数区间 | 候选角 | 已排除路径 / 表内路径 | 合并状态 |
| --- | ---: | ---: | --- |
| 378–379 | [38](../J2/ThreeSeventyNine/Cases.lean) | [32 / 32](../J2/ThreeSeventyNine/Table.lean) | 均在 378 次，已并入 [379 次定理](lean-379.md) |
| 380–383 | [12](../J2/ThreeEightyThree/Cases.lean) | [4 / 4](../J2/ThreeEightyThree/Table.lean) | 均在 380 次，已并入 [383 次定理](lean-383.md) |
| 384 | [44](../J2/ThreeEightyFour/Cases.lean) | [23 / 30](../J2/ThreeEightyFour/Table.lean) | 已排除第 1–6、8–10、12–16、18–19、21–24、26、28–29 条，余 7 条 |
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

另有 [ThreeEightyFour 的 20 条路径](lean-384.md)已验证。第 26、28 条已核验。第 30 条有一个十二重根和两个轻双根，公共指标只可能为 56 或 72。[CommonRow.Quartic](../J2/CommonRow/Quartic.lean) 已证缩放后公共行次数为 3 或 5 时，六次式除以四次式的余式必有三次项。[LightSixteen](../J2/ThreeEightyFour/LightSixteen.lean) 的 `Twelve.response` 已在两指标下证明，任一总次数至多 5 且首行是 `X*(X-C z)^4` 的权，乘 `Q/P` 后在十二重根 `z` 处第 24 格留数非零。[FiveTwelve](../J2/ThreeEightyFour/FiveTwelve.lean) 的 `Twelve.five` 已取四次平移权排除指标 72。还需排除指标 56 的整数分裂，宽 7 的十二重首行分出二、三或四个三重根，其余均为单根。

现推进第 20 条。[FourOrbit.input](../J2/ThreeEightyFour/FourOrbit.lean) 由原点单根强制末端斜率 11/3，合并三处四重根，得到有三侧次数界和已知角点的两张表，雅可比是非零常数乘三次坐标的立方。由同一斜率处的真实首项读出非零角点，已在 [FourGrid.pair](../J2/ThreeEightyFour/FourGrid.lean) 核验首一化后的 `E=s^12 M(Y/s^3,s^2)`、`G=s^16 N(Y/s^3,s^2)` 的奇偶格、两侧次数界和精确雅可比源。[FourLight.tail](../J2/ThreeEightyFour/FourLight.lean) 已用 (3,11) 方向首行所有根重数至多 3 和雅可比被 198 次幂整除，证明 `y^j*(G/E)^p` 的负一次系数在 `12p+11(j+1)<3n+32` 时第 n 格为零。对 (p,j)=(1,0),(2,0),(1,2),(2,2) 分别从奇数格 1、3、5、9 起成立。[FourSpectrum.cutoff](../J2/ThreeEightyFour/FourSpectrum.lean) 已在反向公共母的原点单根上用 `Normalized.select_simple`，得到首格恰为 198；转回后 `F 4 E G` 的 (3,11) 加权次数至多 330，其中 `F` 是 `CommonRow.Expansion 3 4`。[FourOdd.swing_pair](../J2/ThreeEightyFour/FourOdd.lean) 已核验首个奇行 `U,V` 满足 `T=12 A V-16 B U=D X^6(kX^3+mX)`，其中 `A=border E,B=border G`，D 是任意非零常数，n<7 时 m=0。由 `B^2 T=4 A(3B^2 V-4A^3 U)-16(B^3-A^4)U` 直接得到次数界。[FourResponse.response](../J2/ThreeEightyFour/FourResponse.lean) 取 `D=d*a^3` 得到 `Response A B U V n r k m w u`，其中 `(28-n)w=-9k`、`(28-n)u=r-7m`。由 [FourDivision.moments](../J2/ThreeEightyFour/FourDivision.lean) 已证 `X^j B^p` 除以 `A^p` 所得商 L 满足 `(4pw-jk)L₀+(4pu+(2-j)m)L₂=0`。[FourParameters.parameters](../J2/ThreeEightyFour/FourParameters.lean) 已从九格雅可比方程刻画首一角为 `fixed p t a b`、`upperForm p t a b`，且 `Config p t a b` 含非零尺度 t 和三条参数关系，无需另开平方根。[FourScalar.scalar](../J2/ThreeEightyFour/FourScalar.lean) 已验证四个商的顶端系数及相应的标量条件。下一步对 `Config` 消出 b 的四次方程，依次排除早期奇行、7、9、11 格。

## 复核范围和命令

- 已通过 `J2.Degree383`、`J2` 构建、383 次独立题面和 1,336 条 `#print axioms` 检查，公理依赖限于 `propext`、`Classical.choice`、`Quot.sound` 或其子集。380 次第 1 条证明见[分支笔记](lean-octuple380.md)。
- `CommonRow.gap` 推广后 `J2/Seven360/{Side,Fourth}` 的四个旧文件已显式传入间距 1，连同 `J2.Degree383`、`J2.FourClusters.End`、`J2.ThreeTwentyThree.Halves` 的回归构建已通过。之后为第 5 条提取的 `J2.OneTwentyEight.nonzero` 已在 `J2.OneTwentyEight.End` 通过。合并时需重跑总入口和相关检查。
- 新会话在仓库根目录使用[受限构建命令](lean-memory.md)。先编译正在修改的模块。新增文件按库内惯例使用 `module`，导入需要的上游模块。尚未合并的路径需要显式指定构建目标。

```sh
python3 tools/lean_memory.py --wait lake build J2.ThreeEightyFour.First J2.ThreeEightyFour.Second J2.ThreeEightyFour.Eleven J2.ThreeEightyFour.Eight J2.ThreeEightyFour.Twenty J2.ThreeEightyFour.Double J2.ThreeEightyFour.Third J2.ThreeEightyFour.Fourth J2.ThreeEightyFour.Fifth J2.ThreeEightyFour.Sixth J2.ThreeEightyFour.Ninth J2.ThreeEightyFour.Nineteen J2.ThreeEightyFour.TwentyFour J2.ThreeEightyFour.Eighteen J2.ThreeEightyFour.TwentyNine J2.ThreeEightyFour.TwentySix J2.High384.End J2.FourOhFour.Last
```

复核 380 至 383 次的四条分支和主定理时，依次运行以下命令。

```sh
python3 tools/lean_memory.py --wait lake build J2.ThreeEightyThree.Table J2.Octuple380.End J2.Nineteen380.Second J2.Sixteen380.End
python3 tools/lean_memory.py --wait lake build J2.Degree383 J2
python3 tools/lean_memory.py --wait lean -DautoImplicit=false Checks/Degree383.lean
python3 tools/lean_memory.py --wait lean -DautoImplicit=false Checks/Axioms.lean
```
