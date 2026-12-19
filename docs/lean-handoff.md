# Lean 证明交接

**主线已合并至 383 次。** 继续处理 [384 次的 30 条路径](../J2/ThreeEightyFour/Table.lean)。按单代理、串行构建继续，最终目标是 `J2.JC₂ 404 K`。

## 进度以次数定理为准

[总入口](../J2.lean)导出 [`J2.jc2_le_383`](../J2/Degree383.lean)。对特征零代数闭域，`J2.MinBad.three_hundred_eighty_four_le` 已给出 `384 ≤ Q.totalDegree`。下面的序号从各自路径表的第 1 条算起。角数取自 `cornerCases`，路径数取自 `afterNine`，同一角可以产生多条路径。

| 较大次数区间 | 候选角 | 已排除路径 / 表内路径 | 合并状态 |
| --- | ---: | ---: | --- |
| 378–379 | [38](../J2/ThreeSeventyNine/Cases.lean) | [32 / 32](../J2/ThreeSeventyNine/Table.lean) | 均在 378 次，已并入 [379 次定理](lean-379.md) |
| 380–383 | [12](../J2/ThreeEightyThree/Cases.lean) | [4 / 4](../J2/ThreeEightyThree/Table.lean) | 均在 380 次，已并入 [383 次定理](lean-383.md) |
| 384 | [44](../J2/ThreeEightyFour/Cases.lean) | [28 / 30](../J2/ThreeEightyFour/Table.lean) | 已排除第 1–6、8–24、26–30 条，余 2 条 |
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

另有 [ThreeEightyFour 的 25 条路径](lean-384.md)已验证。第 27 条的[二十三重半步终角](lean-384.md#第-27-条的二十三重半步终角)已排除。下一步处理第 7、25 条。

[第 11 条](lean-384.md#第-11-条的单五重根) 的 `ThreeEightyFour.track11` 已通过单独构建及公理依赖检查。

[第 27 条](lean-384.md#第-27-条的二十三重半步终角) 的 `ThreeEightyFour.track27` 已通过单独构建及公理依赖检查。新增通用 `Residue.AtIndex.second`，可直接读取分母一阶扰动非零时的二阶留数。

第 7 条从 [TriadReverse](../J2/ThreeEightyFour/TriadReverse.lean) 继续。已编译 `Triad.reverse_bound`（命名空间 `Triad`）及 `Triad.Reverse.steep`。覆盖图斜率 2 的外面高 456、608。设 V 为 Y 加关于 x³ 的平移，使第 47 行在 x⁹ 前消失。反图小输出第 48 行首项非零时，原 8 步经 `Arc.focus` 给所有正高的内面重数被 24 整除。真分裂要求 `2(9b−a) ∣ 3b+a`，与三格性矛盾，遂有宽五界。[TriadSite](../J2/ThreeEightyFour/TriadSite.lean) 和 [TriadRows](../J2/ThreeEightyFour/TriadRows.lean) 也已编译。令 D=X(X−b)，小输出两行为 cD¹²⁰ 和 −48cD¹¹⁸φ，deg φ≤2。[TriadWidth](../J2/ThreeEightyFour/TriadWidth.lean) 已证明 `Rows.width` 和 `Rows.nonzero`，两者连同 `input` 及 `Pair.rows` 的单独公理检查已通过。反向图用 `mirror (correction b f) 144 P`，平移抵消第 47 行至三阶，宽五对应 `Bound (inward 3 1) _ (−144)`。[TriadInfinity](../J2/ThreeEightyFour/TriadInfinity.lean) 已包装宽五的乘减、首行界和 W=D²Y−φ 的权 −1。[TriadEstimate](../J2/ThreeEightyFour/TriadEstimate.lean) 证明 `Place.Trace.estimate`，局部展开从 δ 阶起且 Y 次数≤n 时，最高行在该处消失阶至少 ⌈(16n+δ−3⌊n/3⌋)/6⌉。[TriadCorner](../J2/ThreeEightyFour/TriadCorner.lean) 的 `Pair.corners` 已验证。两处 `Corner P p` 均给出原小输出从 −3 阶起的前两行 A 与 uA′，deg A=15。[TriadCommon](../J2/ThreeEightyFour/TriadCommon.lean) 的 `Rows.common` 已由覆盖图第 0、1 行和 P−cD²⁴W⁴⁸ 的第 46 行证明存在共同 k，满足 k+3d⁵ze=0，d=D′(a)。[TriadAnchors](../J2/ThreeEightyFour/TriadAnchors.lean) 的 `Rows.chart` 给出两处同用的一次以下多项式 g，在端点的值 g(a)=d⁸z³ 均非零。C=D²W³+kDW−g 的宽五权至多 1，最高行 D⁸，`Place.trace_cubic` 给出从 3 阶起的 3d⁸z²X 和 −3d⁶z²φ(a)。以上已构建并核对公理。[TriadPacket](../J2/ThreeEightyFour/TriadPacket.lean) 的 `Rows.packet` 已构建并核对公理，证明 D⁸P=G₈，其中 G₀ 是常数，Gₙ₊₁=D Gₙ+c C²ⁿ⁺²+(l+e DW)C²ⁿ⁺¹+r D²W² C²ⁿ，deg l≤1。`Packet.fits`（[TriadMatching](../J2/ThreeEightyFour/TriadMatching.lean)）已构建并核对公理，每处均有固定 t 使各层 r=t(2n+1)l(a)。由 D∣G₈ 已得顶层 l=cg，最高行给 c≠0。若 t=0，所有 r=0。用 D³∣∂ᵧG 和 D⁶∣∂ᵧ²G 消去顶两层，可得 D²∣W，与 φ 非零矛盾。[TriadNonzero](../J2/ThreeEightyFour/TriadNonzero.lean) 的 `Packet.nonzero` 和 `Packet.linear`、`Packet.leading` 已构建并核对公理。下一步合并两处比例推出所有 l 都是 g 的常数倍，寻找 P 的临界点。仍未排除此条。

## 复核范围和命令

- 已通过 `J2.Degree383`、`J2` 构建、383 次独立题面和 1,336 条 `#print axioms` 检查，公理依赖限于 `propext`、`Classical.choice`、`Quot.sound` 或其子集。380 次第 1 条证明见[分支笔记](lean-octuple380.md)。
- `CommonRow.gap` 推广后 `J2/Seven360/{Side,Fourth}` 的四个旧文件已显式传入间距 1，连同 `J2.Degree383`、`J2.FourClusters.End`、`J2.ThreeTwentyThree.Halves` 的回归构建已通过。之后为第 5 条提取的 `J2.OneTwentyEight.nonzero` 已在 `J2.OneTwentyEight.End` 通过。合并时需重跑总入口和相关检查。
- 新会话在仓库根目录使用[受限构建命令](lean-memory.md)。先编译正在修改的模块。新增文件按库内惯例使用 `module`，导入需要的上游模块。尚未合并的路径需要显式指定构建目标。

```sh
python3 tools/lean_memory.py --wait lake build J2.ThreeEightyFour.First J2.ThreeEightyFour.Second J2.ThreeEightyFour.Eleven J2.ThreeEightyFour.Eight J2.ThreeEightyFour.Twenty J2.ThreeEightyFour.Double J2.ThreeEightyFour.Third J2.ThreeEightyFour.Fourth J2.ThreeEightyFour.Fifth J2.ThreeEightyFour.Sixth J2.ThreeEightyFour.Ninth J2.ThreeEightyFour.Nineteen J2.ThreeEightyFour.TwentyFour J2.ThreeEightyFour.Eighteen J2.ThreeEightyFour.TwentyNine J2.ThreeEightyFour.TwentySix J2.ThreeEightyFour.FourOrbitEnd J2.ThreeEightyFour.Thirty J2.ThreeEightyFour.Seventeen J2.ThreeEightyFour.Quintic J2.ThreeEightyFour.Half J2.High384.End J2.FourOhFour.Last
```

复核 380 至 383 次的四条分支和主定理时，依次运行以下命令。

```sh
python3 tools/lean_memory.py --wait lake build J2.ThreeEightyThree.Table J2.Octuple380.End J2.Nineteen380.Second J2.Sixteen380.End
python3 tools/lean_memory.py --wait lake build J2.Degree383 J2
python3 tools/lean_memory.py --wait lean -DautoImplicit=false Checks/Degree383.lean
python3 tools/lean_memory.py --wait lean -DautoImplicit=false Checks/Axioms.lean
```
