# 从 395 次到 398 次

[区间入口](../J2/ThreeNinetyEight/Last.lean)给出 `J2.MinBad.le_three_hundred_ninety_five`。若最小反例的较大次数不超过 398，则它不超过 395。由此得到 `J2.jc2_398_of_395`，再用[395 次定理](../J2/Degree395.lean)得到 [`J2.jc2_le_398`](../J2/Degree404.lean)。

## 从角到路径

[候选角](../J2/ThreeNinetyEight/Cases.lean)共 54 个。其中横坐标 84 的[七个角](../J2/ThreeNinetyEight/FortyTwo.lean)单独核验，其余部分使用[分段枚举](../J2/Sieve/LateCorners.lean)。[路径表](../J2/ThreeNinetyEight/Table.lean)的 `J2.Sieve.to398` 给出 `afterNine 396 398` 的全部 52 项。[最小反例的路径见证](../J2/Path/Survivor.lean)把原始次数对保留为 $(r(A+b),s(A+b))$。逐行代入后，较大次数均为 396。

下表按 Lean 表序列出较小次数、[路径见证](../J2/Path/Witness.lean)中的标记重数 $k$ 和水平质量。排除定理在 `J2.ThreeNinetyEight` 下。第 17、18 条，第 21、22 条，以及第 44、45 条各组只有水平质量分拆不同。第 42、43 条共用允许 $k=2,5$ 的引理。52 行共用 48 条排除定理。

| 序号 | 较小次数 | $k$ | 水平质量 | 排除定理 |
| ---: | ---: | ---: | --- | --- |
| 1 | 108 | 4 | 15, 15 | [`track1`](../J2/ThreeNinetyEight/PairedFour.lean) |
| 2 | 108 | 4 | 24, 3 | [`track2`](../J2/ThreeNinetyEight/Four.lean) |
| 3 | 165 | 5 | 24 | [`track3`](../J2/ThreeNinetyEight/Ratios.lean) |
| 4 | 231 | 7 | 24 | [`track4`](../J2/ThreeNinetyEight/ShortAngles.lean) |
| 5 | 264 | 8 | 99 | [`track5`](../J2/ThreeNinetyEight/Eight.lean) |
| 6 | 252 | 8 | 24, 3 | [`track6`](../J2/ThreeNinetyEight/Octuple.lean) |
| 7 | 324 | 5 | 28 | [`track7`](../J2/ThreeNinetyEight/ShortAngles.lean) |
| 8 | 72 | 6 | 28 | [`track8`](../J2/ThreeNinetyEight/Ratios.lean) |
| 9 | 264 | 7 | 108 | [`track9`](../J2/ThreeEights/End.lean) |
| 10 | 264 | 7 | 108 | [`track10`](../J2/ThreeNinetyEight/Parent.lean) |
| 11 | 176 | 7 | 33 | [`track11`](../J2/ThreeNinetyEight/Shifted.lean) |
| 12 | 264 | 8 | 110 | [`track12`](../J2/ThreeNinetyEight/Twelve.lean) |
| 13 | 264 | 8 | 33, 33, 33, 3, 3, 3, 3, 3, 3, 3 | [`track13`](../J2/ThreeNinetyEight/Marked.lean) |
| 14 | 264 | 8 | 108 | [`track14`](../J2/ThreeNinetyEight/Fourteen.lean) |
| 15 | 264 | 8 | 99 | [`track15`](../J2/ThreeNinetyEight/Parent.lean) |
| 16 | 297 | 11 | 81 | [`track16`](../J2/ThreeNinetyEight/Fractional.lean) |
| 17 | 264 | 9 | 36, 36, 36, 4, 4, 4 | [`track17`](../J2/ThreeNinetyEight/MixedRow.lean) |
| 18 | 264 | 9 | 44, 36, 36, 4 | [`track17`](../J2/ThreeNinetyEight/MixedRow.lean) |
| 19 | 264 | 8 | 102 | [`track19`](../J2/ThreeNinetyEight/Nineteen.lean) |
| 20 | 264 | 8 | 99 | [`track20`](../J2/ThreeNinetyEight/Parent.lean) |
| 21 | 264 | 7 | 44, 36, 36, 4 | [`track21`](../J2/ThreeNinetyEight/MixedRow.lean) |
| 22 | 264 | 7 | 44, 44, 4, 4, 4, 4, 4, 4, 4, 4 | [`track21`](../J2/ThreeNinetyEight/MixedRow.lean) |
| 23 | 330 | 2 | 55 | [`track23`](../J2/ThreeNinetyEight/Fives.lean) |
| 24 | 330 | 3 | 55 | [`track24`](../J2/ThreeNinetyEight/Fives.lean) |
| 25 | 264 | 17 | 99 | [`track25`](../J2/ThreeNinetyEight/Seventeen.lean) |
| 26 | 264 | 17 | 99 | [`track26`](../J2/ThreeNinetyEight/Pair.lean) |
| 27 | 264 | 8 | 99 | [`track27`](../J2/ThreeNinetyEight/Eight.lean) |
| 28 | 264 | 17 | 99 | [`track28`](../J2/ThreeNinetyEight/Seventeen.lean) |
| 29 | 264 | 8 | 99 | [`track29`](../J2/ThreeNinetyEight/EightLight.lean) |
| 30 | 297 | 24 | 72 | [`track30`](../J2/TwentyFour396/End.lean) |
| 31 | 264 | 17 | 99 | [`track31`](../J2/ThreeNinetyEight/Seventeen.lean) |
| 32 | 264 | 17 | 99 | [`track32`](../J2/ThreeNinetyEight/SeventeenThird.lean) |
| 33 | 264 | 7 | 108 | [`track33`](../J2/ThreeNinetyEight/Fractional.lean) |
| 34 | 297 | 16 | 77 | [`track34`](../J2/ThreeNinetyEight/ThirtyFour.lean) |
| 35 | 264 | 8 | 99 | [`track35`](../J2/ThreeNinetyEight/EightBox.lean) |
| 36 | 264 | 17 | 99 | [`track36`](../J2/ThreeNinetyEight/Seventeen.lean) |
| 37 | 264 | 24 | 99 | [`track37`](../J2/ThreeNinetyEight/Index.lean) |
| 38 | 264 | 26 | 99 | [`track38`](../J2/ThreeNinetyEight/JointIndex.lean) |
| 39 | 264 | 33 | 84 | [`track39`](../J2/ThreeNinetyEight/ThirtyNine.lean) |
| 40 | 264 | 42 | 84 | [`track40`](../J2/ThreeNinetyEight/Forty.lean) |
| 41 | 264 | 8 | 99 | [`track41`](../J2/ThreeNinetyEight/EightThirty.lean) |
| 42 | 264 | 2 | 88, 11 | [`ExtraEleven.routes`](../J2/ThreeNinetyEight/ElevenMixed.lean) |
| 43 | 264 | 5 | 88, 11 | [`ExtraEleven.routes`](../J2/ThreeNinetyEight/ElevenMixed.lean) |
| 44 | 264 | 17 | 93, 3, 3 | [`track44_45`](../J2/ThreeNinetyEight/TwoRows.lean) |
| 45 | 264 | 17 | 93, 6 | [`track44_45`](../J2/ThreeNinetyEight/TwoRows.lean) |
| 46 | 264 | 8 | 96, 3 | [`track46`](../J2/ThreeNinetyEight/FortySix.lean) |
| 47 | 264 | 20 | 96 | [`track47`](../J2/ThreeNinetyEight/FortySeven.lean) |
| 48 | 264 | 32 | 96 | [`track48`](../J2/ThreeNinetyEight/FortyEight.lean) |
| 49 | 264 | 24 | 99 | [`track49`](../J2/ThreeNinetyEight/FortyNine.lean) |
| 50 | 264 | 13 | 99 | [`track50`](../J2/ThreeNinetyEight/Fifty.lean) |
| 51 | 264 | 4 | 110 | [`track51`](../J2/ThreeNinetyEight/FiftyOne.lean) |
| 52 | 264 | 6 | 110 | [`track52`](../J2/ThreeNinetyEight/FiftyTwo.lean) |

## 第 30 条的合并

[Remaining](../J2/ThreeNinetyEight/Remaining.lean) 由 `MinBad.survivor` 分出 52 种情形，其中 51 种直接矛盾。余下的 `MinBad.only_396` 给出次数对 $(297,396)$、水平质量 72 对应的路径见证，且标记重数为 24。该见证包含原来两个方向的多项式约束。

[第 30 条的证明](lean-twentyfour396.md)先把重数 24 归约到三旋轨道上的 $[7,1]$。七重位给出三层方程，零位与轻位给出立方根和接触条件，两个方向的支撑界给出平移后的五个二次界。[End](../J2/TwentyFour396/End.lean) 将上述条件放在同一组坐标中，调用模 43 消元，得到 `track30`。因此 [Last](../J2/ThreeNinetyEight/Last.lean) 从 `MinBad.only_396` 即可推出矛盾。

## 复核

在仓库根目录运行 `python3 tools/lean_memory.py --wait lake build J2.ThreeNinetyEight.Last`。52 行对应的排除定理、区间归约和无条件的 398 次定理均见[公理检查](../Checks/Axioms.lean)。全程复核见 [404 次导读](lean-404.md)。
