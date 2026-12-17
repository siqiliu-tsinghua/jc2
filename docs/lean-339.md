# 336 至 339 次的核验

[主定理](../J2/Degree339.lean)把最小反例的次数下界提高到 340。[独立检查](../Checks/Degree339.lean)只使用偏导行列式、总次数和多项式自同构。

## 路径表与排除定理

[分段枚举](../J2/ThreeThirtyNine/Cases.lean)先按交点首坐标检查区间，随后[路径表](../J2/ThreeThirtyNine/Table.lean)保留 41 条路径，全部位于 336 次。表中 $(M,B)$ 是正向交点，$k$ 是选中根的重数。编号沿用 Lean 列表的顺序，从 1 开始。第 29、30 项的水平分配分别为 $[76,4,4]$ 和 $[76,8]$，同一个排除定理适用于二者。

| 编号 | 次数对 | $(M,B)$ | $k$ | 排除定理 |
|---|---|---|---|---|
| 1 | (240,336) | (12,4) | 3 | [`TwinTriples.exclude`](../J2/TwinTriples/Four.lean) |
| 2 | (196,336) | (21,7) | 3 | [`TripleSeven.exclude`](../J2/TripleSeven/Ordinary.lean) |
| 3 | (96,336) | (24,9) | 4 | [`NineSeven.four_side`](../J2/NineSeven/Quartic.lean) |
| 4 | (144,336) | (24,9) | 5 | [`NineSeven.five_side`](../J2/NineSeven/Quintic.lean) |
| 5 | (252,336) | (28,8) | 3 | [`ThreeThirtyNine.eleven_side`](../J2/ThreeThirtyNine/ElevenSide.lean) |
| 6 | (224,336) | (28,8) | 7 | [`ThreeThirtyNine.seventeen_side`](../J2/ThreeThirtyNine/SeventeenSide.lean) |
| 7 | (96,336) | (33,12) | 4 | [`ThreeThirtyNine.quartics`](../J2/ThreeThirtyNine/Quartics.lean) |
| 8 | (144,336) | (33,12) | 5 | [`ThreeThirtyNine.quintics`](../J2/ThreeThirtyNine/Quintics.lean) |
| 9 | (240,336) | (33,12) | 10 | [`SevenTen.extra`](../J2/SevenTen/Extra.lean) |
| 10 | (252,336) | (33,12) | 11 | [`ThreeThirtyNine.both`](../J2/ThreeThirtyNine/TwoCenters.lean) |
| 11 | (126,336) | (35,7) | 3 | [`ThreeThirtyNine.three_eight`](../J2/ThreeThirtyNine/ThreeEight.lean) |
| 12 | (210,336) | (35,7) | 5 | [`FiveEight.exclude`](../J2/FiveEight/End.lean) |
| 13 | (96,336) | (36,12) | 9 | [`NineSeven.four_root`](../J2/NineSeven/Quartic.lean) |
| 14 | (144,336) | (36,12) | 9 | [`NineSeven.five_root`](../J2/NineSeven/Quintic.lean) |
| 15 | (224,336) | (40,16) | 3 | [`ThreeThirtyNine.orbit`](../J2/ThreeThirtyNine/Triple.lean) |
| 16 | (224,336) | (42,7) | 6 | [`NestedSevens.exclude`](../J2/NestedSevens/End.lean) |
| 17 | (280,336) | (42,14) | 6 | [`DoubleFive.exclude`](../J2/DoubleFive/End.lean) |
| 18 | (252,336) | (42,15) | 11 | [`ThreeThirtyNine.double`](../J2/ThreeThirtyNine/Eleven.lean) |
| 19 | (252,336) | (51,18) | 11 | [`ThreeThirtyNine.simple`](../J2/ThreeThirtyNine/Eleven.lean) |
| 20 | (224,336) | (56,16) | 8 | [`ThreeThirtyNine.eight`](../J2/ThreeThirtyNine/Eleven.lean) |
| 21 | (252,336) | (60,21) | 11 | [`ThreeThirtyNine.direct`](../J2/ThreeThirtyNine/Eleven.lean) |
| 22 | (252,336) | (60,24) | 18 | [`ThreeThirtyNine.eighteen`](../J2/ThreeThirtyNine/Eighteen.lean) |
| 23 | (252,336) | (60,24) | 20 | [`TripleTwenty.exclude`](../J2/TripleTwenty/End.lean) |
| 24 | (252,336) | (63,21) | 6 | [`Simple34.sixfold`](../J2/Simple34/TwoCycles.lean) |
| 25 | (252,336) | (63,21) | 9 | [`DoubleNine.exclude`](../J2/DoubleNine/End.lean) |
| 26 | (252,336) | (70,14) | 8 | [`Simple34.seven_orbit`](../J2/Simple34/Seven.lean) |
| 27 | (252,336) | (70,14) | 10 | [`Simple34.three_orbits`](../J2/Simple34/Ten.lean) |
| 28 | (224,336) | (72,40) | 28 | [`FourSevens.exclude`](../J2/FourSevens/End.lean) |
| 29 | (224,336) | (76,28) | 23 | [`ExtraTwentyThree.exclude`](../J2/ExtraTwentyThree/End.lean) |
| 30 | (224,336) | (76,28) | 23 | [`ExtraTwentyThree.exclude`](../J2/ExtraTwentyThree/End.lean) |
| 31 | (224,336) | (77,35) | 9 | [`OrbitNines.exclude`](../J2/OrbitNines/End.lean) |
| 32 | (224,336) | (80,32) | 26 | [`Mother26.exclude`](../J2/Mother26/Exclude.lean) |
| 33 | (224,336) | (80,32) | 6 | [`ThreeThirtyNine.six_orbit`](../J2/ThreeThirtyNine/SixCube.lean) |
| 34 | (224,336) | (80,32) | 8 | [`ThreeThirtyNine.fifth_orbit`](../J2/ThreeThirtyNine/FifthOrbit.lean) |
| 35 | (224,336) | (84,28) | 21 | [`Single21.exclude`](../J2/Single21/End.lean) |
| 36 | (224,336) | (84,28) | 11 | [`AxisFour.eleven`](../J2/AxisFour/End.lean) |
| 37 | (224,336) | (84,28) | 12 | [`TwinTwelve.exclude`](../J2/TwinTwelve/End.lean) |
| 38 | (224,336) | (88,24) | 8 | [`ThreeThirtyNine.pair_eight`](../J2/ThreeThirtyNine/PairEight.lean) |
| 39 | (224,336) | (88,24) | 15 | [`Fifteen37.exclude`](../J2/Fifteen37/End.lean) |
| 40 | (224,336) | (88,24) | 16 | [`SixteenFive.exclude`](../J2/SixteenFive/End.lean) |
| 41 | (224,336) | (91,21) | 9 | [`NinePair.exclude`](../J2/NinePair/End.lean) |

## 三个分支的排除方法

- 第 28 项有四个七重角。[四阶行列式](../J2/FourSevens/End.lean)在第 36 项非零，而另一端将次数限制为 35。
- 第 31 项的共轭九重角需要[六阶行列式](../J2/OrbitNines/End.lean)。其第 99 项非零，次数上界为 98。
- 第 32 项的[二十六重分支](lean-mother26.md)分裂为两个十一重中心和四个单根。两方向次数界迫使五个带权留数消失。逐次取出原点、单根和两个十一重中心的贡献，可以在同一个十一重角上读到五条一阶方程。消去四个参数后，剩余方程与母钟十次方程在模 37 的角上没有公共解。

## 复核

`lake build` 会构建路径表以及全部排除定理。`lake env lean Checks/Degree339.lean` 检查结论的外部表述。`lake env lean Checks/Axioms.lean` 同时列出分支定理、最小反例次数界和主定理的公理依赖。
