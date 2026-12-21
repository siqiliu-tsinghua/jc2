# 404 次主定理

设 $K$ 是特征零代数闭域，$P,Q$ 是 $K[X,Y]$ 中总次数均不超过 404 的多项式。若 $P_X Q_Y-P_Y Q_X$ 是非零常数，则存在一个 $K$ 代数自同构把 $X,Y$ 分别送到 $P,Q$。

[总入口](../J2.lean)公开导出 [`J2.jc2_le_404`](../J2/Degree404.lean)。在本工程中新建检查文件可写成

```lean
module

import J2

example (K : Type*) [Field K] [CharZero K] [IsAlgClosed K] : J2.JC₂ 404 K :=
  J2.jc2_le_404 K

#print axioms J2.jc2_le_404
```

普通 Lean 文件也可直接从 `import J2` 开始。两种导入方式均已用下述独立题面复核。

[`JC₂` 的定义](../J2/Basic.lean)以 $\max(\deg P,\deg Q)$ 为上界，结论是代入同态的双射性。`isAuto_iff_equiv` 把它改写成上述自同构的存在性，`isAuto_iff_inverse` 则给出双侧多项式逆。[独立检查](../Checks/Degree404.lean)直接陈述偏导行列式、两个总次数的最大值及两个变量的像。

## 如何合并次数

若某个次数界内有反例，[最小反例归约](../J2/Reduction.lean)先按较大次数、再按较小次数取极小，并把较大者放在 $Q$ 一侧。[路径见证](../J2/Path/Survivor.lean)说明，若 $Q$ 的次数落在指定区间，则区间表中必有一条无法排除的路径，而且原始次数对由该行给出。这一步把有限表与原假设联系起来。

从 [389 次定理](../J2/Degree389.lean)出发，最后六段如下。表中每一行的结论均可从 `J2` 导入。

| 区间 | 路径数 | 与上一段的衔接 | 结论 |
| --- | ---: | --- | --- |
| [390–391](lean-391.md) | 15 | [最后一条](../J2/ThreeNinetyOne/Eleven/Last.lean)排除后，最小反例的较大次数至少为 392 | [`jc2_le_391`](../J2/Degree395.lean) |
| [392–395](lean-395.md) | 12 | [`jc2_395_of_391`](../J2/ThreeNinetyFive/Last.lean) | [`jc2_le_395`](../J2/Degree395.lean) |
| [396–398](lean-398.md) | 52 | [`jc2_398_of_395`](../J2/ThreeNinetyEight/Last.lean) | [`jc2_le_398`](../J2/Degree404.lean) |
| [399](lean-399.md) | 5 | [`jc2_399_of_398`](../J2/ThreeNinetyNine/Last.lean) | [`jc2_le_399`](../J2/Degree404.lean) |
| [400](lean-400.md) | 35 | [`jc2_400_of_399`](../J2/FourHundred/Last.lean) | [`jc2_le_400`](../J2/Degree404.lean) |
| [401–404](../J2/FourOhFour/Table.lean) | 0 | [`jc2_404_of_400`](../J2/FourOhFour/Last.lean) | [`jc2_le_404`](../J2/Degree404.lean) |

390–400 次的 119 条路径均已排除。有些排除定理适用于多种水平质量或重数，合计使用 113 条不同的排除定理。最后完成的[396 次第 30 条](lean-twentyfour396.md)对应 $(297,396)$，用三层方程、共同中心的次数界及模 43 消元排除。[401–404 次角表](../J2/FourOhFour/Cases.lean)由内核证明为空，因此该段也没有幸存路径。

从反例方向读，可先用 [`MinBad.le_398_of_le_404`](../J2/FourOhFour/From398.lean)，再用 [`MinBad.le_three_hundred_ninety_five`](../J2/ThreeNinetyEight/Last.lean)，与 395 次定理给出的下界 396 矛盾。这给出 [`J2.MinBad.four_hundred_five_le`](../J2/Degree404.lean)，即假如最小反例存在，较大次数至少为 405。

## 验收

先构建分支和总入口，再检查[独立题面](../Checks/Degree404.lean)与[公理依赖](../Checks/Axioms.lean)。主定理及最小反例下界均只依赖 `propext`、`Classical.choice`、`Quot.sound`。完整命令与本次增量构建范围见[交接页](lean-handoff.md#复核范围和命令)。

作为附加检查，已分批重放从 395 次到 404 次新增的 554 个仓库模块。下列两条命令分别重放主定理所在模块和第 30 条路径所在目录的 61 个模块。单独重放主定理模块时，工具会读取它的已编译依赖。

```sh
python3 tools/lean_memory.py --wait lake env leanchecker --verbose J2.Degree404
python3 tools/lean_memory.py --wait lake env leanchecker --verbose J2.TwentyFour396
```
