# 392 至 395 次的归约

[区间入口](../J2/ThreeNinetyFive/Last.lean)的 `J2.MinBad.le_three_hundred_ninety_one` 证明，若最小反例较大次数至多为 395，则至多为 391。对特征零代数闭域，`J2.jc2_395_of_391` 由 `JC₂ 391 K` 推出 `JC₂ 395 K`。[390 至 391 次](lean-391.md)的全部 15 条路径已排除。[总定理](../J2/Degree395.lean)给出 `J2.jc2_le_395` 及最小反例较大次数的下界 396。

## 路径表

[15 个候选角](../J2/ThreeNinetyFive/Cases.lean)经筛选后，[表](../J2/ThreeNinetyFive/Table.lean)中 12 条路径全部在 392 次。每个序号对应 `J2.ThreeNinetyFive.track` 后接序号。

| 序号 | 次数对 | 排除方法 |
| --- | --- | --- |
| 1 | (140,392) | [Conjugate](../J2/ThreeNinetyFive/Conjugate.lean) 用共轭三重根的两种终角。 |
| 2 | (112,392) | [ShortAngles](../J2/ThreeNinetyFive/ShortAngles.lean) 由第 10 行的二次权迫使终角平方根的第二项为零，与模 23 的消元冲突。 |
| 3 | (280,392) | [ThreeOrbit](../J2/ThreeNinetyFive/ThreeOrbit.lean) 由三个矩排除整组三旋三重根。 |
| 4 | (245,392) | [Doubles](../J2/ThreeNinetyFive/Doubles.lean) 由两个矩得到三个互异的值，终角只允许两个。 |
| 5 | (343,392) | [Sevens](../J2/ThreeNinetyFive/Sevens.lean) 在特征 47 下比较两个三重根的归一化源项。 |
| 6 | (280,392) | [TriplePair392](../J2/TriplePair392/End.lean) 排除两个三重根。 |
| 7 | (336,392) | [Sixfold392](../J2/Sixfold392/End.lean) 处理次数比为 6 比 7 的六重根。 |
| 8 | (280,392) | [Triples](../J2/ThreeNinetyFive/Triples.lean) 由时钟方程得到三个三重根上的两个比值，交换同值的两点消元。 |
| 9、10 | (294,392) | [Pair](../J2/Fourteen392/Pair.lean) 用低次权分别隔离四重根和八重根。 |
| 11 | (294,392) | [Ten](../J2/ThreeNinetyFive/Ten.lean) 三阶主子式的第 52 项非零，反向上界为 51。 |
| 12 | (294,392) | [Last](../J2/Fourteen392/Last.lean) 排除十二重点，最后一种分布需要同时处理两处四重根。 |

## 第 12 条的消元

特征零的分类把最后一种分布归结到两处四重根。取共同的特征 29 约化后，近处单根和补点的数目分别是 1 和 5，或 3 和 8。[位置方程](../J2/Fourteen392/PlaceRows.lean)在[消元](../J2/Fourteen392/PlaceResult.lean)后给出六次式或八十一次式。后一种情形用三次式的一次项系数恢复另两个系数。

第二个角有四种取值，合计[八组参数](../J2/Fourteen392/Charts.lean)。[Chart](../J2/Fourteen392/Chart.lean) 对每组核验逆映射与覆盖性。[实际幅](../J2/Fourteen392/Actual.lean)满足立方关系，经过[两处局部计算](../J2/Fourteen392/LocalRows.lean)，每处给出两行。再加入五个矩，得到[九行齐次系统](../J2/Fourteen392/System.lean)。

[Eliminate](../J2/Fourteen392/Eliminate.lean) 的 `solve_rel` 只用关系保持常数一、乘法和消元步骤三个条件，归纳证明消元后主元乘积和末行仍满足该关系。`OnTable.solve` 把它用于商中的打包运算。[Block](../J2/Fourteen392/Block.lean) 在一元多项式商中核验消元主元乘积和末行系数均可逆，排除非零解。[Conflict](../J2/Fourteen392/Conflict.lean) 把这八组矛盾传回位置方程。证书由 `tools/certificates/generate392_*.py` 生成，运算和证书结论均由 Lean 内核检查。

## 复核

```sh
python3 tools/lean_memory.py --wait lake build J2.ThreeNinetyFive.Last
python3 tools/lean_memory.py --wait lake env leanchecker --verbose J2.Fourteen392.Eliminate
```

区间入口和最小反例引理均已单独核验，公理为 `propext`、`Classical.choice` 和 `Quot.sound`。合入 395 次定理时，[独立题面](../Checks/Degree395.lean)和当时的 1,413 项公理检查均已通过。合入 [404 次定理](lean-404.md)后再次复核了该题面和更新后的[公理清单](../Checks/Axioms.lean)。
