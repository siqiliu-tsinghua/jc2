# 380 至 383 次证明导读

[`J2.jc2_le_383`](../J2/Degree383.lean) 在特征零代数闭域上证明了两分量总次数均不超过 383 的雅可比猜想。[独立题面](../Checks/Degree383.lean)用两个偏导的行列式和代数自同构直接陈述结论。

[379 次结果](lean-379.md)已经给出最小反例的较大次数至少为 380。假设它不超过 383，[候选角表](../J2/ThreeEightyThree/Cases.lean)给出 12 个角，经筛选得到四条路径，均在 380 次。

## 380 至 383 次的四条路径

[`Sieve.to383`](../J2/ThreeEightyThree/Table.lean) 已核验 `afterNine 380 383`。[`MinBad.survivor`](../J2/Path/Survivor.lean) 给出 `hn : ¬ t.excluded K`。下表中的 `g` 是该项的 `Routed` 见证。四项分别与 `hn` 矛盾。

| 序号 | 次数对 | 重数 | 当前入口 |
| --- | --- | ---: | --- |
| 1 | $(228,380)$ | 8 | [`Octuple380.exclude g.toBranch`](../J2/Octuple380/End.lean)，详见[八重根的三行方程](lean-octuple380.md) |
| 2 | $(152,380)$ | 3 | [`Nineteen380.second g.toBranch`](../J2/Nineteen380/Second.lean)，六旋三重根的[共振证书生成器](../tools/certificates/generate380_resonance.py)只用于重建证书 |
| 3 | $(304,380)$ | 5 | [`Sixteen380.third g`](../J2/Sixteen380/Third.lean) |
| 4 | $(228,380)$ | 11 | [`Sixteen380.fourth g`](../J2/Sixteen380/Fourth.lean) |

第 1、4 条共享次数对，穿越边和重数不同。第 3、4 条可统一导入 [`J2.Sixteen380.End`](../J2/Sixteen380/End.lean)。

## 八重根的排除

第一次变分扣除修正项后能被 $T^3$ 整除。将三行方程倒读，消去剩余的一个自由系数，得到三个齐次二阶子式。降到特征 7 时同时保留两幂差的商，单独处理纯幂。其余情形由根重数模 7 的关系化成四因子，六份多项式证书穷尽了次数界。推导和系数表的核验方法见[分支笔记](lean-octuple380.md)。

## 合并

[`MinBad.three_hundred_eighty_four_le`](../J2/Degree383.lean) 给出 $384\le\deg Q$，随后用 `jc2_of_no_minBad` 得到次数定理。总入口是 [J2.lean](../J2.lean)，复核命令见[交接页](lean-handoff.md)。
