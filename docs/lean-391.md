# 390 至 391 次的分支证明

[路径表](../J2/ThreeNinetyOne/Table.lean)的 `Sieve.to391` 从 35 个候选角得到 15 条路径，较大次数均为 390。各行链接指向对应的排除定理 `J2.ThreeNinetyOne.trackN` 所在模块。

| 路径 | 次数对 | 证明 |
| --- | --- | --- |
| 1、4 | $(260,390)$ | [Fives](../J2/ThreeNinetyOne/Fives.lean) 斜率 6 处的四个五重根 |
| 2、3、5、6 | $(260,390)$ | [Parent](../J2/ThreeNinetyOne/Parent.lean) 由内层单根确定公共指标 42 |
| 7 | $(60,390)$ | [RatioSixth](../J2/ThreeNinetyOne/RatioSixth.lean) 计算 $Q/P^6$ 的第六个矩 |
| 8 | $(234,390)$ | [Seven](../J2/ThreeNinetyOne/Seven.lean) 从斜率 $9/2$ 的父面得到七重根处的三个零矩 |
| 9 | $(325,390)$ | [DoubleSites](../J2/ThreeNinetyOne/DoubleSites.lean) 对两个双根轨道插值 |
| 10 | $(312,390)$ | [FourSites](../J2/ThreeNinetyOne/FourSites.lean) 两个四重根处的留数相反，母方程不相容 |
| 11 | $(312,390)$ | [Eleven/Last](../J2/ThreeNinetyOne/Eleven/Last.lean) [两组响应和一个缺项](lean-eleven390.md)，在特征 7 下排除所有余型 |
| 12 | $(260,390)$ | [Four](../J2/ThreeNinetyOne/Four.lean) 三重覆盖的四重根处有六个零矩 |
| 13 | $(260,390)$ | [Quint](../J2/ThreeNinetyOne/Quint.lean) 五重终角的首个留数非零 |
| 14 | $(260,390)$ | [Thirteen](../J2/ThreeNinetyOne/Thirteen.lean) 孤立的十三重根 |
| 15 | $(260,390)$ | [Single](../J2/ThreeNinetyOne/Single.lean) 五重根处第 62 项非零 |

[`MinBad.only_390`](../J2/ThreeNinetyOne/Remaining.lean) 从最小反例提取第 11 条的见证。该路径的公共根重数为 11。[原始路径的矛盾](../J2/ThreeNinetyOne/Eleven/Last.lean) 与上一界 $390\le\deg Q$ 合用，得到 [`MinBad.three_hundred_ninety_two_le` 和 `jc2_le_391`](../J2/Degree395.lean)。接上[下一段归约](lean-395.md)后，最小反例的较大次数至少为 396。

## 复核

```sh
python3 tools/lean_memory.py --wait lake build J2.ThreeNinetyOne.Remaining J2.ThreeNinetyOne.Eleven.Last
python3 tools/lean_memory.py --wait lake build J2.Degree395 J2
python3 tools/lean_memory.py --wait lean -DautoImplicit=false Checks/Degree395.lean
python3 tools/lean_memory.py --wait lean -DautoImplicit=false Checks/Axioms.lean
```
