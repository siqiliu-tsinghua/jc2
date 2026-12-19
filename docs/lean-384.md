# 384 次的分支证明

[路径表](../J2/ThreeEightyFour/Table.lean)以 `Sieve.to384` 核验 `afterNine 384 384` 的 30 行。以下行号从 1 开始。已逐条验证 9 行，余 21 行，尚未合并次数定理。

| 行号 | 次数对 | 排除证明 |
| --- | --- | --- |
| 8、10、13 | (288,384) | [Eleven](../J2/ThreeEightyFour/Eleven.lean)。十一重根以外均为单根。中间边分别有方向 $(10,3),(7,2),(4,1)$，传递三阶极点后，水平比恰为 3。平移给出梯形支撑，三次权的第四格为零，与十一重角矛盾。 |
| 12 | (256,384) | [Eight](../J2/ThreeEightyFour/Eight.lean)。两处水平重心的质量都是 56。重选重心只能回到同一分支，分别应用八重根的第九格，合并极点界。 |
| 14 | (288,384) | [Eleven](../J2/ThreeEightyFour/Eleven.lean)。在十八重根和二重根上检查两层共同指标，候选列表为空。 |
| 15 | (288,384) | [Twenty](../J2/ThreeEightyFour/Twenty.lean)。二十重根在 $1/2$ 处分裂，两个轻水平根仍允许用 `ThreeSixty.controlled`。逐阶证明第 13 格及以前各点的矩都为零，再读第 14 格二次权。经双覆盖降到 [TripleTwenty](../J2/TripleTwenty/Read.lean) 的第 5 格零次权和二次权。 |
| 21–23 | (256,384) | [High384](../J2/High384/End.lean)。额外水平根上第二个主子式无极点。第 22、23 条的水平重数列分别为 `[88,4,4]` 和 `[88,8]`，对应同一个 `Routed` 命题。 |

下一步处理第 16 条。正向列可能有一个或两个十一重根。单根组可以直接使用 `ElevenLink.frame_direct`。双根组需要把 [372 次](../J2/Eleven372/End.lean) 的两个幅值检验推广到额外水平质量为 3 的情形，已由 [Light.regular](../J2/ThreeEightyFour/Light.lean) 证明零至六次权在该轻点都正规。用到 [Fraction.regular_below_ratio](../J2/RationalMoment/BelowRatio.lean)，其余非零极点重数至多 9，高度比为 8。

[Eleven372.Pair](../J2/Eleven372/End.lean) 的第三、第四格比较已经拆到 `Poles.Face` 和局部 `Piece` 上，原 372 次分支仍通过。接下来平移、伸缩两个根到 0 和 1，用 `Pair.survives` 取得第三格非零，依照 `ElevenLink.frame_direct` 用 `Horizontal.crossing_shift` 取得横向次数界 9、12。可直接用 `Moment.Box.cutoff` 检验各幂次的第四格，再用 `Vanishing.cubic`、`Pair.incompatible`。这条较短的路线无需先搬运轻点的正规性。

```sh
python3 tools/lean_memory.py --wait lake build J2.ThreeEightyFour.Eleven J2.ThreeEightyFour.Eight J2.ThreeEightyFour.Twenty J2.ThreeEightyFour.Light J2.High384.End
```
