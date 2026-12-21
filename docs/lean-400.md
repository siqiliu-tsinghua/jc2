# 从 399 次到 400 次

[区间入口](../J2/FourHundred/Last.lean)的 `J2.MinBad.le_three_hundred_ninety_nine` 把最小反例较大次数的上界从 400 降至 399。`J2.jc2_400_of_399` 据此把 400 次结论归约到 399 次。结合 [399 次](lean-399.md)和 [401–404 次空表](../J2/FourOhFour/Last.lean)，[J2.jc2_404_of_398](../J2/FourOhFour/From398.lean) 已证明 `JC₂ 398 K → JC₂ 404 K`。由 [398 次定理](lean-398.md)及上述归约得到 [J2.jc2_le_400 和 J2.jc2_le_404](../J2/Degree404.lean)。

## 路径表

[52 个候选角](../J2/FourHundred/Cases.lean)筛选后有 [35 条路径](../J2/FourHundred/Table.lean)。下表中定理均在 `J2.FourHundred` 下。第 17、18 条以及第 25、26 条各自只在水平质量分拆上不同，同组共用一条排除定理。

| 序号 | 次数对 | 水平质量 | 排除定理 |
| --- | --- | --- | --- |
| 1 | (300,400) | 80 | [`track1`](../J2/Five400/End.lean) |
| 2 | (272,400) | 12 | [`track2`](../J2/FourHundred/Wide.lean) |
| 3 | (240,400) | 70 | [`Five.impossible`](../J2/FourHundred/FiveProbe.lean) |
| 4 | (75,400) | 20 | [`track4`](../J2/FourHundred/Isolated.lean) |
| 5 | (225,400) | 20 | [`track5`](../J2/NineSixteen/End.lean) |
| 6 | (320,400) | 64 | [`track6`](../J2/FourHundred/Parent.lean) |
| 7 | (160,400) | 60 | [`track7`](../J2/FourHundred/DoubleCovers.lean) |
| 8 | (150,400) | 35 | [`track8`](../J2/FourHundred/TripleEight.lean) |
| 9 | (320,400) | 60 | [`track9`](../J2/FourHundred/DoubleCovers.lean) |
| 10 | (300,400) | 75 | [`track10`](../J2/FourHundred/Ten.lean) |
| 11 | (240,400) | 64 | [`track11`](../J2/FourHundred/JointIndex.lean) |
| 12 | (250,400) | 40 | [`track12`](../J2/FourHundred/Twelve.lean) |
| 13 | (250,400) | 40 | [`track13`](../J2/FourHundred/SevenAngle.lean) |
| 14 | (160,400) | 60 | [`track14`](../J2/FourHundred/Thirteen.lean) |
| 15 | (300,400) | 80 | [`track15`](../J2/FourHundred/FourSide.lean) |
| 16 | (300,400) | 45 + 45 | [`track16`](../J2/Pair400/End.lean) |
| 17 | (160,400) | 52 + 4 + 4 | [`track17`](../J2/FourHundred/Isolated.lean) |
| 18 | (160,400) | 52 + 8 | [`track17`](../J2/FourHundred/Isolated.lean) |
| 19 | (300,400) | 80 | [`track19`](../J2/FourHundred/Nineteen.lean) |
| 20 | (320,400) | 60 + 4 | [`track20`](../J2/FourHundred/Quintuples.lean) |
| 21 | (240,400) | 60 + 4 | [`track21`](../J2/FourHundred/SixthMinor.lean) |
| 22 | (160,400) | 60 | [`track22`](../J2/FourHundred/TwentyTwo.lean) |
| 23 | (240,400) | 60 | [`track23`](../J2/FourHundred/FifteenThree.lean) |
| 24 | (160,400) | 60 | [`track24`](../J2/FourHundred/TwentyFour.lean) |
| 25 | (300,400) | 60 + 10 + 5 | [`twentyFiveSix`](../J2/FourHundred/TwentyFive.lean) |
| 26 | (300,400) | 60 + 15 | [`twentyFiveSix`](../J2/FourHundred/TwentyFive.lean) |
| 27 | (160,400) | 65 | [`track27`](../J2/FourHundred/EightAngle.lean) |
| 28 | (240,400) | 65 | [`track28`](../J2/FourHundred/TwentyEight.lean) |
| 29 | (240,400) | 70 | [`track29`](../J2/FourHundred/TwentyNine.lean) |
| 30 | (300,400) | 70 | [`track30`](../J2/FourHundred/Index.lean) |
| 31 | (300,400) | 76 + 4 | [`track31`](../J2/FourHundred/Third.lean) |
| 32 | (300,400) | 80 | [`track32`](../J2/FourHundred/Index.lean) |
| 33 | (300,400) | 80 | [`track33`](../J2/Twelve400/End.lean) |
| 34 | (300,400) | 80 | [`track34`](../J2/Fourteen400/End.lean) |
| 35 | (300,400) | 80 | [`track35`](../J2/Sixteen400/End.lean) |

## 两条末段证明

- 第 1 条的[五中心证明](lean-five400.md)从五个三重中心的留数矩读出同号关系和插值条件。将原多项式限制到五次曲线，用根重数的奇偶性和最后一次放大排除。
- 第 16 条的[两角证明](lean-pair400.md)用两个九重中心得到互为反转的两张表。沿两条五阶曲线同时提升到模 $q^{10}$，再由模 31 的比较和第二修正的消元推出反转对称。反转固定点处的两个导数同时消失，与非零雅可比源矛盾。

## 核验

单独构建 `J2.FourHundred.Last` 的 4487 项和 `J2.FourOhFour.From398` 的 4527 项均通过。两个次数归约定理和两个最小反例上界引理分别经 `#print axioms` 核验，只使用 `propext`、`Classical.choice`、`Quot.sound`。
