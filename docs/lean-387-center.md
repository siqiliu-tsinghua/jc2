# 387 次第 5 条的三点情形 (2,3)

下列推导给出[第 5 条路径](lean-389.md)中中央分裂的二次余式。

## 中央 30 重根

负端有外点 ±z，各重 18，原点重 30。对原点作一次积分变换，令 P₁ = x⁻³⁰ P₀(x,xY)。
[TwoRoute](../J2/ThreeEightyNine/TwoRoute.lean) 证明其边界次数为 30，所有根的重数 k 都是 6 的倍数。
在这些根上取斜率 i/j，只要 ik < 24j 且有相应权界，下一张面的根重数仍为 6 的倍数。
证明将第二张面送回原坐标的 (i+j)/j 方向，沿同一条路线同时传递 6 ∣ 9k′ 和 6 ∣ 2k′。

[TwoCover](../J2/ThreeEightyNine/TwoCover.lean) 构造了一个首一二次式 M，使每个根处的阶数至少为 s = ⌊k/12⌋。各 s 之和至多为 2，缺的次数可补 X。
在行 723+d (d ≤ 10)，若测试 G 满足 G(x,xY) = xᵈ(M(Y)U + x²V)，则 [TwoCentral](../J2/ThreeEightyNine/TwoCentral.lean) 的 `Twin.central_zero` 排除了中央贡献。
提出 xᵈ 后只需在第 752 行估计。第一条斜率取终点 24/k 或在此之前第一次展开的 i/j。
由因子估计，非零要求 24j ≤ (2j − min(si,2j)) k。若仍可能非零，就在展开后的子点再估计，
要求 24j − ik ≤ (2j − (s+1)i) k′。P₁ 的 x 指数均为偶数，平移 Y 后仍如此，面上 Y 的指数相差 j 的倍数，
i 为奇数时相差 2j 的倍数。结合重数整除，第一次估计后只余下列情况。

| k | i | j | k′ 上限 | 24j − ik | (2j − (s+1)i) k′ 上限 |
|---|---|---|---|---|---|
|18|2|3|6|36|12|
|24|1|2|6|24|6|
|30|1|2|6|18|6|
|30|2|5|6|60|24|

## 外点与正端测试

设外点分支为 Y = z + cx + dx² + O(x³)，对称点为 Y = −z + cx − dx² + O(x³)。
取 H = Y² − z² − 2cxY + (c²−2zd)x²，其最高齐次部分对应 R = (X−c)²−2zd。
在第 725 行对 H 乘 M 的齐次化作测试，得到 μ₀(MR)=0。此处 μᵣ = row T (3+r)。
写 MR = φF + L，F 为母方程的首一三次，φ 首一一次，则 μ₀ 的首个非零矩迫使 L 的次数至多为 1。
令 Q 为 H 乘 M 的齐次化减去 x³ 乘 L 的一次齐次化。令 q 的首项为 F，
修正项为 −z²(Y−bx)，选 b 使 F−(X−b)R 次数至多为 1。
在第 719+d 行用 qQ、YqQ、Q²、YQ² 读一次矩，[Three.shifted](../J2/ThreeEightyNine/TwoRank.lean) 得到 μ₁(F²φXⁱ)=0 (i=0,1,2)。
[Three.short_jet](../J2/ThreeEightyNine/TwoRemainder.lean) 又得到 α ≠ 0、V 和次数至多为 2 的 E，使得
φV = αF² + E 且 F² ∣ N−V，N = numer T F 1。若 α = 0，则 V 至多一次，与 Three.no_affine 矛盾。
这里 α = μ₁(F²)。恒等式不要求 φ 和 F 互素。[三点消元](lean-387-jet.md)结合了这个余式、母方程、三点处的极值和导数条件。
