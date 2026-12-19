# 第 30 条的四个三重根

本页接续[第 30 条的十二重根](lean-384.md#第-30-条的十二重根)。符号限于指标 56、四个三重根这一支。这支已由 `Column.three` 排除。对应的 Lean 模块列在最后。

## 偶数行与分解

设 $C$ 为四个三重根的首一四次多项式，子表 $P,Q$ 首行为 $C^6,C^9$，源为 $\mathrm{localJac}_{8,12}(P,Q)=Jx^{14}$。偶数行按 $t=x^{-2}$ 读作 $p=x^{-8}P,\ q=x^{-12}Q$，则 $2(p_tq_z-p_zq_t)=Jt^2$。形式运算可以一直留在 $K[x,z]$，取 $x$ 的行号 $2j$ 对应 $p$ 的 $t^{4-j}$ 或 $q$ 的 $t^{6-j}$。

由 `Attached.lift`，共同展开在行 14 前仅有 $x^4PQ,x^8P^2,x^{12}Q$ 三种修正。平移 $Q$ 一个 $x^4P$ 的常数倍和 $x^{12}$ 的常数倍，再平移 $P$ 一个 $x^8$ 的常数倍，可以安排 $x^{14}\mid Q^2-P^3$。这不改变源、奇偶性和支撑界，也不改变 $p$ 的三个高次系数及一次系数。

三重根末角的支撑使 $C^4\mid P_2$ 和 $C^2\mid P_4$。因而有多项式 $B,N,D,E$ 满足
$$
 p=C^6t^4+2C^4B t^3+C^2(B^2+2N)t^2+(D+2BN)t+(E+N^2)/C^2 .
$$
写 $A=C^3t^2+CBt+N/C,\ L=Dt+E/C^2$，则 $p=A^2+L$，$q=A^3+3AL/2+3D^2/(8C^3)$。验证 $q$ 可先乘 $8C^3$，对两个式子的差与和相乘，利用行 14 整除性、非零首行和次数上限 12 取等。

## 雅可比方程

记 $F=E-DB/2$。展开 $-3L(A_t L_z-A_zD)+3(D^2/C^3)'(2AA_t+D)/4=Jt^2$。二次项给
$$
 3(7C'DF-2C(DF)')=J .
$$
于是 $C,D,F$ 两两互素，$DF$ 只有单根。对 $D$ 的每个根，常数项和一次项分别给 $B(CE'-2C'E)=0$ 与 $D'BC+2(CE'-2C'E)=0$，故 $B=0$ 且 $CF'=2C'F$。微分二次项的方程即得 $D\mid 2CD''+3C'D'$。

## 用轻根约束次数

目标是 $\deg D\le6,\ \deg F\le8$。两上界从二次项方程自动同时取等。可先用平移不变量免去在外侧展开根。对任意四次式 $\sum a_jt^j$，使用
$$
 I=8a_4^2a_1-4a_4a_3a_2+a_3^3,\qquad
 H=64a_4^3a_0-16a_4^2a_2^2+16a_4a_3^2a_2-3a_3^4-16a_4^2a_3a_1 .
$$
它们在平移 $t$ 后不变。代入 $p$ 得 $I=8C^{12}D,\ H=64C^{16}F$。在母表中平移到十二重根并乘同一归一化常数，记所得多项式为 $U$。其 $32-2j$ 次齐次部分 $U_j$ 在 $y\mapsto xy$ 下变成 $x^{32-2j}a_j(y)$。这里可以采用平移常数项以前的 $p$，平移只令 $F$ 改变一个 $C^2$ 的常数倍。将 $U_j$ 代入 $I,H$ 后两式分别齐次 78、104 次。

在轻根的弧上 $U$ 有深度 32。作用 $32-x\partial_x-y\partial_y$，各 $U_j$ 乘 $2j$，深度至多损失 8。故平移 $t\mapsto t+1$ 后的系数 $\sum_{j\ge i}\binom ji U_j$ 至少有深度 $32-8i$。由平移不变性，$I,H$ 至少有深度 24、32。轻根非零，齐次多项式在这里有该深度，意味着最高 $y$ 次分别至多 $78-24$ 与 $104-32$，正好得到所需次数界。

## 最后的两个参数

把 $C$ 平移成 $(X^2+a)^2+bX+c$。`Gaps` 与 $C$ 无重根推出 $bc\ne0$。缩放为 $(X^2+h)^2+40(1-h)(X+1)$，其中 $h^2+14h-19=0$。对首一化后的 $D$，二阶式的商形如 $132X^2+uX+v$。依次读取高次系数确定 $D$ 的其余六项，尚有两项约束。还需与 $DF$ 的一阶式合并消元。

## 已核验

- `Column.odd_rows` 给出前四个奇数行消失。[TwelveEven](../J2/ThreeEightyFour/TwelveEven.lean) 的 `Attached.ends` 和 `Column.even_table` 已证明两表的行号上限为 8、12 且所有奇数行均为零。
- [TwelveAdjust](../J2/ThreeEightyFour/TwelveAdjust.lean)、[TwelvePack](../J2/ThreeEightyFour/TwelvePack.lean)、[TwelveSix](../J2/ThreeEightyFour/TwelveSix.lean) 已证 `Column.even_pair`，包括归一、四次表的多项式因子和完整的六次表。代码以 `T` 表示节点多项式，`squarePart` 和 `tailPart` 分别表示乘 $Cx^4$ 后的 $A$ 和乘 $C^2x^2$ 后的 $L$。
- [TwelveJac](../J2/ThreeEightyFour/TwelveJac.lean) 的 `EvenPair.rows` 读取所有三行，其中 `lastFactor B D E` 为 $2F$。已由 [TwelveFactors](../J2/ThreeEightyFour/TwelveFactors.lean) 的 `EvenPair.at_root` 和 `EvenPair.differential` 证明 $D\mid 2CD''+3C'D'$。
- [TwelveDepth](../J2/ThreeEightyFour/TwelveDepth.lean) 已证 `depth_degree` 和 `step_depth`。[TwelveInvariant](../J2/ThreeEightyFour/TwelveInvariant.lean) 的 `Attached.invariants` 取平移后各格的 384 倍，证明两个不变量的次数分别不超过 54 和 72。
- [TwelveBounds](../J2/ThreeEightyFour/TwelveBounds.lean) 的 `Column.factors` 已核验 `Factors T D R`。这里 $R=D(2F)$ 恰为 14 次，$D$ 为 6 次，$D\mid R$，且两式 $7T'R-2TR'=c\ne0$ 和 $D\mid 2TD''+3T'D'$ 均已证明。
- [TwelveAffine](../J2/ThreeEightyFour/TwelveAffine.lean) 的 `Column.special` 已得 $h^2+14h-19=0$ 和 `Factors (special h) D R`，其中 `special h` 为 $(X^2+h)^2+40(1-h)(X+1)$。
- [TwelveQuotient](../J2/ThreeEightyFour/TwelveQuotient.lean) 与 [TwelveLinear](../J2/ThreeEightyFour/TwelveLinear.lean) 已证 `Factors.normal`、`quotient`、`second_at`、`first_at`、`prod_at`，二阶式的商恰为 $132X^2+xX+y$。
- [TwelveRecurrence](../J2/ThreeEightyFour/TwelveRecurrence.lean) 核验六次因子、十四次母和八次商的系数方程。[TwelveDivision](../J2/ThreeEightyFour/TwelveDivision.lean) 用指定首项清除分母。[TwelveIdentity](../J2/ThreeEightyFour/TwelveIdentity.lean) 用二阶式的两格、乘积式的四格及参数二次式组成非零整数。证书由[生成脚本](../tools/certificates/generate384_factors.py)给出，Lean 内核核验所有恒等式。
- [TwelveFinish](../J2/ThreeEightyFour/TwelveFinish.lean) 的 `Finite.exclude` 已得矛盾。[TwelveThree](../J2/ThreeEightyFour/TwelveThree.lean) 的 `Column.three` 合并前面的两点情形，证明指标 56 只余三个三重根和三个单根。
