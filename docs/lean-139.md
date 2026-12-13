# 135 至 139 次的证明导读

[主文件](../J2/Degree139.lean)给出 `J2.jc2_le_139`。[独立检查](../Checks/Degree139.lean)只使用原始的多项式、偏导、次数界和代数等价。以下所有计算都在任意特征零代数闭域上进行。

## 同时限制两条边

[消元](../J2/Primitive/Correction.lean)在 $Q^r$ 上加减带有参数幂的 $P^iQ^j$。横向和新取的局部权必须同时满足界。[严格切口](../J2/Primitive/Strict.lean)表明，若首列上所有对易项的外部次数都被 $D$ 整除，且 $c<(r+s)D$，则真分裂不可能严格早于临界斜率。[整数筛选](../J2/Primitive/Test.lean)只在有充分互素条件时使用该结论。

[内核枚举](../J2/OneThirtyFive/Cases.lean)在这个区间内留下三个候选，次数对都是 $(90,135)$。下表按 $(M,B,u,v,D,c,k)$ 记录。

|参数|排除方法|
|---|---|
|$(24,9,3,1,3,2,8)$|另一重根的限制和商的负一次系数|
|$(36,9,9,2,9,7,4)$|二次换元后比较八次和十二次首项的变分|
|$(33,12,3,1,3,2,8)$|带权负一次系数和正文 §4.25 的整数表|

第一支的最高水平行固定为 $(36,9)$。[横向移动](../J2/Primitive/Horizontal.lean)使任何另一个足够重的根产生更小的实际穿越边，枚举已排除它。于是 $Q/P$ 的负一次系数为多项式。[方向界](../J2/OneThirtyFive/Short.lean)给出次数严格小于 3，而[八重根处的计算](../J2/NinetyNine/EightEntry.lean)给出第三项非零。

## 四重根和五行方程

沿第二支的[坐标变换](../J2/Parabolic/Transform.lean)，[极点处的次数界](../J2/Parabolic/Pole.lean)把两分量缩成二次与三次，写为
$$
A X^2+D X+F,\qquad B X^3+H X^2+I X+G.
$$
系数均为另一变量的多项式。首式满足 $2AB'-3A'B=J\ne0$，次数分别为 8 和 12。[五行比较](../J2/Quartic/Relation.lean)产生多项式 $T,W,V$，次数分别不超过 2、2、1，$W_2,V_1$ 不全为零，且
$$
\deg\bigl(T(2AA''-A'^2)+WAA'+VA^2\bigr)\le8.
$$
对 $A$ 平移并首一化后，用正文 §2.2 的长除把它写为单参数多项式。[精确线性组合](../J2/Quartic/Functional.lean)用第 10 至 17 项消去其他未知量得到 $622592p^7W_2=0$，其中 $p\ne0$。再看第 17 项即得 $V_1=0$。[结论](../J2/OneThirtyFive/Four.lean)无需选择复根或引入模素数的提升假设。

## 八重根和两个反向极点

[局部表](../J2/Eightfold/Input.lean)在平移后满足 $P(0,Y)=f^2,Q(0,Y)=f^3$，$f=Y^8 M$，$\deg M=4$，$M(0)\ne0$。递归判据迫使 $M$ 的各根都是单根，八重根只允许直接 $1/3$。

[支撑归约](../J2/Eightfold/Support.lean)在有限次平移后给出两种可能。第一种是 $\deg_X P\le6,\deg_X Q\le9$。第二种在 $2i+j=24$ 有两个相反的非零根 $z,-z$，重数都是 12。对后一种取
$$
W \equiv (Y^2-z^2X)^3 Q\pmod P,\quad \deg_Y W<24.
$$
[带权长除](../J2/Residue/DivideDir.lean)保持支撑界。反向二次覆盖把 $[X^5Y^{23}]W$ 送到第九阶。两个极点的贡献相同。在其中一个极点放大一次，取到第 20 阶，而分子被 $X^{18+3}$ 整除，所以[这个系数为零](../J2/Eightfold/ReverseMoment.lean)。

正端的轻根到第五阶都不贡献。假设同一个系数为零，在八重根处按 $1/3$ 放大，[余数的首项](../J2/Eightfold/Forward.lean)迫使 $w^6B$ 除以 $A$ 的余数次数不超过 14。这里 $\deg A=16,\deg B=24$ 且 $2AB'-3A'B$ 为非零常数。首一化后，[十一行系数](../J2/Eightfold/Rows.lean)与[标量消元](../J2/Eightfold/Scalar.lean)迫使 $[w]A=0$，与常数项矛盾。这样就得到第一种支撑界。整个比较使用有限精度的多项式恒等式。

## 整数表与四次因子

把横次数 6、9 反向，交换两个变量，再用 $r=X^3M^2,\ s=XM^5$ [清分母](../J2/NinetyNine/EightScale.lean)。这一步和 99 次的整数表共用代码。压低三次平方根的次首项，记二次余式的首系数为 $U$，其下一项为 $Ut$。由[余式方程](../J2/NinetyNine/EightOrder.lean)，每个轻根处 $U^3t$ 的阶恰好为 22，于是
$$
M^7=U L,\quad U^3t=M^{22}G,\quad
13MG-XM'G-3XMG'=-J/3.
$$
最高次比较给 $\deg M+3\deg G=13$。由 $\deg t\le10$ 得 $\deg L\le1$。[再比较一行](../J2/NinetyNine/EightFourth.lean)得
$$
M=L H,\qquad 3p^2=4H-dX^4L^2 .
$$
[两种形状](../J2/Eightfold/Shape.lean)都与微分方程冲突。将 $M$ 的常数项归一后记作 $1+aX+bX^2+cX^3+d_4X^4$。常数 $L$ 给出 $8c=4ab-a^3$。一次 $L$ 时，$H$ 为三次，将平方差分解为两个因子。其中一个为常数，所以 $H$ 是 $1,X^2L$ 的线性组合，给出 $c=2ab,d_4=a^2b$。两种情形均由[六个标量方程](../J2/Eightfold/Auxiliary.lean)推出 $d_4=0$。

[最后一支](../J2/Eightfold/End.lean)和[前两支](../J2/OneThirtyFive/Remaining.lean)合起来排除所有不超过 139 次的最小反例。
