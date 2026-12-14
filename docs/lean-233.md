# 231 至 233 次证明导读

[路径表](../J2/TwoThirtyOne/Table.lean)只留下 231 次的三个次数对，均属于正文 §3.36。[主定理](../J2/Degree233.lean)将排除结果接回最小反例。[独立检查](../Checks/Degree233.lean)从常值非零偏导行列式出发，结论给出代数自同构。

## 单个重根

取正向母根为零，$P(0,Y)=f^r$，$Q(0,Y)=f^s$。以 $GQ$ 除以关于 $Y$ 首一的 $P^p$，读余式中 $X^iY^{p\deg_Y P-1}$ 的系数。这个量是全体有限极点的留数之和。

|次数对|$(r,s)$|母根重数|终端斜率|$p$|$i$|权 $G$|
|---|---|---|---|---|---|---|
|$(63,231)$|$(3,11)$|4|$8/11$|3|8|$Y(Y-\alpha X)$|
|$(66,231)$|$(2,7)$|4|$5/7$|2|10|$Y$|
|$(99,231)$|$(3,7)$|5|$4/7$|2|4|$Y$|

[负时钟](../J2/Poles/ClockTwo.lean)与[外侧归一化](../J2/Poles/SmallSector.lean)把问题移到对角线。第一行的 $\alpha$ 由对角线上的另一根确定，重合时取零。[二倍高度的二次权](../J2/Residue/DoubleMoment.lean)和[三倍高度的一次权](../J2/Residue/TripleMoment.lean)分别证明总留数为零。等号情形使用[分母幂的极点界](../J2/Residue/RationalSharp.lean)。

[正向局部化](../J2/Poles/SingleMoment.lean)逐个排除单根的贡献。在终端角上，前两行由[线性压缩的 GD 递推](../J2/GD/LinearResidue.lean)给出非零值。最后一行由[奇次源和二次压缩](../J2/GD/QuadraticFirst.lean)证明一次系数非零。[三种单重簇](../J2/TwoThirtyOne/Single.lean)均告矛盾。

## $(66,231)$ 的两个四重根

把两个中心移至 $0,1$，此时 $p=3,\ i=5$。取 $S=Y(Y-1)$ 和[四次试验多项式](../J2/TwoThirtyOne/Weight.lean)

$$G=S(S-aXY+dX).$$

两个正向中心的初始项都是 $Y^2$。在反向若对角线分裂成 $12+6$，[后继边](../J2/Poles/NextDiagonal.lean)和[负时钟的整极点](../J2/Poles/OuterFacePole.lean)排除大根提前分裂的可能性，并给出[两侧的横向界](../J2/Poles/SplitTriple.lean)。取 $a$ 为小根位置，调整 $d$ 消掉小根处可能取等的项，得到[总留数为零](../J2/TwoThirtyOne/Split.lean)。其余外图由[三倍高度的斜率范围](../J2/Poles/TripleRange.lean)和[唯一旋转轨道](../J2/Poles/SingleOrbit.lean)控制，[同样得到零](../J2/TwoThirtyOne/Small.lean)。

因此[两处留数互为相反数](../J2/TwoThirtyOne/Pair.lean)。设 $f=S^4(Y+c)$，在 $z=0,1$ 的局部幅值为 $u_z=z+c$。由[精确留数公式](../J2/GD/TerminalValue.lean)和[五次幂定律](../J2/TwoThirtyOne/Law.lean)可得

$$4J+35u_z^4v_z^5=0.$$

$J\ne0$ 和 $v_0=-v_1$ 迫使 $H(c)=c^4+(1+c)^4=0$。[母钟](../J2/TwoThirtyOne/Mother.lean)约去公共因子后给出三次式 $T$，满足

$$5S'(Y+c)T-ST-3S(Y+c)T'=1.$$

取零至四次系数得 $F(c)=7c^4+14c^3+6c^2-c+1=0$。Lean 直接检查

$$(12c^2+12c+22)F(c)+(-42c^2-42c+13)H(c)=35.$$

这就[排除了最后的双根情形](../J2/TwoThirtyOne/End.lean)。
