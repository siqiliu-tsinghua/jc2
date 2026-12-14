# 228 至 230 次证明导读

[路径表](../J2/TwoTwentyEight/Table.lean)在 228 至 230 次只留下 228 次的两条路径。[主定理](../J2/Degree230.lean)把两条局部排除接回最小反例。[独立检查](../Checks/Degree230.lean)只使用偏导行列式、次数界和代数自同构。

## $(171,228)$ 的十一重根

对应正文 §3.26。移重根到零后，首行母多项式为 $f=X^{11}g$，其中 $\deg g=4$，$g(0)\ne0$，四个根都是单根。

[外边界与三阶矩](../J2/TwoTwentyEight/Column.lean)把横向次数限制为 $9,12$，再对 $Y^3Q/P$ 用[带权留数消失](../J2/Poles/CappedMoment.lean)。唯一重根承担该行留数。[第一变分](../J2/TwoTwentyEight/Variation.lean)和[角方程](../J2/TwoTwentyEight/Angle.lean)由此推出 $g'(0)=0$。在 $2\cdot11-3=19$ 为素数的情形，[母钟尾项](../J2/GD/PrimeTail.lean)迫使 $g'(0)\ne0$。[这条排除](../J2/TwoTwentyEight/First.lean)无需计算正文中的两个 Hankel 行列式。

## $(152,228)$ 的七重根

[单个七重根](../J2/TwoTwentyEight/Single.lean)的情形由 $Y^2Q/P$ 的矩与 168 次所用的七重角商排除。[两个七重根](../J2/TwoTwentyEight/Twin.lean)的情形按正文 §3.8 把两根移到 $0,1$，记 $S=X(X-1)$。此时 $f=S^7M$，$M$ 为首一二次式，[母钟](../J2/TwoTwentyEight/Mother.lean)满足

$$17S'MT-SM'T-4SMT'=1,\qquad \deg T=8.$$

[母参数消元](../J2/TwoTwentyEight/Elimination.lean)和[不可约性检查](../J2/TwoTwentyEight/Frobenius.lean)给出 20 次方程。[选取剩余特征](../J2/TwoTwentyEight/Place.lean)时另外找到了 5189。此处 $M$ 约化为 $X^2+554X+1220$，两根为 $2253,2382$，两个端点各有[五种角数据](../J2/TwoTwentyEight/Marks.lean)。两个伸缩量的比 $r$ 满足 $r^{17}=\kappa$，其中 $\kappa$ 由有序端点对确定。

[物理行](../J2/TwoTwentyEight/Rows.lean)的前两项为 $S^{12}MD,S^{10}E$。[两个原函数](../J2/TwoTwentyEight/Primitives.lean)满足

$$
\begin{aligned}
2SMU'-9S'MU-SM'U &= D,\\
4SMV'-19S'MV-5SM'V &= 9D^2-16E,\\
M&\mid SM'V+D^2.
\end{aligned}
$$

[外边界分类](../J2/TwoTwentyEight/Sixteen.lean)和[端点条件](../J2/TwoTwentyEight/Input.lean)给出下表。$L,R$ 表示第五行的两个端点插值误差，$D_i$ 表示 $D$ 的第 $i$ 项系数。

|分支|线性条件|方差次数界|
|---|---|---|
|full|$L+R=0$|$\deg(16E-7D^2)\le4$|
|line|$L=R=0$|$\deg(16E-7D^2)\le6$|
|short|$L=R=D_5=0$|$\deg(16E-7D^2)\le7$|
|pair|$D_5=16D_3+(18-14M_1)D_4=0$|$\deg(32E-15D^2)\le6$|

短分支的[二次边首项](../J2/TwoTwentyEight/Short.lean)用偶次支撑和八重根确定。保留这个方差界，消去 $V$ 时便有足够的独立方程。

[加权伸缩与约化](../J2/TwoTwentyEight/Finite.lean)保持至少一个非零坐标。[第一组消元](../J2/TwoTwentyEight/FirstSolve.lean)留下 $D(0),D(1),U_{10},D_5$。[第二组](../J2/TwoTwentyEight/SecondRows.lean)同时使用端点值、端点导数、两个轻根处的同余和方差次数界。[投影](../J2/TwoTwentyEight/Projection.lean)证明 $(d,U_{10},D_5)\ne(0,0,0)$，其中 $d$ 是左端点的尺度变量。

[最后的证书](../J2/TwoTwentyEight/Squares.lean)覆盖 $5\times5\times4=100$ 组方程。每组分别把三个坐标的平方写成这些方程和 $r^{17}-\kappa$ 的多项式组合。这个恒等式对任意剩余域扩张仍成立，无需枚举 $r$。三个平方同时为零与投影矛盾。

[线性消元脚本](../tools/certificates/generate228_linear.py)和[平方证书脚本](../tools/certificates/generate228_squares.py)依赖 python-flint 与 SymPy。Lean 直接从微分方程、次数界和端点条件构造待检验的式子，逐一核对脚本给出的组合。
