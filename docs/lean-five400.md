# 400 次第 1 条的五个中心

## 已经核验

[Split](../J2/Five400/Split.lean) 的 `crossing` 用内侧的单根得到母面公共指标 125。每个四重位置都在斜率 1 分为三重和单根。三重根落在 $(D,c)=(16,12)$，只能以斜率 5 终止。

[Level](../J2/Five400/Level.lean) 在保持两个模 4 支撑和同一公共指标的条件下降低外部斜率。[Moment](../J2/Five400/Moment.lean) 的 `input` 给出首一的 $P,Q$，总次数至多 60、80，单项式总次数都是 4 的倍数。局部雅可比是 $Jx^{127}$。在五个母根的任一处，$Q/P$ 的局部留数到第 24 层都为零。令 $L(G)=[y^{-1}]GQ/P$，则 $L(1),\ldots,L(y^3)$ 全为零，$L(y^4)$ 只可能有第 25 层。

[Fork](../J2/Five400/Fork.lean) 和 [Read](../J2/Five400/Read.lean) 已核验每个母根处的 `Scene.terminal`。沿 $y=p(x)+x^6W$，$p(0)=z$，$P=x^{57}A$，$Q=x^{76}B$。末角权界分别是 $-i+5j\le45,60$，首角为九、十二次，源为 $J$。$B/A$ 的首留数由 `Integral364.no_zero` 非零。母根的第 25 到 36 层带权留数只读末角第 0 到 11 层。第 37 层在 $G(0,z)=0$ 时也只读末角第 12 层，证明中在第一次放大时先从权中提出一个 $x$。

[Measure](../J2/Five400/Measure.lean) 在全局和各个末角构造 $K[x]$ 线性读数。末角采用精度 64 的有限整备和一个固定逆元。[Atlas](../J2/Five400/Atlas.lean) 枚举五个位置，`Atlas.sum` 给出逐层求和。[Product](../J2/Five400/Product.lean) 到 [Quintic](../J2/Five400/Quintic.lean) 把四中心证明中的乘积递推用于五个中心。记 $\mu_i$ 为各个末角的 $B/A$ 留数，$C=[x^{25}]L(y^4)$。已核验 $C\ne0$，存在纵向首一五次 $q$，仅含总次数 1、5，且 $q(x,p_i)\equiv0$ 和 $q_y(x,p_i)\mu_i\equiv C$ 都模 $x^6$ 成立。这里从乘积截断得到 $q$，无需显式求解矩阵。

[Move](../J2/Five400/Move.lean) 把五个中心同时提升到 $q(x,p_i)\equiv0\pmod{x^{81}}$，得到 `Fitted`。[Tests](../J2/Five400/Tests.lean) 中 `orthogonal` 给出 $L(qH)=L(q^2H)=0$（$H$ 纵向次数小于 5）。`centered_moment` 的两种取值分别给出 $[W^{-1}]WB/A$ 的前六层和 $[W^{-1}]W^2B/A$ 的首层为零。

[Leading](../J2/Five400/Leading.lean) 到 [Sparse](../J2/Five400/Sparse.lean) 已核验首角稀疏性。取 $r$ 为末角幅度，$v$ 为首留数，$rt^4=v$。把 $W$ 换成 $tW$，两个输出分别除以 $r^3t^9,r^4t^{12}$。令 $b=3+3h$，首角只余
$
 A=W^9+3W^5+bW,\qquad B=W^{12}+4W^8+(6+4h)W^4+4h+8/3,\qquad 6h^2=1.
$
[生成脚本](../tools/certificates/generate400_five.py) 用 SymPy 写出 `Model`、`Reduce` 和 `Eliminate`。由除法余式的前三格和雅可比逐格确定系数。消元用 $x=ag, y=3(ag+h), z=g^4$，不用先除以 $g$。两个贝祖恒等式分别证明行列式不为零和消去最后两式的互素因子。所有等式由 Lean 核验。

[Truncate](../J2/Five400/Truncate.lean) 至 [Balance](../J2/Five400/Balance.lean) 已核验变分。模 $x^4$ 作首一除法，令 $T$ 为 $WB/A$ 的多项式部分。$T(x,0)$ 为留数，首矩消失给出 $WB=AT$ 在 $W^8$ 及以上各列的等式。[生成脚本](../tools/certificates/generate400_variation.py) 把 $A$ 的列号减 1 后与 $B,T$ 的列号一起按模四分组。在第一层的第 2、3 组和第二层的第 3 组作齐次线性消元。第 0 组逐层留下 $[W^4]T$ 一个自由系数，算到第三层已足够。每组由 Lean 检查线性组合及 $6h^2-1$ 的倍式。撤销缩放后，设 $r$ 为该处末角幅度，$v=\mu_i(0)$，$b=3+3h,\ a=4h+8/3$，有
$
 J=-4 b a r^2v^5,\quad x^3\mid A(x,0),\quad
 b B(x,0)\equiv a\mu_i(x)A_W(x,0)\pmod{x^4}.
$

[Source](../J2/Five400/Source.lean) 和 [Shared](../J2/Five400/Shared.lean) 已核验同号。记 $H=q(0,y)$，母边为 $H^4$，公共展开第 125 层为 $\delta H^{23}$。平移到三重根后，子边为 $F=H'(z)^4 W^3(W+D_z)$。子图上的第 100 层 $R$ 满足 $16FR'-92F'R=JF^6$，其最高项为 $\delta H'(z)^{23}W^{23}$。多项式特解给出 $5\delta D_z^2H'(z)^3=J$。与 $vH'(z)=C$ 及变分所得的 $J$ 比较，得到 $(40+80h)C^5=-5\delta$，故五点的 $h$ 相同。

[Divide](../J2/Five400/Divide.lean) 和 [Physical](../J2/Five400/Physical.lean) 已核验五点插值和换元。$P=qH+cx^{60}$，$Q=qT+dx^{80}+ex^{25}H$。取物理坐标 $t=x^{-4},Z=y/x$ 后分别除以 $x^{60},x^{80}$。再平移第二个坐标、缩放第一个坐标。把两个新坐标记作 $x,y$，得到
$
 U=xy+F(y),\quad\deg F=5,\quad \operatorname{jac}(UH,UT+eH)=Jx^2,\qquad Je\ne0.
$

## 曲线上的矛盾

[Restrict](../J2/Five400/Restrict.lean) 取 $n,p$ 使 $y^n H\equiv p(y)\pmod U$。求沿 $U$ 的雅可比，再代入 $x=-F(y)/y$，得到
$
 e y^2 p(yp'-np)=Jy^{2n}F^2.
$
[Pure](../J2/Five400/Pure.lean) 比较非零根的重数。$p$ 若在该处有 $m$ 重根，左边的重数就是 $2m-1$，右边是偶数。于是 $p$ 为单项式，进而 $F=ay^5$、$p=by^{n+4}$。

[Cross](../J2/Five400/Cross.lean) 代入 $(x^4y,x)$，由 $H(-ax^4,x)=b x^4$ 知 $H(x^4y,x)=x^4 W(x,y)$。两个输出提出 $x^9$、$x^4$，记 $w=W(0,y)$。雅可比的首项给出
$
 e w(4w-5(y+a)w')=Jy^2.
$
[End](../J2/Five400/End.lean) 由 $w\mid y^2$ 分别排除常数、一次、二次三种情况，得 `J2.FourHundred.track1`。分支构建和独立公理检查已通过。
