# 390 次第 11 条的两组尾项

目标是排除 [390–391 次表](../J2/ThreeNinetyOne/Table.lean)第 11 条，较小次数 312，较大次数 390。所有下列 Lean 模块均在 [ThreeNinetyOne/Eleven](../J2/ThreeNinetyOne/Eleven) 中。原稿 §5.78 至 §5.81 分别讨论不同首移。Lean 的局部假设目前把晚分裂和未分裂放在同一个方程组中，尚未从中推出矛盾。

## 从路径到四次式

从 [Input.input](../J2/ThreeNinetyOne/Eleven/Input.lean) 取得存在见证，随后用 [Input.late](../J2/ThreeNinetyOne/Eleven/Combine.lean) 排除早分裂，得到平移后的同类输入以及两个 `Box`。早分裂的矛盾依赖 [Nonzero](../J2/ThreeNinetyOne/Eleven/Nonzero.lean) 中四次根第 6、7 项至少一项非零的结论。这个结论已由特征 7 的分类传回特征零。

令 $z=\delta^2/4$ 和 $q=y^2-zx^2$，把小表 $P$ 替换为 $q^{24}P(x/q,(y+\delta x/2)/q)$，大表类似，指数改用 30。[Input.model4](../J2/ThreeNinetyOne/Eleven/Deep.lean) 证明这一换元给出两个多项式 $A,B$，纵向次数上界分别为 4、5，总次数上界为 26、32。记换号后的非零源为 $J$。此时局部雅可比为 $Jx^{49}q^4$。

[Model4.system](../J2/ThreeNinetyOne/Eleven/System.lean) 取 $A=fy^4+ay^3+py^2+ty+\cdots$，$B=gy^5+by^4+\cdots$。记 $D=X\partial_X$。已证明

$$
5(Df)g-4f Dg=-J X^{49},\quad
\deg f=22,\quad\deg g=27,\quad f(0)=\beta^4,\quad g(0)=\beta^5,\quad \beta\ne 0.
$$

方差和第三中心矩分别给出 $X^{12}\mid 8fp-3a^2$ 和 $X^{18}\mid 8f^2t-4fap+a^3$。

## 已经核验的有限方程

[System.sharp](../J2/ThreeNinetyOne/Eleven/Critical.lean) 给出两条修正方程和次数界。[System.coupled](../J2/ThreeNinetyOne/Eleven/Coupled.lean) 进一步消去低阶的 $a,p,t$。下列陈述均在特征零中。取多项式 $h$ 使

$$
h(0)=\beta,\qquad f\equiv h^4\bmod X^{55},\qquad g\equiv h^5\bmod X^{49}.
$$

因而 $h^5$ 的第 28 至 48 项全为零。取 $u,v$ 满足 $43\beta u=-1$，记

$$
L_{e,i}=8(u+vX)(D-e)+i(5u+4vX),\qquad d=L_{6,1}h.
$$

[Drive](../J2/ThreeNinetyOne/Eleven/Drive.lean) 中两条线性微分式为

$$
U=L_{6,0}d-2zX^2(D-5)h,\quad
V=(L_{6,0}-5u-4vX)L_{6,0}d-12uzX^2h-24vzX^3(D-5)h.
$$

取多项式 $w,l$ 和常数 $c,c'$。除 $w_0,w_1,l_0,l_1,l_2$ 外，系数满足

$$
w_j=-c[X^{37+j}]h^7\quad(j\ge2),\qquad
l_j=-c'[X^{31+j}]h^6\quad(j\ge3).
$$

定义 $S_{m,i}(r)=h(D+i)r-m(Dh)r$ 以及

$$
E_2=S_{7,37}(w)-7JU,\qquad E_3=S_{6,31}(l)+6JV.
$$

[Odd](../J2/ThreeNinetyOne/Eleven/Odd.lean) 和 [Coupled](../J2/ThreeNinetyOne/Eleven/Coupled.lean) 一起给出

$$
X^{12}\mid E_2,\quad X^{12}\mid E_3,\quad
7hE_3+9 L_{12,0}(hE_2)\equiv0\bmod X^{18}.
$$

最后一式多用到第三中心矩的第 12 至 17 项。只用前两式时也可调用 [System.tails](../J2/ThreeNinetyOne/Eleven/Tail.lean)。

## 未完成的消元

固定 $h,u,J$ 后，两组方程可对 $v,z,c,c'$ 和五个初值的单项式做线性消元。若改用特征 7，应先处理分母。虽然 [Shapes](../J2/ThreeNinetyOne/Eleven/Shapes.lean) 已分类归一化后的首行，尚未证明 $v,z,c/J,c'/J$ 也能同时约化。在 $f=(1+X)^{13}$ 这一余型，$h^7$ 的第 39 至 48 项全消失，仅降低模数会丢失相应未知量。

另一条思路是从原始平移提取零均值格，参照原稿 §5.78 的 $(D-R)/z$ 展开。现有输入仅保留轻根弧的常数项，若用这条思路应从平移之前补充约束。尚无结论表明现有有限方程单独就足以排除这条路径。
