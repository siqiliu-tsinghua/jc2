# 390 次第 11 条的两组尾项

已排除 [390–391 次表](../J2/ThreeNinetyOne/Table.lean)第 11 条，较小次数 312，较大次数 390。所有下列 Lean 模块均在 [ThreeNinetyOne/Eleven](../J2/ThreeNinetyOne/Eleven) 中。原稿 §5.78 至 §5.81 分别讨论不同首移。Lean 的局部假设把晚分裂和未分裂放在同一个方程组中，[ThirteenOne](../J2/ThreeNinetyOne/Eleven/ThirteenOne.lean) 将问题化到指数 7，[ShortFinish](../J2/ThreeNinetyOne/Eleven/ShortFinish.lean) 排除该余型。结论见 [`J2.ThreeNinetyOne.track11`](../J2/ThreeNinetyOne/Eleven/Last.lean)。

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

## 轻根平移的缺项和两组导数

[Anchor](../J2/ThreeNinetyOne/Eleven/Anchor.lean) 利用反向的斜率界保留 $\deg t\le4$。经过二次换元，[MeanWeight](../J2/ThreeNinetyOne/Eleven/MeanWeight.lean) 证明对称坐标的均值 $b$ 必须满足

$$
[X^5] b F^3(F-DF)=0,\qquad F=b^2-zX^2,\qquad hb+d\equiv0\pmod{X^6}.
$$

[Conditions](../J2/ThreeNinetyOne/Eleven/Conditions.lean) 中的 `conditions` 从第 11 条的路径见证直接给出以上条件以及 `Coupled` 的两组方程。[Divided](../J2/ThreeNinetyOne/Eleven/Divided.lean) 取 $r=c h^7+X^{37}w$ 及 $s=Dr/7$，得到 $hs-rDh\equiv JX^{37}U\pmod{X^{49}}$，$r,s$ 次数均不超过 38。第三矩相应的指数为 6 和 31，次数界为 33。上述结果及 `Nonzero.reduce_rows` 已通过构建和公理检查。

## 射影约化

[Direction](../J2/ThreeNinetyOne/Eleven/Direction.lean) 中的 `Conditions.lift` 已核验。先用 `UnitRows` 将首行归一到 $h(0)=1$，再同时约化 $u,v,z$，使剩余域中的三个参数不全为零。每组导数方程分别对 $(r,s,J)$ 取一个共同尺度。由 `ResponseScale`、`ResponseReduce`、`MeanReduce` 在特征 7 中保留两组非零的射影坐标和均值缺项，无需预先证明 $c/J,c'/J$ 为整。剩余域中不能直接假设任一源非零，因此同时保留特征零的 `Lifted`，可由 `Lifted.scale` 再作单位缩放。四个相关定理已核验公理依赖。

## 混合型和二次因子

- 设 $L_a=1+aX$。混合型取 $h=L_a^{40}L_b^{13}L_c$。对数导数 $Dh/h=q/p$ 满足 $\deg p,\deg q\le 4$，清掉 $p^2$ 后第二方程可由模 $X^{49}$ 提升为等式。$Dr=0$ 和低阶条件给出 $r=r(0)B^7$，$B$ 是 $h$ 到 5 次的截断。$BL_b=L_a^5L_c-(b-a)^5(b-c)X^6$。若 $b=c$，先由第 98 格推出矛盾。否则 $B(-1/a)\ne0$，所以方程的源非零。两处重极令 $u=v=0$。若 $c=0$，比较最高次。其余情形在各个真极处有 $r(x)=2Jzx^{39}$。代入 $B$ 可得 $b^4(2c-a-b)^7=c^4(b-a)^7=a^4(b-c)^7$。与第 98 格得到的 `Mixed.high a b c = 0` 合并，按 $b$ 归一后有 23 次的线性组合证书。`Response.clear`、`Mixed.exclude`、`Model.no_mixed` 已通过 Lean 核验。生成脚本见 `tools/certificates/generate390_mixed.py`。

- 接着由 `Remnant` 处理二次因子。`Compact` 证明第二方程允许去掉七次幂单位。令 $H=L_a^k t$，$k=5,6$，$t(0)=1$，$1\le\deg t\le2$。若 $t(-1/a)\ne0$，两处极点迫使第二源非零，继而 $v=au$；最高次给出 $2z=(\deg H-2)v^2$。故可归一到 $a=u=v=1$。`Minor` 利用 $r\equiv r(0)H^7\bmod X^{42}$ 和 $\deg s\le38$，在第 39–41 项取得两个行列式条件。与均值的第 5 项联立后，用 `tools/certificates/generate390_quad.py` 生成四份消元证书，次数分别为 12、21、14、20。`QuadEval`、`QuadReject` 负责解释和使用这些证书。
- 负跳跃型若 $t=L_aL_b$，第 49 项进一步给出 $b^4(b-a)^2(b+2a)=0$。已经核验 `Model.remnant`，它把 $f$ 限制为 $L_a^i$，$i\in\{2,3,7,11,13,17,21,22\}$，或 $L_a^7 L_{-2a}^4$。其中 $i=2$ 已由 `Negative98` 排除。`Conditions.eight` 归一到 $a=1$ 后只余七种纯幂和一个双因子型，已单独构建并核验公理。限制模 7 后，第二、第三源均可能因射影归一化而消失，不能直接假设非零。

## 负 98 型已排除

`Eight` 经 `Rescale` 把 $a$ 归一到 1，同时保留特征零的两组非零源。以下用 $A=1+bX$，$b=f_1/2$，其余数为 1。$p=f_2-b^2$ 的余数为 0，$Q=A^2+pX^2$。以下同余保留到第 48 项为止。

1. `Binary`、`BinaryWeights` 计算 $[X^i]A^lQ^n$。$p^k b^{i-2k}$ 的系数是 $\binom nk\binom{2(n-k)+l}{i-2k}$。用内核判定三个小范围的整除性。按 $7,p^{14},f-Q$ 所有系数的共同尺度作射影化。若 7 消失，因 $h^{147}\equiv 1+7w$（`SevenPower`），$f^{38}-g$ 在同一尺度下也消失。令 $R$ 和 $y$ 为 $f-Q$ 和 $p^{14}$ 在此尺度下的余数。比较第 28 至 48 项有 $38(1+X)^{25}R$ 与 $p^{14}$ 那一列的和为零。第 48 项只有 $3y$，再由 $X^3\mid R$ 得 $R=0$，矛盾。这给出 $7\mid p^{14}$ 和 $7\mid(f-Q)$（`BinaryGap`、`BinaryLift`）。
2. 写 $B=Q^{37}$，$h\equiv B+7w$。对 $(h^6Dh-B^6DB)/7$ 取余数得到 $D(\bar B^6\bar w)$。又 $\bar B^2\equiv1+X$，故 $A(h^5-B^5)/7$ 的余数是 $5\bar B^6\bar w$。第 39、40、41 项中 $Ag$ 次数太小，$AB^5/7$ 由上面的二项式系数核验消失。故这三项的 $h^6Dh/7$ 与 $D(Q^{259})/49$ 余数相同，依次为 2、5、2。见 `BinaryDerivative`。
3. `Visible` 从原第二方程同时减去 $r_0 h^7$ 和 $r_0 h^6Dh$，再除以 $JX^{37}$，得 $w,q$。前五格 $(i+37)w_i=7q_i$ 中，左因子都是单位。`VisibleReduce` 从 $hq-(Dh)w\equiv U$ 归纳得到 $q_i$ 为整，$w_i$ 余数为零，且 $q_2,q_3,q_4$ 的余数正比于 2、5、2。由 $\bar h\equiv(1+X)^4\bmod X^6$，$q_3+q_4=0$ 给出 $768(u-v)^2=0$，$q_2+q_3=0$ 再给出 $z=u^2$。均值缺项不允许这个方向。见 `VisibleConflict`、`Negative98`。`DoubleMinus.no_square` 已在归一后的特征零见证下证明矛盾。

## 正 98 型已排除

这是 $i=22$，首行的余数为 $A^{22},A^3$，$A=1+X$。`CubicNormal` 的 `DoublePlus.normal` 先用单位将 $g_1$ 精确归一到 3。记 $S=A^3+p AX^2+qX^3$，$p=g_2-3,\ q=g_3-1-p$，则 $X^4\mid g-S$。

- 取共同尺度 $7=t^{21}e,\ p=t^2P,\ q=t^3Q$，三个大写或小写参数 $e,P,Q$ 中至少一个为单位。模 $X^{49}$ 有 $h^{49}\equiv1+7w$，故 $f\equiv g^{481}$ 到模 343，因为 $5\cdot481=4+2401$。`CubicGap` 的 `Basis.bound` 已证明 $t^{-21}(g-S)$ 为整。按 $t^{21}$ 和 $g-S$ 的所有系数一起射影化，若 $t^{21}$ 消失，比较第 23 至 46 项得 $481A^{19}\bar\Delta$ 这些项全为零，再由 $\deg \Delta\le27$、$X^4\mid\Delta$ 导出矛盾。
- 第 47 项以及第 47、48 项之和分别除以 $t^{23},t^{24}$ 后，`CubicInitial` 已证明 $S^{481}$ 的初式为 $3eP+4PQ^7+P^7Q^3+2P^{10}Q$ 和 $3eQ+4Q^8+3P^9Q^2+5P^{12}$。`CubicTail` 令 $d=S-A^3$，展开 $S^{480}$ 后用 $A^{1421}=1+7U$（截到第 48 项）代回，$481(A^{19}+480A^{16}d)(g-S)$ 的次数至多 46。其余项中 $(g-S)^2$、$7(g-S)$、$d^2(g-S)$ 分别至少含 $t^{42},t^{42},t^{25}$。`CubicCases` 中 `Chart.restrict` 据此证明这两式为零，又用 $e$ 非零得到 $7\mid(g-S)$。`CubicScale` 已证明随后的分类。两式分别乘以 $Q,P$ 后相减是 $P^7(3P^3+Q^2)^2$。非中心情形 $Q\ne0$，$e$ 是单位，且 $P=0$ 或 $Q^2=4P^3$。两种情形都已由 `CubicCorrection` 证明 $(g-S)/7$ 的余数是 $V=A^3(2X^7+X^{14}+X^{21})$。第 23 到 46 项只需比较 $\binom{1443}i/7$ 与 $-481A^{19}V$，再用 `injective_high`。
- 中心情形 $P=Q=0$ 时，把 $7,p,q$ 同乘一个 $d$ 得到非全零余数 $(a,P',Q')$。对第 47、48 项乘 $d/7$ 后，`CentralRow` 证明 $S^{481}$ 的余数为 $a+3P'+5Q'$、$4a+4P'+5Q'$。`CentralHigh` 证明 $U$ 满足 $D\bar U\equiv0\bmod X^{49}$，从而 $A^{19}\bar U V$ 和 $A^{1437}V^2$ 的这两项都消失。`Chart.central` 由此解出 $7$ 整除 $p,q$，且 $p/7,q/7$ 余数为 4、3。
- `CentralValues` 记录第二次修正 $W$（`secondPoly`），第 4 到 6 项分别为 1、4、1。设 $b=p/7-4,c=q/7-3$。`CentralCheck` 核验 $A^3+7(V+4AX^2+3X^3+bAX^2+cX^3)+49W$ 的 481 次幂第 23 至 48 项的整除证书。`CentralUnique` 的 `Chart.precision` 用同一高项单射证明 $g$ 减去这个多项式再除以 49 后余数为零。`read_power` 给出任意次幂的展开，`prediction_coeff` 保留了 $b,c$ 的一阶项。
- `CentralSeven` 用三阶展开对七的倍数次幂多保留一层。取 $5\cdot1921=1+4\cdot2401$ 和 $13447=7\cdot1921$，`low_read`、`high_read` 分别读取 $h$ 和 $h^7$ 到所需精度。
- `SecondSlots`、`SecondDrift`、`Columns` 从第二组方程提取五列，行号 $i=0,\ldots,9$ 对应第 $i+2$ 项。前三个未知数为 $u^2-v^2,uv-v^2,z$，第四个为 $v^2$，第五个为未定比例。`ColumnLimit` 的 `specialize` 同时将第四列及后几行乘 $d$，第五列乘 $e$，若所有系数均为整，则剩余域上也有非零解。中心型取 $d=e=1/7$，`CentralMatrix`、`CentralFront`、`CentralLast` 已核验前五行在剩余域的矩阵
  $$
  \begin{pmatrix}
  0&6&1&4&6\\4&5&3&4&6\\0&0&2&0&0\\3&0&6&3&2\\1&6&0&3&2
  \end{pmatrix}.
  $$
  `central_rank` 用五个显式线性组合排除非零解，`NoCentral` 的 `noncentral` 因此给出 $Q\ne0$ 和 $P=0$ 或 $Q^2=4P^3$。
- 非中心型取 $S=\mathrm{cubic}(p,q)$。在前 49 项模 7 的意义下，`SeventhCongruence` 的 `root_forms` 已核验 $h=S^{59}$、$h^7=S^{70}$、$5h^6Dh=S^{69}DS$。`CubicProducts` 的 `eval_deriv` 先验证第 39 至 44 项的二项式乘积逐项被 70 整除，再在特征零中约去 70。`eval_convolution` 给出所需乘积的整系数展开。
- `CubicArrays` 与 `CubicRows` 已将第 0 至 5 行的前四列、末列的 5 倍分别化为模 7 的整系数展开。`ProjectiveScale` 取 $d$ 使 $dp,dq$ 都整且约化 $B,D$ 至少一个非零，证明 $p^3/q^2$ 的余数 $w$ 满足 $w=0$ 或 $w=2,D=0$，并有 $7d^k/q^l$ 在 $k+l\le 6$ 时约化为零。
- 对 $p^r q^s$ 写 $r=3a+r'$，$s'=s+2a$。乘以 $d^k/q^l$ 后，若 $s'\ge l$ 且 $r'+s'\ge k+l$，其约化仅在第二式取等时可能非零，值为 $w^a B^{r'}D^{k-r'}$。其余项由内核核验整系数被 7 整除。只需查 $2r+3s\le18$，更高项会多出一个 $1/d$。见 `ProjectiveTerm`、`ProjectiveMass`、`ProjectiveMatrix`。取 $e=5d/q^4$，前六行给出
  $$
  \begin{pmatrix}
    0&-1&1&-3B&-2D\\
    -3&-2&3&-B+2D&2D\\
    0&0&2&0&0\\
    -D&3D&-3D&B^2+BD&2B^2-2BD-D^2\\
    -3D&D&-2D&3B^2-BD+D^2&-2B^2+BD-D^2\\
    2D&-2D&0&0&2B^2+2D^2
  \end{pmatrix}.
  $$
- `ProjectiveRank` 消去前三列。剩余的三行两列中，取第一、二行和第一、三行的两个子式，线性组合得到 $D^7$。若两式均消失，则 $D=B=0$，矛盾。`Positive98` 中 `Lifted.no_positive` 排除了 $i=22$，`Conditions.seven` 只余 $i=3,7,11,13,17,21$ 和 $L_1^7 L_{-2}^4$。

## 单跳跃的指数 3 与 17

两型分别有 $\bar h=(1+X)^{13},(1+X)^{41}$（模 $X^{49}$）。两型已由 `TangentEnd` 排除。`tools/certificates/generate390_tangent.py` 可重建两份矩阵证书。

- 设 $A=1+X$，取 $s,t$ 为小参数。在指数 3 型取参考式 $h=A^{13}+sX^2A^{11}+tX^7A^{13}+5t^2X^{14}A^{13}$，$v=1+4s,z=2+2s,c=4+3s,e=0$。指数 17 型取 $s=0$，参考式 $h=A^{41}+tX^7A^{34}+5t^2X^{14}A^{27}$，四个标量的常项相同。这里每个整系数先取模 7 的最小非负代表，$h_7$ 决定 $t$，指数 3 型的 $h_2$ 决定 $s$。
- 把 $7,s^2,st,t^3$ 连同 $h_2$ 到 $h_{48}$ 及四个标量与参考式之差这 55 个量作射影化。`TangentPack`、`TangentLayer`、`TangentTest` 已核验这套加减乘法和满秩判据。每次运算保留常数、$s,t,t^2$ 的系数及余项在共同尺度下的初式。`TangentRows`、`TangentTable` 构造了 26 行四次幂、21 行五次幂、1 行均值、10 行第二方程和 9 行第三方程。指数 3 型再固定第 4、9 个坐标，指数 17 型固定第 1、9、2 个坐标（从 0 数起）。`TangentThree`、`TangentSeventeen` 各选出 55 行，内核核对行的全部系数及左逆乘积，得到两个 `trivial_kernel` 定理。

- `TangentRules` 已证明 67 行运算同时保持剩余映射和两参数初式。`TangentCompare` 的 `Tangent.Normal.impossible` 已证明归一化方程组矛盾。归一化条件为 $h_0=1,h_1=6,u=1$，$h$ 的 49 个系数余数取自 `seed`，$v,z,c,e$ 的余数为 $1,2,4,0$，且 `rows h.coeff 1 v z c e` 的前 67 项为零。这里 $s=h_2-1$ 或 0，$t=h_7-1$ 或 $h_7-5$。`Good.weighted` 对 `errors` 给出非零余数向量，两个 `trivial_kernel` 将其消去。

- 从原式到 67 行的证明在 `TangentCoeff`、`TangentTail`。由 $r-r_0h^m=X^n w$ 取尾，$D=X\partial_X$ 给出 $h(D+n)w-m(Dh)w=mJT\bmod X^{12}$。第 $j$ 列乘 $w_j$ 的系数为 $X^j((n+j)h-mDh)$，依次乘 $n+j$ 并减去该列乘当前的第 $j$ 项即可消元。第二组取 $m=7,n=37$，消去前两列，第三组取 $m=6,n=31$，消去前三列。第二组用 $D(h^7)=7h^6 Dh$ 消去因子 7 后再取剩余。
- `TangentInitial`、`TangentDirection` 用了第二组的前三行。高端列的余数为 $(1,5,3)$，因此 $c=r_0/J$ 整。三行消元给出 $(U-V)^2=0,\ Z=2U^2,\ \bar c=4U^2$，非零条件强迫 $U\ne0$。先缩放自变量使 $h_1=6$，再统一速度使 $u=1$。第三组低端首项余数为 2，高端首项为 0，故第三组的 $r_0\ne 0$ 且 $e=-J/r_0$ 的余数为 0。`Tangent.normal` 于是给出 `Normal`，`Lifted.no_sixth` 得出矛盾。`Conditions.five` 只余 $i=7,11,13,21$ 和 $L_1^7 L_{-2}^4$。

## 负 49 的一次因子

`Lifted.nonzero` 保留了特征零中的 $u\ne0$，由 `Conditions.constant` 和同时缩放 $u,v,z$ 的非零因子得到。因而可用 `MeanAt.scale 1 u⁻¹ u` 将缺项化为 $\operatorname{MeanAt}(h(uX),1,v,z)$，即使 $U=0$ 也保留这条等式。

- `SingleMean` 证明缺项关于 $z$ 的二次项为 $-6t_0^4t_1$，其中 $ht= -\operatorname{drift}(6,1,u,v,h)\bmod X^6$。取 $u=da,v=db$，若 $d$ 的余数为零，先除以 $d$，再把均值式乘回 $d^4$，只剩 $6Z^2(43A)^4(44B-8A H_1)=0$。
- `SingleThird` 的 `Single.active` 假设 $H\equiv 1+X\bmod X^6$ 且第三方程的高端首项非零、次项为零。消去第三方程比例并在特征零中约去 $d$ 后，次项给出 $BZ=0$。若 $U=V=0$，用共同尺度使 $A,B$ 至少一个非零，则 $Z\ne0,B=0$，与前式矛盾。因此 $U,V$ 至少一个非零，且 $VZ=0$。

- `SingleModel` 对 $F=L_1^7 L_b^4$（$b=1,-2$）用 $H\equiv F^{37}\equiv L_1^{14} L_b$ 确定首项，再用 $h_1^{-1}$ 缩放自变量。此时 $h_1=1,H\equiv (1+D X^7)^2(1+X)\bmod X^{49}$，$D=1,3$，用布尔值 `plain=true,false` 区分。第三组高端首项为 $2D^4=2,1$，次项为零。
- `SingleSlots` 用 $VZ=0$ 将均值条件化为 $U^5(3U^2(U-V)^2+U^2Z-Z^2)=0$。`SingleRows` 的 `equations` 共 65 个分量。从 0 起数，第 0–25 行是四次幂，第 26–46 行是五次幂，第 47 行取 $h(uX),1,v,z$ 的均值式，第 48–56 行是第二组以次项为基准的交叉乘积，第 57–64 行是第三组以首项为基准的交叉乘积。`preserve` 兼容 `Tangent.Rules`。
- `SingleNormal` 的 `Single.branches` 已从两种 $F$ 归约到三类归一化方程。前两类 `Small O plain same` 有 $v=1,Z=0$，$U$ 按 `same` 为假、真分别取 0、1。末类 `Quadratic O plain` 有 $u=1,V=0,3+Z-Z^2=0$。尚需分别消元。


### 多参数消元的检查器

`SingleExpansion` 以 `Check.Sum` 保存小参数的整系数参考多项式，用 `Tangent.Packs` 保存共同尺度下的线性误差。`SingleCollect` 把常数项除以 7，其他系数按模 7 收集。一个单项式是某个给定生成元的真倍数时，其缩放后的余数为零，等于生成元时用相应的误差坐标。`SinglePrune` 允许在乘积中途删去零贡献项，`SingleScale` 给出非平凡的归一化向量。五个关键引理已核验公理。


### 已排除一次因子的零首速度

`Single.no_flat` 排除 `Small O plain false`，`Single.two` 把两种根形分别压到 `Small O plain true` 或 `Quadratic O plain`。设 $t=h_2,y=h_7-2D,s=u$，用素数标记 $2,3,5$ 对应这三个小参数。参考式从 $(1+(D+y/2)X^7)^2(1+X+tX^2)$ 按系数取模 7 得到。指数 11 型再加入 $t^2,t^3$ 两列修正，见 `Flat.tilt`。

- 两型均使用 53 个坐标，第 0 个取 7，第 1–4 个在指数 11 型取 $s^3,t^2s,t^2y,t^4$，双因子型取 $s^3,t^2,0,0$。第 5–51 个为 $h_2$ 到 $h_{48}$ 与参考值之差，第 52 个取 $z$。第 5、10 个坐标恒零。
- `SingleCompact` 在卷积结束时删去不贡献初式的项。`SingleFlatPair`、`SingleFlatPlain` 分段检查选中的 53 行的全部分量、矩阵左逆。可用 `python3 tools/certificates/generate390_flat.py` 重建。两次分模块编译峰值各约 1.9、3.8 GiB。`SingleFlatTrack` 将这些行接回 65 条原式，`SingleNoFlat` 得到矛盾。


### 已排除一次因子的二次方向

`Single.no_quadratic` 排除 $u=1,V=0,Z^2=Z+3$。`Single.equal` 表明两型都只需考虑 `Small O plain true`，即 $v=1,U=1,Z=0$。

- 此时参考多项式仍从 $(1+(D+y/2)X^7)^2(1+X+tX^2)$ 得到，两型都无需二、三阶修正。共 50 个坐标，即 $7,t^2,h_2$ 到 $h_{48}$ 与参考值之差和 $v-t$。其中第 2、7 个坐标恒零。
- 删去均值行，用第 2 个坐标的零等式填补其位置，再加第 7 个坐标的零等式。`SingleAffine` 证明剩余各行均可从 $z=0,1$ 两次取值恢复。对相应矩阵 $M,N$，`SingleMatrix` 将左逆 $(A+ZB)(M+Z(N-M))=I$ 按 $Z^2=Z+3$ 分为两个分量。`SingleQuadPair`、`SingleQuadPlain` 分段核验两份 50 阶证书，重建命令为 `python3 -B tools/certificates/generate390_single_quad.py`。
- `SingleQuadTrack` 将上述矩阵接回归一化方程。下一步试算 $s=u-1,t=h_2+2s^2+2s^3$，同时保留第七项的独立变化。

### 等速方向的多参数检查器

`SingleDigits`、`SingleRead`、`SingleLayer`、`SingleBundle` 给出 `Single.Wide`。按混合进制编码四个指数，用 $2^{256}$ 作系数进制。每次乘法只保留规定数目的低位，最终逐行检查无进位、指数不越界。取负用正系数 48 代替，因为 $49d$ 的余数为零。`Window.drop` 要求所有省略的单项式经缩放后的余数均为零。读回的系数仍由 `SingleCollect` 逐项核对，误差用原线性表。`read_digit`、`Encodes.select`、`rules`、`checked_kernel` 已检查公理。

双因子型的等速方向已排除。取 $s=u-1, y=h_7-6, t=h_2-5s^2-5s^3$，共同尺度包括 $7,t^2,s^5,ts^3$、47 个参考误差和 $z$。其中 $(dts^3)^2=(dt^2)(ds^5)s$ 表明该坐标的余数恒为零，另有两个参考误差恒零。另用一个零坐标补到 53 阶。`SingleEvenPairProof` 已检查选中的 53 行和左逆，`SingleEvenTrack` 证明从原方程得到这些行。可用 `python3 -B tools/certificates/generate390_equal.py` 重建两份表。`SingleFour` 给出 `Lifted.no_pair` 和 `Conditions.four`，只剩 $F=L^i$，其中 $i=7,11,13,21$，$L=1+X$。

### 排除指数 11

`SingleEvenPlain` 取 $s=u-1, t=h_2-5s^2-5s^3-2s^4, y=h_7-2-2s^2$。选取这个 $y$ 是为了抵消与 $ys^5$ 成比例的七次项，留下第八次约束。共同尺度前六项为 $7,t^2,ys^5,s^8,ts^5,tys^4$。后两项余数恒零，由
$$
(dts^5)^2=(dt^2)(ds^8)s^2,\qquad
(dtys^4)^2=(dt^2)(dys^5)ys^3
$$
得到。第 6–52 项为 $h_2$ 至 $h_{48}$ 相对参考值的误差，第 53 项取 $z$。参考值在第 2、7 项与实际值相等。

`SingleWindow` 给出两型通用的省略规则。按 $y,t,1,s$ 展平，前两层宽度分别为 10、12；保留第 0 至第 960 位内各段的前 21 位，其余均为 $t^2$ 或 $s^8$ 的严格倍数。双因子型用相同规则保留第 0 至第 600 位内的相应项。

`SingleEvenPlainProof` 核验 54 阶左逆，`SingleEvenPlainTrack` 对照数值和方程，`SingleThree` 结合 `Single.equal` 排除指数 11。重建仍用 `python3 -B tools/certificates/generate390_equal.py`，已验证另外两组生成脚本输出未变。`Conditions.three_shapes` 保留指数 7、13、21。

### 第七项的归一化

`SepticRoot` 同时处理 $F=L^7,L^{21}$，其中 $L=1+X$。对应的根模 $X^{49}$ 分别为 $L^{14},L^{42}$。取第七次根缩放变量，使 $h_7$ 在特征零下分别精确等于 $2,6$。缩放因子约化为 $1$，故保留 $(U,V,Z)$。

`SepticLow` 和 `SepticRatios` 用稀疏多项式逐项检查。设 $q_0=1,q_7=h_7$，其余为零。缺项方程为 $2VZ(Z-4V^2)=0$，两组去低项后的响应为
$$
3(V^2+Z)q_j,\qquad 4V(3V^2-Z)q_j.
$$
`Septic.patterns` 证明当 $V\ne 0$ 时，特征零两组高项可分别写成首项乘以一列整元，整元的余数都是 $q_j$。`Septic.pattern₂` 在 $V=0, Z\ne 0$ 时仍适用。下一步先对指数 21 的两列都有上述形状时做消元，之后需另查首项退化的情形。

### 指数 21 的两列消元

令 $t=h_1,\ y=h_{14}-1$，用 $X^7$ 的六次式乘 $1+tX+2t^2X^2$ 作参考。六次式各项系数为 $a_j+b_jy+c_jt^7$，其中

- $a=(1,6,1,6,1,6,1)$
- $b=(0,0,1,4,6,4,1)$
- $c=(0,0,0,6,3,1,3)$

乘积按系数模 7 取非负代表。共同尺度的前四项为 $7,t^{14},y^2,yt^7$，其后为 $h_1,\ldots,h_{48}$ 相对参考的误差和两组高项的首项。两组响应比例若都符合上节结论，矩阵的最后两列就只用到 $q_j$。第 1、7、14 项的误差也都为零。

`SepticTallProof` 核验 54 阶左逆。先用不涉及最后一行的线性组合读出 $x_1=0$，由 $x_3^2=x_1x_2$ 得 $x_3=0$，此时才能使用最后一行，推出全部余数为零。重建用 `python3 -B tools/certificates/generate390_septic.py`。

`Septic.Tall.impossible` 接回原方程的两列比例，`Septic.Tall.velocity` 证明指数 21 时必有 $V=0$。下一步检验 $Z\ne 0$ 时第三列的首个非零近似，以及 $V=Z=0$ 的退化情形。

### 指数 21 的 $V=0,\ Z\ne 0$ 分支

若 $u/v$ 整，则用 $v$ 作为公因子，`Single.divided` 在约化后立即给出第三列的比例。否则 $b=v/u$ 约化为零，把 $u$ 提出后再对 $b$ 和 $h$ 作一阶比较。

`Septic.Gap.observe` 以 $7,y^2,h_i-a_{i/7}-b_{i/7}y$（下标不整时视两个参考系数为零）、第二列首项和 $b$ 为共同尺度。使用第四、第五幂和第二列的比例，有六个自由坐标 $A,B,C,D,E,W$，分别为 $h_1,h_2,h_3,h_4,h_8,b$ 的缩放余数。`Septic.Image.project` 核验所选矩阵的左逆，并把任意观测行写成自由坐标的线性组合。`SepticGapProof` 核验了 30 个这样的组合，重建用 `python3 -B tools/certificates/generate390_gap.py`。

`Septic.Gap.isolate` 用第 1 与 3、第 2 与 4、第 3 与 5 格的交叉乘积得到 $B=C=D=0$。缺项式给出 $A+5W=0$，第 2 格与第 0、7 格又给出 $A+E=0$。六个坐标不全为零，第三列的首项非零，其余项满足所需比例。`Septic.Gap.zero` 据此排除 $Z\ne 0$。指数 21 只剩 $U\ne 0,V=Z=0$，此时两组响应都必须重新比较。

### 保留两组响应的共同来源

`Direction.lean` 中的 `Origin`把原始 `Conditions` 及两次缩放保存在 `Lifted.origin`。自变量伸缩和速度伸缩均保持它。`SepticJoined` 中的 `Septic.from_origin` 由此找回前 49 项相同的根，第四幂可继续用到前 55 项。两组尾项用同一非零源 $J$，速度改成 $1,v/u,z/u^2$，原有的六项联合式保留。若根乘 $a$、速度乘 $b$、自变量乘 $d$，第二组尾常数变为 $b^2c/(d^{37}a^7)$，第三组变为 $b^3c'/(d^{31}a^6)$。

指数 21 的双退化分支接下来要把六项联合式化成系数等式。试算采用 $p=h_1/2$，$y=h_{14}-1$，$w=v/u$，$Z_0=z/u^2$。特征 7 的参考根为 $H(X^7)(1+pX)^2$，其中 $H$ 沿用上面十四阶展开的第 $7j$ 项。去掉第二、三组初值后，低端列在第 2 至 4、第 3 至 5 项各留下三个系数，后面重复乘 $H$ 的各项。高端列在参考根处均消失。把这些系数与 $7,p^{14},yp^7,y^2$ 和根的误差一起比较，试算提示还要追踪 $w/p$ 趋近 1、$Z_0/p^2$ 趋近 0 的情形。此段试算尚未核验。

`SepticResidual` 通过逐个剥离初值保留每一项的误差。`SepticJoint` 中的 `Septic.simultaneous`给出 `Simultaneous`。记 $R_i,S_i$ 为 `row2`、`row3`，下标均从 0 起。$R_i$ 的低端列已除以 $37\cdot38$，$S_i$ 的低端列已除以 $31\cdot32\cdot33$。前 10 个 $R_i$ 和前 9 个 $S_i$ 为零。取 $r_j=R_{10+j}$ 和 $s_j=S_{9+j}$，令 $D=X\partial_X$。追加六行恰为 $hs+72(1+wX)D(hr)\equiv0\bmod X^6$。缩放后两个高端列的乘子记作 $\alpha,\beta$，允许有极。

`SepticExtend` 恢复第 49 至 54 项的余数，第 49 项在指数 21 下为 1，在指数 7 下为 5，其余为零。`SepticProjection` 的 `clean2` 和 `clean3` 扣除参考低端三项及其乘上 $6X^7+(1+y)X^{14}$ 的副本。记
$$
A=3pw+4Z_0+4w^2,\quad B=2p^3+6p^2w+5pZ_0+6pw^2,\quad D=5p^3+5pZ_0+6pw^2+6Z_0w+3w^3.
$$
当这三项与 7 同时缩到整环内时，`SepticFourthOrder` 核验了 $p^2Z_0,5p^2Z_0+4pwZ_0,5p^2wZ_0$ 在同一缩放下均约化为零。第一项用的关系为 $p^2Z_0\equiv 3p^2 A+(p+3w)B+pD\pmod {7p}$。两组响应可以各自选分母，`SepticJointReduction` 的 `Joint.joint` 在联合式处再取公倍数。

### 指数 21 的联合线性化

在 $V=Z=0$ 的情形取 $p=h_1/2,\ y=h_{14}-1$。令 $w=v/u,\ Z_0=z/u^2$。用下列三行给出 $H(X^7)$ 在 $X^{7j}$ 处的常数、$y$ 系数和 $p^7$ 系数，$0\le j\le7$。

```
1 6 1 6 1 6 1 1
0 0 1 4 6 4 1 0
0 0 0 5 6 2 6 5
```

参考列按 $H(X^7)(1+pX)^2$ 展开后把每个系数取成模 7 的非负代表元。缩放 7、$p^{14},y^2,yp^7$ 及 $h_1,\ldots,h_{54}$ 相对参考列的 54 个误差。`Septic.Slice.reduce` 给出非零的 14 维余数向量。`generate390_joint.py` 的表和 `SepticJointProof` 的内核证书选出 44 条独立方程。余下的坐标依次为第 2、3、4、5、6、8、9、10、11、12、13、15 项误差、7 和 $y^2$ 的缩放余数。66 行投影依次是两组高端（16、15 行）、两组扣除参考项的低端（16、15 行）和 $p^{14},yp^7,7,y^2$。下一步在 14 维向量上用两组乘子和六个联合式做消元。

### 14 个坐标上的消元

`SepticRise` 的 `Rise.eliminate` 处理带三个权重的行。按列写 $1,\lambda,\mu$ 分别乘上同一个向量，把已推出的零关系乘这三个权重后可以再次使用。每次只消去一个已知非零的权重。`SepticForm` 将前 10、9 行和联合 6 行写成这样的表。两个乘子都整时，还可用上面三项四阶修正的消失。`generate390_rise.py` 生成 `SepticFormProof` 的六组组合。`SepticEntries` 汇总内核证明。如果前 13 个坐标不全为零，第一乘子有极的情形不可能。第一乘子整而第二乘子有极时，第一乘子的余数只能是零。此时和两者都整时，前 12 个坐标消失。还需在赋值环里选取分母，将这些消元引理接到 `Slice.reduce`。

### 第一轮消元的最终比值

`SepticApply` 中 `Slice.Setup` 把证书接回原方程，`SepticPoles` 完成分母的选取。若前 13 个坐标为零，用 $\left(dyp^7\right)^2=(dp^{14})(dy^2)$ 就得到最后一个也为零，矛盾。故第一乘子整且余零，前 12 个坐标全为零，$x_{12}\ne 0$。又有 $dp^{14}\mapsto 5x_{12}$，$dyp^7\mapsto 3x_{12}+5x_{13}$。用恒等式 $2B-3pA=4p^3+3p^2w-2pZ_0$ 可直接消去 $w^2$。

[Septic.deep](../J2/ThreeNinetyOne/Eleven/SepticDeep.lean) 从原分支 $F=L(1)^{21}$ 得到 `Deep O h p q v z c e Y`。其中 `q` 是 $y$，`v,z` 为除过 $u,u^2$ 后的 $w,Z_0$，`c,e` 为两组乘子。$p\ne0$，且
$$
7/p^{14}\mapsto 3,\qquad q/p^7\mapsto Y,\qquad
Y=2+5Y^2,\quad Y+2\ne0,\qquad
v/p\mapsto1,\quad z/p^2\mapsto0,\quad c\mapsto0 .
$$

下一步沿 $h$ 的参考列继续到 $7p^5$ 和 $7p^7$ 两个尺度。试算时令 $H_j$ 乘上 $(1+pX)^2$，再加入 $7p^i X^i C_i(X^7)$。预期的 $C_1,\ldots,C_6$ 的余数按升幂次排列如下，仍需证明。

```
0 4 6 5 5 6 4 0
0 3 1 2 2 1 3 0
1 2 2 1 3 0 4 1
0 6 2 4 4 2 6 0
6 1 6 1 6 1 6 6
4 3 4 3 4 3 4
```

四次和五次幂中的非 7 倍指数 $7k+j$ 所在行可先减去对应的 $7k$ 行乘 $\binom{8}{j}p^j$ 或 $\binom{10}{j}p^j$，避免未知的纯 7 倍系数干扰。预期第一乘子除以 $p^5$ 余 6，第二乘子有极。后续需要让第二乘子的倒数也参与缩放。

### 高阶截断

可把两轮试算合为一次。令 $\delta=0$（若第二乘子 $e$ 整）或 $\delta=e^{-1}$（若 $e$ 有极）。取 $r=7p^5\delta,\ s=v-8p$。五个变量按 $p,q,r,s,z$ 排列，相对 $p$ 的阶数依次至少为 $1,7,19,1,2$，后三个还可多除掉一个余数为零的因子。`SepticSeries` 至 `SepticFrame` 采用指数权重 `(9,64,177,94,178)`，截到编码 198。`Series.Control.frame` 在缩放 $d$ 使 $7p^7, p^2s, pz, pr, 7q$ 都整的条件下，证明 $49d$ 余零及全部 54 个保留项的读数规则。`Septic.deep` 现在还给出高端第二列（`high2`）除以 7 的余数，在 3、10 处为 1、5，其余为零。

计划缩放的向量前 7 项依次是 $7p^7,7(c-6p^5),p^2s,pz,pr,7p^5b^2,7q$，其中 $b=1$（$e$ 整）或 $b=\delta$（$e$ 有极）。再加 $h_1$ 到 $h_{54}$ 的误差。两种情况共用同一个含 $C_1,\ldots,C_6$ 和 $6rX(X^{14}+4X^{21}+6X^{28}+4X^{35}+X^{42})$ 的参考列。先核验投影表，再用 $x_4^2=x_0x_5$ 和 $x_6=Yx_0$ 消元。这里 $x_i$ 代表缩放余数。

`SepticBlock` 定义 104 行公共方程。前 32 行取四次幂，接着 21 行取五次幂（35 次起减去相应的 7 倍数行的倍数）。再接三条固定坐标、平均方程以及乘 $p$ 的第一响应首行。末尾 16、15、15 行依次为修正后的第一响应、第二响应低端、第二响应高端。[生成器](../tools/certificates/generate390_deep.py) 给出 `reference` 和 61 列矩阵。`Septic.Block.entries` 已核验全部 104 行，`Tangent.Rules.block` 证明该表保持输入关系。

`SepticBlockTrack`、`SepticBlockRead`、`SepticBlockZero` 已把 `Deep` 的实际误差代入这张表。`Block.scale` 得到非零余向量，`Block.read` 统一读出 104 行，`Block.left_red`、`middle_red`、`right_red` 恢复三列响应。`Block.vanish` 给出前 68 行为零。第 63 行等于 $3x_0$，故 $x_0=x_6=0$。当 $e$ 有极时，`Block.fourth` 还由平方关系给出 $x_4=0$，整时 $r=0$ 可直接得到同一结论。

### 排除指数 21

`Block.cases` 在 $e$ 整时用缩放 $d$，有极时用 $d/e$。将第 $58+i,74+i,89+i$ 行记为 $B_i,D_i,E_i$，写 $l_i=2\max(i-9,0)$。两种情形的末 15 行分别为

$$
D_i+\mathrm{fifth}(i)x_5+l_i B_{i+1}-\bar e E_i=0,\qquad
E_i-(\mathrm{extra}(i)+l_i\mathrm{shift}(i+1))x_5=0 .
$$

`SepticBlockSix` 核验了 55 条公共关系、6 个自由坐标组成的方阵的左逆以及 105 行观测的投影。自由坐标依次是 $x_2,x_5,x_8,x_{18},x_{19},x_{21}$。`SepticBlockProject` 使用 `Cut.coordinates` 把非零性与方程传到这六个坐标。整时依次取末表的第 12、2、9、13、10、0 行，按第 5、1、3、2、4、0 坐标的顺序消去，不需假设 $\bar e\ne0$。有极时取第 4、12、3、6、0、2 行直接得到六个坐标为零。`Septic.Deep.impossible` 由此矛盾。

用 `python3 -B tools/certificates/generate390_end.py` 重建六维投影。`SepticTwo` 的 `Lifted.no_twenty_one` 和 `Conditions.two_shapes` 已通过检查。第 11 条只剩指数 7 和 13。

## 指数 13

`ThirteenRoot` 的 `Thirteen.setup` 已将特征零根的第 1 项归一为 5，保留 $u\ne0$ 以及 $U,V,Z$ 不全为零。$h$ 前 55 项的余数为 $(1+X)^{40}(1+X^{49})$。两组响应的乘子仍按 `Septic.Simultaneous` 中 $u=1$ 的形式，速度和半差平方为 $v/u,z/u^2$。

`Thirteen98` 给出了不要求额外非退化条件的第 98 格。写 $D=X\partial_X$，$P=f^5-g^4$。$\Theta=5(Df)g-4fDg$ 在 49 次以下为零，次数又不超过 49。由 $D(Pg^{45})=\Theta f^4 g^{44}+49P(Dg)g^{44}$ 的第 49、98 项在特征零下得到

$$
2[X^{98}](Pg^{45})-[X^{49}]P\,[X^{49}](f^4g^{44})-[X^{98}](P(Dg)g^{44})=0.
$$

这是 `Thirteen.Setup.extra`。它在消元中可用于约束 $X^7$ 的微扰。

### 指数 13 的两个乘子

[ThirteenScale](../J2/ThreeNinetyOne/Eleven/ThirteenScale.lean) 的 `Thirteen.window` 从 `Setup` 取 $u=dp,v=dq$，记 $p,q,d,z$ 的余数为 $A,B,D,Z$。$A,B$ 不全为零，$D,Z$ 不全为零。保留原来的 `Setup`，把乘子换成 $a=u^2c,b=u^3e/d$，低端换成 `small2,small3`。前十项和前九项分别等于 $a,b$ 乘以各自的高端，后六项仍由 `combine` 联系。

[ThirteenHigh](../J2/ThreeNinetyOne/Eleven/ThirteenHigh.lean) 核验 16 项和 15 项高端的余数全为零。第三组第 1 项（从 0 起算）等于 7 乘余数为 2 的整元。[ThirteenInitial](../J2/ThreeNinetyOne/Eleven/ThirteenInitial.lean) 中 `Window.beta` 得 $7b$ 的余数为 $-(3A+2B)Z$。`Window.integral` 由首两行推出若 $a$ 为整元，则 $D\ne0,A=B,Z=0$。`Window.poles` 给出 $(3A+2B)Z\ne0$ 时两乘子均有极。下一步结合余下低阶响应和均值方程，再在退化处比较高阶项。

### 五变量截断

`ThirteenJet`、`ThirteenJetLayer`、`ThirteenJetRead`、`ThirteenControl` 和 `ThirteenFrame` 已核验。$s,t,a,b,c$ 在这里是五个局部坐标，和 `Window` 的两个乘子分开。权重依次为 $1,1,2,2,2$，用 $140,141,310,316,326$ 对应的指数打包。Lean 核验了七权以内 189 个单项式互不混淆。`Jet.Control.frame` 允许先按七权读取 $7,s^7,t^7$，在 $s,t$ 的缩放余数为零后按四权读取 $b^2$，再在 $b$ 也为零后按六权读取 $a^3,c^3$。`Jet.eval` 把线性误差和截断系数一起读出。

下面是试算方案，仍须核验。先处理 $7b$ 余数非零的窗口，此处 $b$ 指 `Window` 的乘子。取 $L=1+X$，根的五个自由方向为 $X^2L^{38},X^2L^{39},X^2L^{40},X^3L^{40},X^7L^{40}$，固定第 2、3、4、5、7 项。把七权误差、7、第一乘子的倒数和五个坐标一起交给 `Good.weighted`。用前 49 项的四次及五次幂缺项、两组高端前十项及前九项做投影。高端乘上两个乘子的倒数后由低端补偿，第三组因 $7b$ 是单位，在 7 的缩放余数为零后无需保留低端。第 98 项用于最后的 $c^3$。

### 47 维比较矩阵

`python3 -B tools/certificates/generate390_jet.py` 生成 `ThirteenTableData`、`ThirteenTableFront`、`ThirteenTableMiddle`、`ThirteenTableBack`、`ThirteenTableSquare`、`ThirteenTableCube` 和 `ThirteenTableProof`。`ThirteenTable` 定义原行和运算。`ThirteenTableApply`、`ThirteenPair` 已通过构建。生成器只选系数，`Jet.entries` 对 49 组组合从头重算，`Jet.invertible` 验证前 47 行的逆。全部核验在内核中分段完成。

令 $\delta$ 是统一放大因子。前 47 行的列依次为 $7\delta^7,(\delta s)^7,(\delta t)^7$，首组高端第 0、1 项放大 $\delta^7$ 的结果，根的第 6、8 至 48 项相对 `reference` 之差放大 $\delta^7$ 的结果。只要先接上前 37 行，`Jet.seven` 就给出第 0 列为零。由 $7b$ 为单位推得第三组高端放大后为零，再由 `Jet.reading_eq` 接上首组，`Jet.full` 令全部 47 列为零。后两行改用 $\delta^4,\delta^6$，第 1 列依次读 $b^2,a^3$（局部坐标）。还须从特征零的窗口实现这些缩放，另用第 98 项读出 $c^3$。

### $7b$ 为单位时只余一个缩放坐标

`ThirteenPoint` 用第 2、3、4、5、7 项给出精确坐标。`ThirteenWeighted` 以 $7,a^{-1}$、上述五个坐标、根第 6 项和第 8 至 48 项的误差共 49 个数作加权归一化，其中 $a$ 是首组乘子。`ThirteenTrack`、`ThirteenUpper` 和 `ThirteenLower` 已将矩阵和原方程接上。`Jet.scale`、`Jet.top_vanish`、`Jet.first_four`、`Jet.last_ne` 已核验标准三公理。对 $y:\mathrm{Window}$、$(3A+2B)Z\ne0$ 及 $hs:\mathrm{Scaled}$，现在得到 $x_2=x_3=x_4=x_5=0$ 且 $x_6\ne0$。需要按六权读取 $\mathrm{Setup.extra}$ 的第 98 项，目标是推出 $x_6^3=0$。

### 排除 $7b$ 为单位的情形

[ThirteenBeta](../J2/ThreeNinetyOne/Eleven/ThirteenBeta.lean) 已证明 $\mathrm{Window.beta\_zero}:(3A+2B)Z=0$。令 $w=(f^5-g^4)/X^{49}$，由前 49 项一致性可知它是多项式。将第 98 项的方程改写为
$$
[X^{49}]\bigl(w(2g-Xg')g^{44}-w(0)f^4g^{44}\bigr)=0.
$$
`ThirteenRefresh` 和 `ThirteenFinal` 使六权截断可以逐段重用。先用 $h$ 得到 $f,g$，再求 $g^7$ 和 $w$ 的前 50 项。利用 $g^{44}=(g^7)^6g^2$ 读出 $6x_6^3=0$，与 `Jet.last_ne` 矛盾。`python3 -B tools/certificates/generate390_jet98.py` 生成 `ThirteenExtraData` 至 `ThirteenExtraProof`，151 条中间等式和最终读数均由 Lean 内核核验。`ThirteenExtraRead` 的 `Jet.Last.zero` 和 `Window.beta_zero` 已独立检查标准三公理。下一步用均值方程约束剩余的余数，再处理两个乘子。

### 均值消去与三种方向

[ThirteenCenter](../J2/ThreeNinetyOne/Eleven/ThirteenCenter.lean) 在特征零精确约去 $t_0^4$，其中 $t=\mathrm{meanAux}(h,p,q,6)$，$t_0=43p$。将均值方程乘回 $d^4p^5$ 后无需除以可能余数为零的参数。`ThirteenMean` 核验
$$
D^4A^4(A-B)+D^2 Z(-2A^3-3A^2B-2AB^2+B^3)-2(A+B)Z^2=0.
$$
[ThirteenDirections](../J2/ThreeNinetyOne/Eleven/ThirteenDirections.lean) 的 `Window.split` 和 `Setup.directions` 给出 $D\ne0$，且原速度余数 $U=DA,V=DB$ 落在三种情形之一。

1. $U=Z=0,\ V\ne0$。
2. $U=V\ne0,\ Z=0$。
3. $U\ne0,\ V=2U,\ Z\ne0,\ Z^2=U^2 Z+U^4$。

三个模块均已构建并核对标准三公理。第一、三种情形的两组低端都有非零余数，可比较两个乘子倒数。第二种情形两组均消失，需要保留更高项。

### 七个坐标的试算方案

`ThirteenSeven`、`ThirteenSevenLayer`、`ThirteenSevenRead`、`ThirteenSevenControl` 已核验。`Seven.eval` 和 `Seven.Control.frame` 已检查标准三公理。坐标 $(s,t,a,b,c,j,k)$ 的权重取 $3,3,4,5,6,6,6$。前五个由 `Jet.point` 给出，$j,k$ 分别取第三组高端第 0、2 项。权至 21 共 483 个单项式，编码 $1023,1024,1422,1786,2060,2102,2120$，上界 7502。

下述是试算，待以 Lean 核验。处理第一、三种方向。两乘子均有极，放大因子为 $\delta$。取 $7$、首组乘子倒数及根第 6、8–48 项误差为 21 权，第三组乘子倒数 $r$ 为 6 权。对 0–46 行四、五次幂缺项，47–56 行首组高端减两项插值，57、59 行第三组高端减 $j,k$，前 35 行与 47–53、57、59 行用来定参考多项式。用 54–56 行的倍数修正 47–53 行后，首组高端第 0、1 项的 21 权残差为 $4t^7,3t^7$。第 35 行给
$$
s(k-j)^3+s^3(k-j)^2+2s^7.
$$
第 40 行配合前 36 行应先令 7 的缩放余数消失。用 46 维左逆读出上式为零，$t=0$ 及其余 21 权量均为零。

余下用 60–65 行的 8、9、10、12 权。62 行给 $2a^2-3bt$，64 行给 $3b^2$ 加含 $a$ 的项。取 $E_i$ 为第三组高端减 $r$ 倍低端，先从 $E_{60},E_{61},E_{64},E_{65}$ 减去以第 57–59 行为基的常数插值，行号对应高端下标 $i-57$。再取
$$
F=E_{60}-E_{62}+2E_{63}-3E_{64}+6Y_{54}+4E_{65}+t E_{62},
$$
$$
G=E_{61}-2E_{62}+3E_{63}+3E_{64}+4Y_{54}+5E_{65}+(3s+t) E_{62}.
$$
其中 $Y_{54}$ 是首组第 7 行减插值。9 权首项是 $rs$ 乘两个系数，至少一个为单位。再以同一对系数交叉消去 $rs$，12 权给 $r^2$ 乘单位。$j,k$ 随之消失。最后第 98 项要用 $Y_{54}$ 修正 17 权，于 18 权取 $c^3$。第二种方向仍需另行分析。

`ThirteenSevenTableProof`、`ThirteenSevenApply` 已通过。生成器 `tools/certificates/generate390_seven.py` 给出 46 行组合及左逆，`Narrow` 的 112 位分隔由内核逐次核对无进位，构建时峰值约 4981 MiB。`Seven.apply_row` 在给定根、两组响应及第 35 行修正项的读取时得到对应矩阵行为零，`Seven.seven` 用前 37 行读第 0 坐标，`Seven.full` 用全部 46 行。还需给原系数构造这些读取并应用左逆。

`ThirteenSevenPoint` 到 `ThirteenSevenPoles` 已核验。`Seven.original` 令 $D=1$。`Seven.Off` 表示第一或第三种方向，`Seven.poles` 和 `Seven.Off.pair` 分别给出两个极及首组两项之和非零。`Seven.scale` 同时放大 52 项。`Seven.upper` 已接回原系数，得到 $x_0=x_1=t=0$、第 35 行多项式为零，$x_7$ 至 $x_{48}$ 全为零。$s,t,a,b,c$ 是 $x_2$ 至 $x_6$，$j,k,r$ 是 $x_{49},x_{50},x_{51}$。接下来处理低权，注意 $G$ 也含 $5E_{65}$，已更正上面的试算式。

`ThirteenSevenQuiet`、`ThirteenSevenRows`、`ThirteenSevenForms`、`ThirteenSevenSquares`、`ThirteenSevenLinear`、`ThirteenSevenCubic` 已通过。`Form.squareA`、`squareB`、`first`、`second` 依次在 8、10、12、12 权给四个组合，9 号位置表示 $Y=\mathrm{high2}_7+2\mathrm{high2}_0$。前两组直接用第 62、64 行，后两组把第 57–59 行的常数和一次修正一起列入 `plan`。每组低端先去掉分母 $31\cdot32\cdot33$，在 $(1,0,0),(0,1,0),(1,1,0),(1,2,0),(1,0,1),(0,1,1)$ 处减去 $s$ 的一次项并读取权重比高端少 6 的项。`Cubic.measured` 配合 `Cubic.interpolate` 从六个值重建两倍低端，恰有 $2\cdot31\cdot32\cdot33\equiv1\pmod7$。四个 `Verified` 均只依赖 propext。待用 `read_high`、`read_low` 以及 `Window.link` 合成真正的缩放等式。

`ThirteenSevenInterpolate` 到 `ThirteenSevenOnly` 已通过。`Seven.mixed` 得到 $\delta^{w+6}sb^{-1}\alpha$ 的余数为 `Form.value`，这里 $b$ 是 `Window` 的第三组乘子。`Seven.reduce` 先取 9 权，再在 12 权交叉消去同一项，`Residual.vanish` 和 `Seven.only_c` 证明两个方向放大后只能剩下 $c\ne0$。上述主要引理均已查三项标准公理。第 98 项的试算中 17 权正好是 $(-2c-2k+3s^2+st)Y_{54}$，减去该项后 18 权在其余坐标为零时给 $-c^3$。下一步用 `Seven.Quiet` 核验此式。

### 指数 13 只剩等速方向

[ThirteenDiagonal](../J2/ThreeNinetyOne/Eleven/ThirteenDiagonal.lean) 已通过。重建中间证书用 `python3 -B tools/certificates/generate390_seven98.py`。前 151 项是 $f,g,g^7$ 和 $X^{-49}(f^5-g^4)$ 的系数。第 98 项的两个部分以及 $Y_{54}$ 分开核验，最后重新组合。核验过程中只保留权不超过 18 的 265 个单项式。合并计算曾触发启动器 5120 MiB 保护，拆开后的 `ThirteenSevenExtraProof` 峰值约 3162 MiB。由 `Seven.corrected` 得到 $6c^3=0$，与 `Seven.only_c` 矛盾。定理 `Thirteen.Setup.diagonal` 现从 `Setup` 推出 $U\ne 0,U=V,Z=0$。共 3162 个构建任务，`Seven.Last.cubic` 只依赖 propext，`Seven.corrected`、`Seven.impossible`、`Setup.diagonal` 只依赖三项标准公理。

等速方向的初步试算尚未核验。取 $w=v/u-1$, $q=h_7-5$，半差平方改成 $z/u^2$。根以 $(1+X)^{40}(1+X^{49})$ 为基点，七阶倍数的自由方向为 $X^7(1+X)^{40}$，速度自由方向为 $3X^2(1+X)^{38}$。试将 7、$w^2$、归一半差平方及根第 2–54 项去掉第 7 项的参考误差共同缩放。先用四五幂与均值行得到 12 个自由量。只在 $\mathbf F_7$ 的枚举里，两个乘子余数为 $(3,2)$、第一有极而第二余 3 或 6、两者均有极时有非平凡核。还需核验任意剩余域和高阶项。

### 等速方向的两轮缩放

[ThirteenSyncProject](../J2/ThreeNinetyOne/Eleven/ThirteenSyncProject.lean) 已核验 `Sync.scale`，共 3090 个任务。`Sync.eqn`、`Sync.linearized`、`Sync.scale` 只依赖三项标准公理。用 `python3 -B tools/certificates/generate390_sync.py` 重建。设 $w=v/u-1$, $q=h_7-5$, $t=h_3-3-2w$，以归一化后的半差平方为 $z$。参考根取
$$
P(X^7)((1+X)^5+3wX^2(1+X)^3)+tR(X).
$$
生成器的 `reference` 给出 $P$ 的八项与 $R$ 的系数，整系数代表取 0 到 6。保留 $q^i,wq^i$（$0\le i<8$），$t$，$w^2,t^2,wt,qt$。不用假设 $q$ 与 7 的相对大小。均值行中间次数最高到 11，打包时第二个维度取 12。第 20 行用 $s_{10}+72(r_{11}+5r_{10})=0$，来自联合方程第 0、1 项，其中 $r,s$ 为两个响应残差。

初始 62 个坐标从第 0 项起为 $7,w^2,t^2,wt,qt,a,b,z$ 和 54 项根误差。用四五幂、均值和归一化的 46 行消掉 46 个坐标。剩余 16 维 $x$ 的前六项恰为缩放后的 $w^2,t^2,wt,qt,a,b$。三组各 21 项由 `response x` 依次读出，已减去 $t$ 倍首项。第一轮设 $a=t,b=0$，此时 $x_1,x_2,x_3,x_5$ 消失。两个乘子余数为 $(3,2)$ 时设 $a=(c-3)t,b=(e-2)t$，试算预期得到 $x_1=0$，再用 $x_2^2=x_0x_1$ 排除非零核。

### 等速方向的第一个乘子必有极点

[ThirteenSyncBase](../J2/ThreeNinetyOne/Eleven/ThirteenSyncBase.lean) 及其依赖共 3175 个构建任务已通过。生成消元表用 `python3 -B tools/certificates/generate390_sync_rise.py`。当 $c,e$ 同为整元时，用权 $1,3-\bar c,2-\bar e$ 的组合得到 $\bar c=3,\bar e=2$。把两项偏差与 $t$ 的乘积换入第二轮，由 `Sync.square_zero` 得 $x_1=0$，故 $x_2=0$，再用左逆排除整个核。当 $c$ 是整元而 $e$ 有极点时，后 11 行先乘 $e^{-1}$，用余下两权同样排除。上述分支都适用于任意特征 7 剩余域。`Sync.square_zero`、`Sync.integral`、`Sync.pole`、`Setup.pole` 只依赖三项标准公理。

### 两个乘子都必须有极点

[ThirteenSyncSplit](../J2/ThreeNinetyOne/Eleven/ThirteenSyncSplit.lean) 在 $e$ 为整元时用权 $1,3-\bar e,\bar e-6$ 得到 $\bar e\in\{3,6\}$。重建用 `python3 -B tools/certificates/generate390_sync_rise.py`。

[ThirteenChord](../J2/ThreeNinetyOne/Eleven/ThirteenChord.lean) 排除这两个剩余值，生成器为 `tools/certificates/generate390_chord.py`。保留上述 $P,w,q$，把根参考换成
$$
P(X^7)((1+X)^5+3wX^2(1+X)^3+w^2Q(X)).
$$
若余数为 3，取 $Q=X^2(1+X)^2$、$\theta=5+4q+4q^2+q^3+6q^4$。若为 6，取 $Q=2X^2+2X^3+5X^4+5X^5$、$\theta=6+2q+2q^2+4q^3+3q^4$。缩放 7、$w^3,w^2/c,w^2(1/e-\theta),z$ 及根第 1 至 54 项误差。低端减去 $w^2$ 项后有界，分别乘 $1/c,1/e-\theta$ 后消失，高端相应减去修正。均值得到的行及两种余数的 59 阶逆已通过核验。不需要第 98 项。共 3182 项构建，`Sync.split`、`Chord.factor`、`Chord.impossible`、`Setup.both_poles` 只依赖三项标准公理。

### 双极点下的两条共振行

[ThirteenTwin](../J2/ThreeNinetyOne/Eleven/ThirteenTwin.lean)、[ThirteenTwinRules](../J2/ThreeNinetyOne/Eleven/ThirteenTwinRules.lean)、[ThirteenResonance](../J2/ThreeNinetyOne/Eleven/ThirteenResonance.lean) 已核验。写 $x=v/u$，$y=z/u^2$，$b=e^{-1}$。对 $r=0,1$，第三组第 $1+7r$ 行在特征零中精确给出
$$
yb\,S_r=7D_r,\qquad D_r=31\cdot32\cdot33\,C_r-b P_r.
$$
$C_r$ 为高端除以 7，低端未除分母时是 $7P_r+y S_r$，见 `Twin.portion`、`Twin.divided`、`Twin.slope`。$D_0$ 和 $S_0$ 的余数为 $1,2$。由此 `Setup.resonance` 得到精确关系 $D_0 S_1-D_1 S_0=0$，$yb/7$ 的余数为 4，且 $z\ne0$。共 3185 个构建任务，主要定理仅用标准三公理的子集。下一步将新关系用于约束第七项，注意它的线性项没有消失。

### 双极点处的试算路线（以下尚未形式化）

这里记 $i=c^{-1},j=e^{-1},w=v/u-1,y=z/u^2,L=1+X$。以 $sX^2 L^{38}+tX^2 L^{39}+aX^2 L^{40}+bX^3 L^{40}$ 在 2 到 5 号的系数为低项增量坐标，$q=h_7-5$。两组高项方程依次除以乘子。模 7 的一阶消元给出 $s=3w+2t+4y,\ q=a+4b$。第二组给出 $yj/7$ 的余数 4，第一组可尝试用 $1/h$ 前四项卷积提取 $yi$ 和 $h_6^7$ 的关系。

- 取尺度 $H$ 控制 $s,t,a,b,q$ 和 7 的七次根。待证 $i,j=O(H)$。二、三阶低项试算预期 $a,b,q=o(H)$ 及 $it,jt=o(H^2)$。若 $y$ 比 $H$ 大，需借助 $yi,yj$ 独立处理。
- 由 $f^3=g h^7\bmod X^{49}$，比较 $L^{39-k}$ 的系数。$L^{49}=1+7J(L)\bmod X^{49}$，其中 $7J=L^{49}-1-(L-1)^{49}$。设 $p_k=[L^{13-k}]f$。期望用 $k=5,\ldots,13$ 递推 $p_k$，再用 $k=21,14$ 证明 $7=o(H^7)$ 和 $s=o(H)$。需要核对所有高次回卷项。
- 若仅余 $t$，则预期 $yi$ 与 $t^7$ 同阶而 $j/i$ 为小量。记 $T=t,A=a/t$，先消去 $b/t$ 与 $i/t$ 后，模 7 试算得到齐次式 $A^4-A^2T^2+AT^3+T^4$ 和 $2A^3T+3A^2T^2+3AT^3+3T^4$，两者没有非零公共解。此处尤其需要确认 $y/t$ 无界时的尺度。

以上为选择下一步的依据，不能用于计数或验收。

### 第一乘子与根的第六项

[ThirteenCoupling](../J2/ThreeNinetyOne/Eleven/ThirteenCoupling.lean) 已完成上述第一组的提取。精确得到
$$
y i=d h_6^7+7a,\qquad \bar d=4,\quad a\in O.
$$
对前四行除以 $h$ 取第三项，低端加上均值恒等式的余因子五倍即 $y$ 乘一个余数为 2 的单位再加 7 倍整元。高端用 $7h^6 D h=D(h^7)$，第 42 项恰等于 $6[h^7]_{42}$。将 $h$ 拆为前六项和其余部分，前者七次幂次数至多 35，后者七次幂从第 42 项开始。所有交叉项均含 7。3189 项构建和三个主要定理公理检查通过。下一步用两个乘子的约束处理低次扰动的尺度。

### 七阶比较与三次幂的空段

[ThirteenFold](../J2/ThreeNinetyOne/Eleven/ThirteenFold.lean) 至 [ThirteenCubic](../J2/ThreeNinetyOne/Eleven/ThirteenCubic.lean) 已完成七阶比较的通用部分。取 $\delta^{-1}$ 为小量，令 $r$ 为 $h$ 的 49 项截断。假设 $\delta^{14}7$、$\delta^2(r-L^{40})$ 及 $\delta^{13} f(\delta^{-1}X-1)$ 整，余数为 $D$、$\mathrm{ray}(S,T,A,B,Q)$ 和 $P$。则

- 恒有 $f^3=g h^7\bmod X^{49}$。平移后的第 18–34 项经 $\delta^{14}$ 缩放，可只读次数小于 49 的余式。原式的商次数至多 17 且余数为零，因此 $X^{49}$ 平移产生的校正项缩放后也消失。见 `Fold.transfer`。
- `Fold.moments` 的代表元 `cycle` 在第 18、25 项给出 $25D$ 与 $S^7-15D$。由 $P^3$ 的缩放，`Fold.order` 推出 $D=0$、$[X^{26..34}]P^3=0$ 且 $[X^{25}]P^3=S^7$。
- 当 $P$ 次数至多 13，前五个高端系数依次为 $1,0,4S,0,3S^2$ 时，`Fold.pure` 用 $X^7(X^2-S)^3$ 匹配三次幂的空段。第 25 项给出 $-S^7=S^7$，故 $S=0,\ P=X^{13}$。这仍需接上根的线性化和二阶界，不能直接宣布排除此方向。

共 3195 个构建任务，主要定理公理检查只有标准三项。下一步选取同时控制三组量的 $\delta$ 并约束前五个系数。坐标约定补正：若 $s,t,a,b$ 按上述四个多项式在 2–5 号的增量定义，则均值一阶式为 $w+5b+3t+2s-y=0$，即 $s=3w+2t+b+4y$，等到 $b$ 首项消失后才能去掉它。

`ThirteenFoldFrame` 已给出 `Fold.choose`。仅需 `Setup` 即可同时选出上述三个整对象，满足 `D ≠ 0 ∨ H ≠ 0 ∨ F ≠ X^13`，其中 `H` 是根的缩放差，`F` 是平移缩放后的多项式。仍需从响应约束证明 `H` 属于 `ray`，以及二阶系数符合 `Fold.pure` 的前提。3196 项增量构建和公理检查通过。

`ThirteenDual`、`ThirteenDualLayer`、`ThirteenDualRead` 为两个乘子都趋于极点的情形准备了七变量截断检查。`Dual.Bound` 要求 $d·7$ 余数为零，且支撑内被舍去的项乘以 $d$ 后余数为零。保留总次数不超过 3 或按 $(1,1,2,3,2,4,4)$ 加权次数不超过 6 的所有项。`Dual.read` 用 112 位数位核验保留系数后，推出实际表达式乘以 $d$ 后余数为零。下一步构造 42 个方程的参考根，并证明实际根满足同一比较。3199 项构建和三条定理的公理检查通过。

`ThirteenDualRows` 至 `ThirteenDualTable` 的 60 组等式已由内核逐一重算。`Dual.record` 从 `Bound` 给出特征零的 42 个主方程、10 个剩余响应、平移后 9–12 号、分别乘两个倒数的均值以及交叉关系两部分的余数。坐标为 `Jet.point h` 的 $s,t,a,b_0$，以及 $b=b_0-5st-5s^2$、$c=h_7-5-a-4b_0-2st-3s^2$，末两个坐标按次序为原乘子倒数。脚本 `python3 -B tools/certificates/generate390_dual.py` 重建数据和检查。3209 项构建通过，四个定理仅用标准公理。下一步用均值的一阶差和 42 阶可逆矩阵控制实际根相对 `Dual.ref` 的误差。

`ThirteenDualDiff` 至 `ThirteenDualCompare` 已证明 `Dual.Compare.same`、`remainder`、`cross`。由 7 个指定位置对齐、42 个主方程和两个乘倒数的均值误差均足够小，推出 49 个系数误差均足够小。核验了均值的速度导数模 7 为 1 和 42 阶雅可比矩阵满秩。证明把 42 个自由误差和两个乘倒数的速度误差一起缩放。3213 项增量构建和公理检查通过。接下来从原 `Setup` 和缩放条件提供比较前提。

`ThirteenDualSource`、`ThirteenDualApply` 已从 `Setup` 得到 `Dual.Source`，核验七个指定位置的修正。对 `Precision`（`Bound` 再加 $d h_6^7$ 的余数为零），实际根与参考根逐项相合，十个响应 `out ξ (42+i)` 及交叉关系 `out ξ 58 + (v-1)*out ξ 59` 乘以 $d$ 后余数为零，平移后的四个系数有同精度展开。这里的速度和半差平方已除以 $u$ 和 $u^2$。3215 项构建和五条公理检查通过。下一步取 $d=δ^2$，从 `Fold.Frame.diff` 给出坐标界，证明 `H = Fold.ray S T A B (Q-B)` 及 `Q=0`。

`ThirteenDualLinear` 至 `ThirteenDualStage` 已完成共同缩放下的一阶比较。`Dual.adjust` 由 `Setup` 给出 `Stage`，其中 $δ^2(s,t,a,b,c)$ 的余数为 $(S,T,A,B,0)$，$H=\mathrm{ray}(S,T,A,B,-B)$，$δ^{14}·7$ 的余数为零，$δ^2h_6$ 的余数为 $T+5A+3B$，并有 `Fold.order` 的三次幂空段和第 25 项。`Stage.coeff` 把 9–12 号系数接回 `translate`。3219 项构建通过，五条定理公理检查通过。下一步先假设两个倒数乘以 $δ^2$ 都整，取 $d=δ^4$ 读出二次式，联用 `Fold.pure`，再排除某个倒数相对更大的情形。

`ThirteenDualTop` 到 `ThirteenDualAxis` 已证明 $F_{12}=0,F_{11}=4S$，且若两个倒数乘 $δ^2$ 都整，读出剩余方程的二次项后只剩 `Axis`，即 $S=A=B=0,T\ne0$，$δ^2 i,δ^2 j,j/i$ 的余数均为零。3223 项构建和公理检查通过。下一步以非零的 $t$ 为尺度，对 $t,a/t,b/t,c/t,i/t$ 取权 $1,1,2,2,3$ 做共同缩放。此处将 $c$ 的有效权重从 2 提高到 3，能直接使用交叉关系。相应极限记为 $x,a,b,c,p$，试算得到 $c=-x^2$、$b=3a^2+2ax+2x^2$，还有两条无公共非零解的四次式 $2a^3x+3a^2x^2+3ax^3+3x^4=0$ 和 $a^4-a^2x^2+ax^3+x^4=0$。完成后还要排除有倒数乘 $δ^2$ 不整的情形。

`ThirteenDualZoom` 至 `ThirteenDualQuartics` 已在 Lean 中完成上述加权缩放。`Dual.Stage.not_bounded` 先利用交叉关系与第 46、49 行消掉三个坐标，再由第 50、43 行得到四次式，两个三次乘子的线性组合给出 $x^7=0$，故所有坐标皆零，矛盾。3227 项构建与公理检查通过。令 $μ=δ^{-2}$，剩下的情形是 $P=\max(|i|,|j|)>|μ|$。接下来对 $E=\max(|t|,|a|,|b|,|c|,|μ|^2)$ 和 $P$ 分别归一化，在 $PE$ 读首项，在 $\max(P^2E,|bi|,|s^2i|)$ 读下一批。

`ThirteenDualFar` 至 `ThirteenDualFarSlopes` 已完成 $P,E$ 的归一化。`Far.Frame` 用 $p,e$ 分别表示两尺度的逆，$η$ 的坐标为 $es^2,et,ea,eb,ec,pi,pj$ 的余数。`Frame.nonzero` 用平移后的第 9、10 项排除前五项全零，`Frame.slopes` 由 $PE$ 上的第 42、46–48、50、51 行推出 $η.j,η.t\ne0$ 且 $η.s=η.b=η.c=0$（最后一项见 `c_zero`），仅余 $(η.k,η.a)=(4η.j,0)$ 或 $(η.j,3η.t)$。下一步同时缩放 $b,s^2,(pe)^{-1}$，在第 42、43、51 行把 $bi,bb,bc,s^2i$ 单独取出，其他项用 `Frame.term` 和 `Frame.precision`（$n=2$）。

`ThirteenDualFarBlock` 和 `ThirteenDualEnd` 实现上面的第二轮比较。第 42、43、51 行的系数取 $-6,2,5$，两种比例下都得到 $5Dη.t(η.j)^2=0$，其中 $D$ 是 $(pe)^{-1}$ 再缩放后的余数。于是三项全为零，矛盾。`ThirteenOne` 中的 `Lifted.no_thirteen` 和 `Conditions.one_shape` 已通过 3298 项构建和公理检查。至此第 11 条只余指数 7。

## 指数 7

`Conditions.one_shape` 给出 $F=(1+X)^7$。用 `Septic.normalize` 取 `tall := false`，$h_7=2$、模 $X^{49}$ 的余根为 $(1+X)^{14}$。`Septic.simultaneous` 与 `Septic.Joint.extend` 仍适用。优先尝试上述两列高项比例的线性消元。

### 无穷远处的尺度

[ShortSource](../J2/ThreeNinetyOne/Eleven/ShortSource.lean) 的 `Short.source` 直接用 `Lifted`，取 $v/u,z/u^2$ 为新参数，第四、第五幂的余数为 $L^7,L^{21}$。令 $a=[X^{49}](f^5-g^4)$。已证 $\theta_{5,4}(f,g)=49aX^{49}$ 且 $\bar a=-1$。[ShortScale](../J2/ThreeNinetyOne/Eleven/ShortScale.lean) 给出 $\delta\ne0$，$\delta^{-1}$ 约化为零，满足
$$
\delta^{-7}f(\delta X)\longmapsto X^7 P,\quad
\delta^{-21}g(\delta X)\longmapsto X^{21} Q,\quad
7\delta^{21}\longmapsto D,
$$
$P_0=Q_0=1$，次数至多 $15,6$，$D=0,P=Q=1$ 不能同时成立。缩放后方程右端为 $49a\delta^{21}X^{49}$。3226 项构建和公理检查通过。

### 缩放后的源项不消失

[ShortResidue](../J2/ThreeNinetyOne/Eleven/ShortResidue.lean) 和 [ShortCluster](../J2/ThreeNinetyOne/Eleven/ShortCluster.lean) 已证明局部因子提取及余式整性。[ShortWeight](../J2/ThreeNinetyOne/Eleven/ShortWeight.lean) 读出重数，[ShortNonzero](../J2/ThreeNinetyOne/Eleven/ShortNonzero.lean) 的 `Frame.nonzero` 得 $D\ne0$。3237 项构建通过，`Local.cluster`、`Frame.residue`、`Frame.nonzero` 只依赖三项标准公理。

若 $D=0$，对 $PQ$ 的非零根 $t$，取两个缩放后多项式中约化为 $(X-t)^i,(X-t)^j$ 的首一因子 $r,s$，其中 $i,j$ 为相应重数。逐次用 `Integral364.lift` 和 `Good.RedPoly.cancel`。令 $W=(5r's-4rs')/(49a\delta^{21})$，在 $rs$ 商内，$W$ 乘余下两因子的积等于 $X^{48}$。由互素、$\deg W<i+j$ 得 $W$ 整，比较首项得 $49\mid 5i-4j$。连同 $i\le15,j\le6$ 只许 $(4,5),(13,4)$，故只有一个非零根。余下两因子的余积为常数乘 $X^{28}$，余下的 $W$ 正比于 $X^{20}$ 模 $(X-t)^{i+j}$ 的余式，第 $i+j-1$ 项非零（$\binom{20}8,\binom{20}{16}$）。但按 $W$ 定义此项约化为零。

### 七倍下标的方程

[ShortPress](../J2/ThreeNinetyOne/Eleven/ShortPress.lean) 用 $5D_X(FG^2)=7(2FGD_XG+7a\delta^{21}X^{49}G)$，$D_X=X\partial_X$。这里 $F,G$ 是缩放后的多项式。在特征零先除去七倍下标的公共因子 7，随后约化。由 $D_X(PQ^2)=0$ 取 $PQ^2=R^7$。将压缩后的式子乘 $\operatorname{Frob}(\bar G)$，由 `Good.contract_power_euler` 和 `Good.contract_mul_power` 约掉 Frobenius。[ShortCubic](../J2/ThreeNinetyOne/Eleven/ShortCubic.lean) 的 `Frame.cubic` 已证明
$$
 R_0=1,\quad \deg R\le3,\quad 5Q D_X R=2R D_X Q+\kappa X^3 Q,\quad \kappa^7=-D\ne0 .
$$
3239 项构建及两处公理检查通过。

### 指数 7 后续试算（尚待 Lean 核验）

以下记 $C=R$，$l=-\kappa/5$。

1. 分解 $f=f_o f_i$，两常数项均 1，$f_o$ 次数 7 余 $1+X^7$，$f_i(\delta X)$ 余 $P$。外因子的第 7 项可取为任意约至 1 的单位。$h$ 是这两个因子的四次根之积。对外因子 1 至 6 格及 7 取共同尺度，记其四次根的非七倍项一阶偏差为 $(1+X^7)\sum y_jX^j$。第二响应的高列首十格在这一尺度上为 $(3y_4,2y_5,y_6,*,y_1,2y_2,3y_3,3y_4,2y_5,y_6)$，星号是 7 在该尺度的余数的非零倍。纯内项起于第 39 次，故由 $D\ne0$ 可舍去。比例 `Septic.pattern₂` 与此相冲，因此 $v,z$ 约化为零。
2. 令 $\lambda=\max(|\delta^{-1}|,|v|,\sqrt{|z|})$，以 $\max(\lambda^5,|y_j|,|7|)$ 及第二响应低端 2 至 5 格为共同尺度。去除外项后，纯内低端 2 至 5 格记 $A_2,\ldots,A_5$。它们在第 9、10、11 格分别重复两倍。外项低端 2 至 11 格为 $(3y_2,5y_3,5y_4,3y_5,y_6,0,y_1,3y_2,5y_3,5y_4)$。故 $A_2=A_3=A_4=0$，只容 $A_5+3y_5=0$。当 $y_5\ne0$，第三响应的高端第 9 格是 $5y_5$，低端该格没有贡献，可得第三响应 3 至 5 格亦为零。需验证各尺度确实足够。
3. 试算把 $H=Q^3\bmod X^7$ 代入第二低列 2 至 5 格与第 5 项均值条件（第 5 项用 $H_5+y_5$）。$C_1=2H_1,C_2=H_1^2+2H_2$，并有 $2 C D_X Q=5(D_X C+lX^3)Q$。当 $y_5\ne0$，第三低列 3 至 5 格再迫 $z=0$（同尺度余数）。用 $H_1=1,0$ 分别作消元，试算仅余 $H=(1+pX)^2,v=p,z=0,y_5=0$，$Q=(1+pX)^3$，$P=(1+pX)(1-pX)^7(1-3pX)^7$。此时仍需高阶消元。

### 分离七次因子

[ShortSplit](../J2/ThreeNinetyOne/Eleven/ShortSplit.lean) 的 `prepare` 先按剩余根 $-1$ 提取七次因子，再通过一个约化为 1 的膨胀使其首项和常数项均为 1，保持 $U,V,Z$。此后才用 `source` 和 `choose`。记 $f=rt$，外因子 $r$ 余 $1+X^7$，内因子 $t$ 余 1，$t(\delta X)$ 余 $P$。`Source.full` 将四次幂的相等延至模 $X^{55}$，[ShortRoots](../J2/ThreeNinetyOne/Eleven/ShortRoots.lean) 的 `Split.roots` 给出 $l^4=r,w^4=t,h=lw$（均模 $X^{55}$），$w(\delta X)$ 整且其余式 $H$ 满足 $H^4=P$ 模 $X^{55}$。3241 项构建及三处公理检查通过。

下一步在 7 及 $r_1/4,\ldots,r_6/4$ 的尺度计算 $l$ 的一阶偏差。以 $S=(1+X^7)^2$ 为基点。对任一系数表达式 $T$，$T(lw,v,z)-T(Sw,v,z)$ 的一阶余数等于 $T(l,0,0)-T(S,0,0)$ 的一阶余数（$w$ 余 1，$v,z$ 余 0，验证第二响应高端时不涉及 $v,z$）。高端用 $S^7$ 在 49 项内除常数外均有因子 7，与 $w_j$ 带 $\delta^{-j}$。

### 外因子的响应表

[ShortEdge](../J2/ThreeNinetyOne/Eleven/ShortEdge.lean) 以 1、37、29、28、42、42、28 作七倍项提升，四次方在模 $49,X^{49}$ 下是 $1+X^7$。记 $x_0=\overline{7d}$，$x_i=\overline{dr_i/4}$（$1\le i\le6$），$d$ 为任意使上述数整的乘子。`Edge.Bound` 只记录整性及余数，不要求非零。[ShortEdgeRead](../J2/ThreeNinetyOne/Eleven/ShortEdgeRead.lean) 和 [ShortEdgeRows](../J2/ThreeNinetyOne/Eleven/ShortEdgeRows.lean) 的 `Edge.root`、`Edge.rows` 已证明 $l$ 的前 49 项符合输入表以及四组输出表 `y₂, y₃, a₂, a₃`，分别对应 $d$ 乘 $\mathrm{high}_2,\mathrm{high}_3,6\mathrm{low}_2,2\mathrm{low}_3$。低端此处用 $u=1,v=z=0$。3244 项构建和两处公理检查通过。

`ShortParallel` 到 `ShortVelocity` 已完成路线第 3 步。用 `Parallel` 同时比较原式与去掉外偏差后的式子，以及纯外式和基准式。证明差的一阶约化相等后，从第 39 项起的纯内贡献可由内尺度估为零。因而 `Roots.high` 在任意 `Edge.Bound` 上给出第二高列的十格。取外尺度使至少一格非零，用第 0、7 格的重复打破比例，`velocity` 得出两个余数均为零。`stage` 将剩余数据打包。下一步为路线第 4 步，注意在共同尺度上若外系数全部比尺度更小，还要单独处理第二高列乘常数后第 3 格可能非零的情形。

`ShortZoom` 确定 $\varepsilon$，使 $\varepsilon\delta^{-1},\varepsilon v,\varepsilon^2 z$ 整且至少一个非零余数，$\varepsilon^{i}7$ 在 $i<21$ 时余零。`ShortGraded` 逐项证明低列和均值的齐次性。`ShortEcho`、`ShortEchoRows` 从 $S=(1+X^7)^2$ 证明两组低列 $T(Sw)_i=T(w)_i+2T(w)_{i-7}+7a_i$（$i<14$，$a_i$ 整，负下标为零）。`ShortRestore` 允许由总低列减去外低列来恢复 $T(Sw)$。后续统一选取 $d$ 使 $d\varepsilon^{-5}$、$d$ 乘外偏差、$dc$ 乘外偏差均整。将短列的三对重复式相减即得纯内第 2 到 4 项在此尺度上余零。

`ShortCommon` 到 `ShortMean` 验证了第 4 步需要的第五阶界。记 $x_i=\overline{d\,\mathrm{data}_i}$，$y_i=\overline{dc\,\mathrm{data}_i}$。这里第 0 格为 7，余下六格为外因子的系数除以 4。重复式消去纯内第 2 至 4 项，比例关系再给出除 $x_5,y_0$ 外全部为零，且 $x_5 y_0=0$。若 $d\varepsilon^{-5}$ 余零，第 5 项亦无贡献，故这两格全零，违背共同尺度的选取。由此 `Stage.fifth` 可直接用 $d=\varepsilon^5$。设 $B=\overline{\varepsilon/\delta},W=H(BX)$，参数也以 $\varepsilon$ 缩放。`Fifth.low` 给出 $W$ 的第二低列第 2、3、4 项为零，`Fifth.terminal`、`Fifth.mean` 证明只要再有第 5 项为零，则 $x,y$ 全零且均值条件转移到 $W$。

缩短第 5 步的试算：按 $B$ 缩放三次式及 $Q$，先证明 $W\equiv Q^3\bmod X^7$。用 $W_1=1,0$ 分别消元，三次式方程及前三个低列方程就应当足以给出 $W_1\ne0$ 时的整组形状，$W_1=0$ 时应有 $W_2=0$，然后退化到 $W\equiv1$。两种形状都使第 5 项为零，故可以在末步才使用均值，不必先处理第三响应。尚须内核验证。

`ShortCore` 到 `ShortProfile` 完成第 5 步。校正先前试算：取第 $i$ 项时，$5D_XR\,Q-2R D_X Q$ 中 $R_j Q_{i-j}$ 的乘数是 $7j-2i$。因此第 7 项直接给出 $aQ_4=0$，这里 $a$ 是按 $B$ 缩放后的三次式参数。若 $a=0$ 则 $B=0$ 且 $W=1$，低列第 2 项给 $Z=-V^2$，第 5 项为零，故可用均值条件得到 $3V^5=0$，矛盾。于是 $Q_4=0$。将这一格和三次式九格、低列三格一起消元，详见 [生成器](../tools/certificates/generate390_short.py) 与 `ShortCertificate`。`ShortEvaluation` 核对方程，`ShortResult` 取消元结论。消元令 $Q_1=3p$，内核验证 $(pv-p^2)^8$ 和 $(Q_2-3p^2)^5$ 在相应方程的理想内，最后 $Q=L(p)^3$；$p=0$ 被次数上界排除。由 `Full.form` 得 $p=V$，$Z=0$，$a=-V^3$，缩放的 $P=L(V)L(-V)^7L(-3V)^7$。此时低列第 5 项也为零，前述两个偏差列在第五阶都余零。整个比较未使用第三响应。

`Short.profile` 的输出把尺度重取为 $v^{-1}$，余数固定 $V=1$、$B$ 已吸收入多项式、$D=1$。特别是 $\overline{7/v^{21}}=1$，$\overline{z/v^2}=0$，$t(X/v)$ 余 $L(1)L(-1)^7L(-3)^7$。下一步取 $t$ 的单根因子 $L(p)$，$p/v$ 余 1，证明另两组七重根的导数在内尺度上均被 7 整除。之后须继续用包含均值和响应的原方程升阶，参见底稿第 19059–19074 行。底稿中其它均值为零的额外条件不可假定。

### 模主理想 $(7)$ 的七项分组

[ShortTwin](../J2/ThreeNinetyOne/Eleven/ShortTwin.lean) 在 $T=t(v^{-1}X)$ 中提起单根，写成 $(1+\beta X)N$。$\bar\beta=1$，$\bar N=L(-1)^7L(-3)^7$。由缩放后的顶端方程及 $N$ 与剩余因子的互素性，$N'/7$ 各系数都在赋值环里。

[ShortSlope](../J2/ThreeNinetyOne/Eleven/ShortSlope.lean) 记 $W=w(v^{-1}X)$，在 $W^4\equiv T\bmod X^{55}$ 上求径向导数并消去 $W^3$，得 $4(i+1)W_{i+1}+\beta(4i-1)W_i\in 7O$。[ShortCong](../J2/ThreeNinetyOne/Eleven/ShortCong.lean) 的 `Cong7` 表示在赋值环里模 $(7)$ 同余。[ShortBlock](../J2/ThreeNinetyOne/Eleven/ShortBlock.lean) 的 `Profile.bands` 给出 $W_{7k+j}\equiv W_{7k}[X^j](1+\beta X)^2\bmod 7O$，其中 $j<7,\ 7k+j<55$。

下一步把七项分组带入第二响应，放大比较 $\beta-1,Z=z/v^2$ 和外因子 $r$ 的各项。先补到 $r_i\in 7O,\ c\in O$，再比较各项按 $v^i$ 缩放的扰动。最后的均值与第三响应联立仍待核验。

### 三阶比较得到整性

[ShortStretch](../J2/ThreeNinetyOne/Eleven/ShortStretch.lean) 给出均值和两个响应的精确缩放。[ShortPairRow](../J2/ThreeNinetyOne/Eleven/ShortPairRow.lean) 逐项验证 $6\operatorname{low2}$ 的前十二项模 $(7)$ 的值。设 $s=\beta-1$，$b=v^{-2}z$，第一组仅第 2、3、4 项可能非零，分别为 $3s-3b,\ 2s^3-2s^2-2sb+3s-2b,\ (1+s)^2b$。第二组相应项乘以 $W_7$。

[ShortCoarse](../J2/ThreeNinetyOne/Eleven/ShortCoarse.lean) 把 $v^3s,v^3b$ 与外列和它的 $c$ 倍一起放大。若 $7d$ 的剩余为零，第 4 项以后的放大值为零，第 2、3 项与后续重复列比较也得零。由此 [ShortCoarseRows](../J2/ThreeNinetyOne/Eleven/ShortCoarseRows.lean) 结合已有的比例关系排除所有放大值都为零的情形。于是 [ShortSolid](../J2/ThreeNinetyOne/Eleven/ShortSolid.lean) 得 $c\in O,\ r_i,l_i\in7O$（$1\le i\le6$）。

下一步考虑 $r_i/(4v^i)$（$1\le i\le5$）、$s,b$ 和 $7$ 的共同放大。用首组与次组第二响应及均值作线性比较。

### 第二响应的两组差

[ShortCorrection](../J2/ThreeNinetyOne/Eleven/ShortCorrection.lean) 对 $l-(1+X^7)^2$ 除以 7，再模 $(7)$ 比较。$(1+X^7)^7\equiv1\bmod(7,X^{49})$ 给出 $l_{7+i}-l_i\in49O$（$1\le i\le6$）。

[ShortWindow](../J2/ThreeNinetyOne/Eleven/ShortWindow.lean) 至 [ShortChange](../J2/ThreeNinetyOne/Eleven/ShortChange.lean) 记 $A_i=v^{-i}h_i,\ B_i=v^{-i}h_{7+i}$，$C_i=B_i-h_7A_i$。$A_i$ 在前七项的剩余为 $1,2,1,0,0,0,0$。若 $7d$ 剩余为零，$d C_i$ 剩余为零可推出 $d(A_i-[X^i](1+\beta X)^2)$ 剩余为零。用到 $h=l w$ 的截断卷积按第七项切开，及内层分组公式。

[ShortContrast](../J2/ThreeNinetyOne/Eleven/ShortContrast.lean) 取 $R_i$ 为第二响应低列的六倍，比较 $v^{-i}(R_{7+i}-h_7R_i)$（$1\le i\le 3$）。[ShortTriangular](../J2/ThreeNinetyOne/Eleven/ShortTriangular.lean) 已证若上述三个差的 $d$ 倍剩余为零，则三个 $d C_i$ 的剩余都为零，进而上述三项 $A_i$ 的偏差消失。

接下来只需对 $7,A_1-2,A_2-1,A_3,A_4,A_5,b=v^{-2}z$ 取公共尺度 $d$。先从第 5 项证明 $7dc/v^5\in O$，从而第 2–4、8–10 项相应的差消失。用首组三项和均值证明 $7d$ 必为单位，再取 $d=1/7$ 与第三响应比较。

### 按速度幂归一化后的整除性

[ShortReadings](../J2/ThreeNinetyOne/Eleven/ShortReadings.lean) 核验八行七列的系数，依次为均值、四个第二响应项、三个第三响应项。列依次是 $7,A_1-2,A_2-1,A_3,A_4,A_5,b=v^{-2}z$ 乘以 $d$ 后的剩余。第二和第三响应的低列都先去掉 $v^i$，并分别乘 6 和 2。

[ShortControl](../J2/ThreeNinetyOne/Eleven/ShortControl.lean) 利用第二响应第 5 项的高列除以 7 后剩余非零，得到 $7dc/v^5\in O$，于是前述三组差的右端都消失。[ShortRefined](../J2/ThreeNinetyOne/Eleven/ShortRefined.lean) 选取使七列同时有界且至少一列非零的 $d$。若 $7d$ 剩余为零，三角消元给 $x_2=x_1,\ x_3=0$，再联立均值与前三个第二响应项得到所有 $x_i=0$。因此可取 $d=1/7$。`Fine.refined` 返回 $x_0=1$、其余六列的剩余和八行响应值，特别地 $c/v^5\in O$。

下一步对第三响应的高列依次证明第 3 项在 $7O$，第 4 项除以 7 后剩余非零，第 5 项在 $7vO$。用第 4 项控制比例常数 $e/v^4$，再用第 3 项推出 $b/7$ 剩余为零，第 4 项推出 $e/v^4$ 剩余为零。最后第 5 项与前面的行混合可得矛盾。

### 七次幂的第三响应高列

[ShortLinear](../J2/ThreeNinetyOne/Eleven/ShortLinear.lean) 把任意满足 $7d$ 剩余为零的缩放因子用于前三项的三角关系，得到外根一次项除以 $7v$ 仍整，且 $v^{-1}h_1\equiv 2\beta\pmod 7$。[ShortSupport](../J2/ThreeNinetyOne/Eleven/ShortSupport.lean) 到 [ShortFlow](../J2/ThreeNinetyOne/Eleven/ShortFlow.lean) 把外根的径向导数和内根的修正导数相加，经乘积法则得到原根的微分方程。在下标模 7 余 1 的位置，除以 7 后仍含因子 $v$。

[ShortSixth](../J2/ThreeNinetyOne/Eleven/ShortSixth.lean) 对六次幂应用同一方程，读取第 34、35、36 项。[ShortUpper](../J2/ThreeNinetyOne/Eleven/ShortUpper.lean) 的 `Short.Sixth.columns` 给出 $H_i=\operatorname{high3}(h,i)$ 的三个界，$H_0/7$ 整，$H_1/7$ 剩余为 5，$H_2/(7v)$ 整。

### 七次幂的消元和第 11 条的结论

记八行变分表的行值为 $F_0,\ldots,F_7$，坐标为 $x_0,\ldots,x_6$。已知 $x_0=1$ 且 $F_0,\ldots,F_3$ 均为零。令 $a=2\cdot31\cdot32\cdot33\,e/v^4$。由第三响应的中列，$a$ 整且剩余为 $F_6/5$。低列给出 $F_5$ 是 $avH_0/7$ 的剩余，所以 $F_5=0$。在特征 7 下，$F_6=F_1-F_2-F_5=0$，因此 $a$ 的剩余为零。高列给出 $F_7$ 是 $aH_2/(7v)$ 的剩余，因而也为零。最后

$$x_0=2F_0+F_1+3F_3+3F_5-F_7=0,$$

与归一化矛盾。两条行关系和上述消元都在 [ShortFinish](../J2/ThreeNinetyOne/Eleven/ShortFinish.lean) 中核验。[ShortEliminate](../J2/ThreeNinetyOne/Eleven/ShortEliminate.lean) 将最后一种余型的矛盾接回两组响应与均值方程，[Last](../J2/ThreeNinetyOne/Eleven/Last.lean) 的 `J2.ThreeNinetyOne.track11` 从原始路径直接推出 `False`。
