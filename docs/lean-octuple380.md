# 380 次第 1 条路径的三行方程

[交接总表](lean-handoff.md)中的第 1 条对应[正文 §4.8](jc2d_1_404.md#L8752) 的 `380-228-001` 步 19 序 1。次数对为 $(228,380)$。[`Octuple380.exclude`](../J2/Octuple380/End.lean) 已从三行方程推出三个二阶子式为零，并在特征 7 证明它们与角方程不相容。

## 已证的归约

导入 `J2.Octuple380.End`，在 `namespace J2.Octuple380` 内，设 `[Field K] [CharZero K] [IsAlgClosed K]`，给定 `h : Input P Q H z`，可取出模型和方程组。

```lean
obtain ⟨F, G, a, b, J, hm⟩ := model h
have hs := system hm
have hz := hs.first_bound
obtain ⟨L, u, hdeg, heq⟩ := hs.low
```

1. [`Input`](../J2/Octuple380/Central.lean) 即 `Branch P Q H z 76 3 5 57 19 7 2 19 5 8`。`central` 给出中央首面 $p(qT^3+rT)^3$，其中 $pqr\ne0$。[`Focus.shift`](../J2/Octuple380/Focus.lean) 保留这个首面，[`ready`](../J2/Octuple380/Lower.lean) 取得斜率 $7/3$ 的终角。
2. [二次换元](../J2/Octuple380/Quadratic.lean)和[源项变换](../J2/Octuple380/Source.lean)给出两张局部表。[定位](../J2/Octuple380/Probe.lean)、[读数](../J2/Octuple380/Read.lean)及[首项传递](../J2/Octuple380/Leading.lean)将中央首面转成三个系数的关系。
3. [`model`](../J2/Octuple380/Model.lean) 给出 $F,G,a,b,J$，其中 $J\ne0$。$F$ 的支撑满足 $2i+j\le9$，且 $\operatorname{localJac}_{3,5}(F,G)\equiv J(y+bx+ax^2)^2\bmod x^3$。下面的 $a,b$ 取自 Lean 的 `line a b`，按 $x^2,x$ 排列。

## 已证的一元方程和次数界

[`system`](../J2/Octuple380/Rows.lean) 按 $x^0,x^1,x^2$ 取 $F$ 的三行 $A,B,W$ 和 $G$ 的三行 $D,I,H$。这些行均为 $T$ 的多项式。正文小输出中的 $C$ 在 Lean 中写作 $W$。`System` 参数顺序是 `A D B I W H J a b`。记 $A_j=[T^j]A$，其他多项式同理。按 [`br` 的定义](../J2/IntegralAxis/Rows.lean)，$[U,V]_{i,l}=iUV'-lU'V$，有

$$
\begin{aligned}
[A,D]_{3,5}&=JT^2,\\
[B,D]_{2,5}+[A,I]_{3,4}&=2JbT,\\
[W,D]_{1,5}+[B,I]_{2,4}+[A,H]_{3,3}&=J(b^2+2aT).
\end{aligned}
$$

`System` 的字段和[角方程的推论](../J2/Octuple380/Angle.lean)给出

$$
\begin{gathered}
\deg A=9,\quad\deg D=15,\quad\deg B=7,\quad\deg W\le5,\quad 3A_9W_5=B_7^2,\\
A_0=D_0=D_1=0,\quad B_0=bA_1,\quad A_1D_2=J\ne0 .
\end{gathered}
$$

[第一次与第二次消元](../J2/Octuple380/Response.lean)使用

$$
Z=3AI-5BD,\qquad M=3A^2H-4ABI+(5B^2-5AW)D .
$$

`Equations.one`、`Equations.two` 分别得到

$$
\begin{aligned}
[A,Z]_{3,7}&=6JbTA-7JT^2B,\\
[A,M]_{1,3}&=JA^2(b^2+2aT)-4JbTAB+JT^2(3B^2-2AW).
\end{aligned}
$$

`System.first_bound` 给出 $\deg Z\le21$。[`System.low`](../J2/Octuple380/Low.lean) 给出某个 $u\in K$ 及 $L=M-uA^3$ 满足 $\deg L\le11$。后续论证只用这个次数界，无需把 $L$ 与正文长除所定义的同名多项式作比较。

## 修正项和倒读后的三个子式

[`System.cube` 和 `System.corrected_degree`](../J2/Octuple380/Correct.lean) 已证明
$T^3\mid Z-JbT^2$ 且差的次数为 21。因而有 $Z=JT^2U$，$U(0)=b$，$\deg U=19$。
[商恒等式](../J2/Octuple380/Quotient.lean)给出 $T^3\mid L$ 和 $AV=L+JT^2 A'U^2$。这里直接使用原三行消元所得的 $L$，不需预设其十一次项。
[`System.normal`](../J2/Octuple380/Normalized.lean) 同时把 $A,D,U$ 首一化，吸收第二变分中的 $J$，并同步缩放 $B,W,a,b$。

将首一化的 $A,D,U,B,W,L,V$ 分别按 $9,15,19,7,5,11,39$ [倒读](../J2/Octuple380/Reverse.lean)，记为 $f,g,u,E,w,S,v$。记 $\delta f=Xf'$。有
$\theta_{5,3}(f,g)=kX^{21}$，$k\ne0$，$u^3\equiv f^7\bmod X^{19}$，$u_{19}=b$，$v_{38}=b^2$，$v_{39}=0$。令

$$
fH\equiv (\delta f)u\pmod{X^{41}},\qquad
V_*=9u^2-uH,\qquad v-V_*=X^{37}P .
$$

[第一变分和商式](../J2/Octuple380/Division.lean) 给出 $9b=H_{19}$，$E_0=-H_{20}$，$E_1=-H_{21}-f_1H_{20}$ 及 $S\equiv fP\bmod X^4$。
代入[第二变分](../J2/Octuple380/Third.lean)，得到 $t=2P_0$ 满足

$$
\begin{aligned}
f_1t&=b^2+17P_1,\\
2f_2t&=f_1(b^2+15P_1)+18P_2-4bE_0,\\
9f_3t&=3(f_2(b^2+13P_1)+16f_1P_2+19P_3-4bE_1)+7E_0^2 .
\end{aligned}
$$

[`System.obstruction`](../J2/Octuple380/Minors.lean) 用 $P_1=b^2-(V_*)_{38}$，$P_2=-(V_*)_{39}$，$P_3=-(V_*)_{40}$ 消去 $t$，得到 `Compatible f U H`。这三个齐次二阶子式权为 40、41、42，未除以 $f_1,f_2,f_3$ 中的任何一个。以上模块均已增量构建通过。

## 7 处特化与纯幂情形

[伸缩](../J2/Octuple380/Dilation.lean)和[降模](../J2/Octuple380/Reduction.lean)保留三个子式。
[收缩引理](../J2/Good/Multiple.lean)将间隙写成 $21=3\cdot7$，先除去 7，再提取 7 的倍数项。记这个提取运算为 $[P]_7=\sum_i P_{7i}X^i$，上划线表示系数的七次幂。
[特化定理](../J2/Octuple380/Special.lean)给出剩余域中的三表 $f,g,L$，常数项为 1，次数至多为 $8,13,19$，不全为 1。此处 $L$ 是两幂差的商。写 $f^5-g^3=cX^{21}L$，$W=[Lg^4]_7$，则

$
(3W+\delta W)\bar g-(\delta\bar g)W=3[f^4g^3]_7\bar g .
$

[纯幂排除](../J2/Octuple380/Pure.lean)已证明 $c\ne0$。若 $c=0$，则 $f=A^3,g=A^5$，$\deg A\le2$。
取 $D=\bar A$，$V=[LA^6]_7$，$B=[A^6]_7$，得到
$(3V+\delta V)D-3V\delta D=3BD^2$。
最高两项给出 $B=1$，前四项给出 $D_1^2=4D_2$。于是 $A$ 是一次式的平方，代回 $B=1$ 得 $A=1$。再由辅助方程推出 $L=1$，矛盾。

[四因子分解](../J2/Octuple380/Factors.lean)已利用 $5i\equiv3j\pmod 7$ 得到
$f=A^2BD^7$、$g=AB^4E^7$，四个常数项为 1，且
$2\deg A+\deg B+7\deg D\le8$，$\deg A+4\deg B+7\deg E\le13$。

## 消去辅助商和六种情形

记 $N=AD^5$，$M=BE^3$，$R=AB^3E^4$。将两幂差乘 $g^4$ 后收缩，利用 $(RN)^7=f^5g^4$ 和 $RM=g$ 得到
$\bar R(\bar N-\bar M)=cX^3 W$。于是 [前三个系数相同](../J2/Octuple380/Gap.lean)，$\Delta=N_3-M_3$ 满足 $\Delta^7=c\ne0$。
[消去 $W$](../J2/Octuple380/Euler.lean) 得到

$$
\overline{D^2((\delta A)DBE+5A(\delta D)BE-(\delta B)ADE-3BAD(\delta E))}
=3cX^3[f^2]_7.
$$

右边的次数至多为 5。取四、五次项，再加入 $N_2-M_2=0$ 和三个子式，共六个方程。
[伸缩不变性](../J2/Octuple380/Feasible.lean)允许把一个非零系数化为 1。下表按常数项为 1 的约定列出四因子，$x,y$ 取值在剩余域中。

| 证书 | $A$ | $B$ | $E$ | $D$ |
| --- | --- | --- | --- | --- |
| [D](../J2/Octuple380/ChartD.lean) | $1$ | $1+(5-3x)X$ | $1+xX$ | $1+X$ |
| [Eb](../J2/Octuple380/ChartEb.lean) | $1+(x+3)X+(3x+3)X^2$ | $1+xX$ | $1+X$ | $1$ |
| [E](../J2/Octuple380/ChartE.lean) | $(1+X)^3+xX^3+yX^4$ | $1$ | $1+X$ | $1$ |
| [A](../J2/Octuple380/ChartA.lean) | $1+X^3+xX^4$ | $1$ | $1$ | $1$ |
| [B](../J2/Octuple380/ChartB.lean) | $1+xX+yX^2+X^3$ | $1+xX+yX^2$ | $1$ | $1$ |
| [C](../J2/Octuple380/ChartC.lean) | $1+xX$ | $1+xX+X^3$ | $1$ | $1$ |

[前三种](../J2/Octuple380/Shape.lean)处理 $D$ 或 $E$ 非常数的情形。此时用一次项归一化。若二者均为常数，按 $\deg B=0$、$1\le\deg B\le2$ 和 $\deg B=3$ 分成[后三种](../J2/Octuple380/Classify.lean)，用非零三次项归一化。

[生成器](../tools/certificates/generate380_octuple.py)按总次数递增搜索线性组合。Lean 先[检查系数表](../J2/Octuple380/Tables.lean)，由[唯一性](../J2/Octuple380/Unique.lean)确认第 19 项及三个子式。随后[核验线性组合](../J2/Octuple380/Certificate.lean)，E 情形得到 $\Delta^7=0$，其余情形得到 $1=0$。每份证书都用内核计算核对，构建时不调用生成器。
