# 380 次第 1 条路径的三行方程

[交接总表](lean-handoff.md)中的第 1 条对应[正文 §4.8](jc2d_1_404.md#L8752) 的 `380-228-001` 步 19 序 1。次数对为 $(228,380)$。正文给出了排除思路，Lean 在 `932b1fd` 只证明到了 `System.low`。**下一步要从三行方程推出矛盾。**

## 已证的归约

导入 `J2.Octuple380.Low`，在 `namespace J2.Octuple380` 内，设 `[Field K] [CharZero K] [IsAlgClosed K]`，给定 `h : Input P Q H z`，可取出模型和方程组。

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

`System.first_bound` 给出 $\deg Z\le21$。[`System.low`](../J2/Octuple380/Low.lean) 给出某个 $u\in K$ 及 $L=M-uA^3$ 满足 $\deg L\le11$。这里的 $L$ 只按次数选取，和正文长除所定义的同名多项式之间的关系有待证明。

## 待证步骤

1. 令 $Z_0=Z-JbT^2$。从 `Equations.one` 改写出 $[A,Z_0]_{3,7}=-7JT^2(B-bA')$。先用 `foot` 消掉右侧的二次项，再用 `linear` 逐项比较左侧的零、一次和二次项，目标是 $T^3\mid Z_0$。
2. 若 $Z_0=0$，上式会要求 $B=bA'$，与 $\deg B=7$ 及 $\deg A=9$ 冲突。对非零 $Z_0$，尝试用 [`br_degree`](../J2/IntegralAxis/Degree.lean) 和右侧次数至多 10 证明 $\deg Z_0=21$。
3. 对照[正文的倒读与长除](jc2d_1_404.md#L8779)，考虑 $f=X^9A(1/X)/A_9$、$g=X^{15}D(1/X)/D_{15}$。目标是把角方程化为 $f(0)=g(0)=1$、次数为 $8,13$ 的 [GD 截断条件](lean-gd.md)。再由 $Z_0,L$ 推出正文对第三行高次系数的相容条件。定标时要同时追踪 $J,B,W$。
4. 最后仍要证明这些条件矛盾。若采用模素数消元，可参考[特化](../J2/Good/Specialize.lean)和[截断非零性](../J2/GD/JetNonzero.lean)。此分支还没有验证可用的素数或消元证书。

得到 `False` 后，按[交接总表](lean-handoff.md)合并四条路径。
