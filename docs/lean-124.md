# 从 112 次到 124 次

[主定理](../J2/Degree124.lean)和[独立陈述](../Checks/Degree124.lean)适用于任意特征零代数闭域。仍用正文 §1 的次数约定。

## 112 次的直接三重边

[归约](../J2/Direct/Input.lean)从 $(M,B)=(12,4)$ 的三重根出发，按正文 §3.5 对 $(r,s)=(2k+1,3k+1)$ 的族作正向与反向消元。支撑界、平移和消去外部幂的步骤见 [Outer](../J2/Direct/Outer.lean)、[Inside](../J2/Direct/Inside.lean) 和 [Unpad](../J2/Direct/Unpad.lean)。[卷积方程](../J2/Direct/Convolution.lean)给出五列 $a,b,c,d,e$ 的四个关系及一个非零条件。

设 $A=a_{k+1}, B=b_{2k+1}$。比较最高项得到
$$
12(2k+1)^2B^2-12(2k+1)(k+1)BA^2+(k+1)(3k+2)A^4=0 .
$$
由 $B\ne0$ 可取 $A=1$，另一方面低阶方程给出 $d_0(b_1-a_0a_2)\ne0$。在 $k=2$ 时，[顺次消元](../J2/Direct/TwoRows.lean)给出 $b_5\in\{1/5,2/5\}$。两支都可依次解出 $b_4,b_3,b_2,b_1,d_0$，并从剩余方程的[显式线性组合](../J2/Direct/TwoEnd.lean)得到 $a_2^8=0$，进而 $d_0=0$。每一步都在 Lean 中验证。

## 120 次的两个角点

内核枚举 120 至 124 次只留下 $(80,120)$ 的三种情形。

- $(28,8)$ 的四重根与七重根共用[多项式留数](../J2/Double/Principal.lean)。这里最高行系数随横坐标变化。[正权方向的次数估计](../J2/Double/Boundary.lean)给出 $\deg W\le4$。四重根取第 5 项，复用 [108 次的末端证明](lean-111.md)。七重根取第 4 项，非零迫使取等。取等时每个上方方向都集中到单个极点，有限次剪切后可再次使用转置矩证明。二者的入口在 [OneTwenty/Corner](../J2/OneTwenty/Corner.lean)。
- $(30,10)$ 六重根的终端方程允许解，改由左端点 $(2,3)$ 排除。其左边若斜率小于 1，辅助式的最高项方程矛盾。斜率等于 1 由下文排除。斜率大于 1 违背正整截距。见 [Lower/Slope](../J2/Lower/Slope.lean)。

## 恰当微分的多项式证明

当 $[P,Q]=c\ne0$，逐项积分闭形式 $c^{-1}Q\,dP+X\,dY$ 得到[多项式原函数](../J2/Lower/Primitive.lean) $G$，满足 $[P,G]=XP_X$。取权 $w=(-1,1)$，设 $H$ 是 $P$ 的正权 $a$ 首式且有两项以上。[有限消元](../J2/Lower/Stop.lean)保持源项 $XP_X$，使首式满足
$$
[H,U]=S X H_X,\qquad [H,S]=0,\qquad \deg_w U=\deg_w S=b.
$$
置 $f=H(X,1),g=U(X,1),t=S(X,1)$，则 $afg'-bgf'=-tXf'$ 且 $aft'=btf'$。在 $f$ 的一个非零根 $z$ 处记三者的阶为 $m,n,l$，于是 $al=bm$。第一式乘以 $X-z$ 再约去 $(X-z)^m$ 后，右侧恰为 $l$ 阶，左侧第 $n$ 项正比于 $an-bm$ 且更低次项为零。若 $n=l$ 则该系数消失，若 $n\ne l$ 则左右阶数不同。[根重数证明](../J2/Lower/Exact.lean)给出矛盾。[对角线禁边定理](../J2/Lower/Diagonal.lean)由此只用普通多项式完成留数比较。
