# 从穿越边到 64 次定理

[主结论](../J2/Degree64.lean)为 `J2.jc2_le_64`。输入只有特征零代数闭域、两个二元多项式、总次数上界和非零常 Jacobian。[独立检查](../Checks/Degree64.lean)把输出写成代数自同构。下面记录正文 §1.2、§2.1 在 Lean 中的具体实现，以及压缩系数表时使用的变量约定。

## 1. 穿越边及真分裂

[Branch](../J2/Crossing/Branch.lean) 记录穿越边上的实际共同幂根 $H$ 与非零重根 $z$。记 $D=uB-vM$，$c=u-v$，$k$ 为该根重数。第一轮通过 $Y=1$ 的投影找根。对 $v=1$ 另有
$$
H(1,T^u)=T^D H(T,1).
$$
在 $z\ne0$ 处，$T\mapsto T^u$ 的导数非零。[换元引理](../J2/Univariate/Change.lean)说明 $H(1,Y)$ 在 $z^u$ 处同样有重数 $k$。

[局部表](../J2/Local/Chart.lean)用 $P,Q$ 表示清掉外部幂后的多项式，用 $E,F$ 记录两个外部次数。置
$$
R_E(P)=EP-XP_X,\qquad L_{E,F}(P,Q)=R_E(P)Q_Y-P_YR_F(Q).
$$
初始源为 $J X^{(r+s)D-c}$，外部次数为 $rD,sD$。这里的 $J$ 吸收了坐标变换的非零常因子。$X=0$ 的边界多项式在零点的阶分别为 $rk,sk$。

取首个并列斜率 $a/b$，令 $d=bD-ak$，$e=bc-a$。临界时 $e=(r+s)d$ 且 $b\mid r$ 或 $b\mid s$。在此前若出现完全幂，$b=1$，平移后斜率严格上升，能继续平移的整数斜率小于 $c$。否则存在真分裂，得到 $d\mid ck-D$、$d\nmid e$，并有重数 $l<k$ 的新局部表。分裂首式的指数同余于 $k\pmod b$。非零根满足 $bl\le k$，零根满足 $l\equiv k\pmod b$。

[覆盖定理](../J2/Local/Tree.lean)只证明每个实际多项式对一定通过筛选，保留项仍需排除。[内核计算](../J2/Degree63.lean)在 $d\le64$ 时只留 $(r,s,M,B,u,v,D,c,k)=(3,4,12,4,4,1,4,3,3)$。$M+B\le g\le64/s$ 给出 $g=16$。

## 2. 直接三重边

改用第二投影，原单项式 $X^iY^j$ 在外部次数 $E$ 时变成 $X^{E+i-4j}Y^j$。所有指数非负由原混合权上界保证。[初始表](../J2/Triple/Input.lean)的边界为 $pH^3,qH^4$，其中
$$
H=Y^3(Y+\alpha),\qquad \alpha pqJ\ne0.
$$
临界前的真分裂已经被筛选排除。平移掉完全幂后，斜率为 $5/4$。两分量的指标分别满足 $4i+5j\ge45,60$，又有 $i+5j\le60,80$。

从 $Q^3$ 出发，在外部次数 48 下依次减去 $X^{48-B} P^iQ^j$ 的常数倍。若当前层 $B>23$，则边界常微分方程在 $-\alpha$ 的简单根给出 $4\mid B$，因而可取 $12i+16j=B$。$B=48$ 时取 $(4,0)$，保持括号的首行不变。[终止层](../J2/Triple/Mother.lean)满足
$$
12(pH^3)f'-23f(pH^3)'=c_0H^8,\qquad c_0\ne0.
$$
$H^5Y(Y+\alpha)(\alpha-4Y)$ 的一个非零常倍数是解，同一简单根条件排除了任何非零齐次解。于是 $\deg f=23$。

[辅助式](../J2/Triple/Auxiliary.lean)保留了对另一方向 $(b,a)$ 的括号上界。由 [transport_bound](../J2/Local/Outer.lean) 将首式关系传给辅助式，$\gcd(12,23)=1$ 迫使第一分量的首行是线性式的十二次幂。每个整数斜率用一次平移，非整数斜率由[次高项整除](../J2/Local/Slide.lean)排除。最终两分量满足 $i+j\le12,16$，同时保留临界界。

## 3. 三次与四次表

[交换指标](../J2/Local/Turn.lean)取 $(i,j)\mapsto(i,E-i-j)$。对应 $Y^E P(X/Y,1/Y)$。变换后的源为 $-JX^{25}Y$。经 $Y\mapsto Y+W(X)$ 的四个可能平移，$\deg W\le3$，且 $W(0)\ne0$。此时 $i+4j\ge E$，可再取 $(i,j)\mapsto (i+4j-E,j)$。因为交换指标后 $i+5j\le15,20$，两分量总次数分别至多为 3 和 4。

[小表](../J2/Triple/Small.lean)将四次分量放在前面。归一化后
$$
[P,Q]=X^4Y+W(X),\quad [X^3]P=[X^2]Q=Y,\quad
[X^2Y^0]P=[XY^0]Q=\mu,\quad [X^2Y]P=0.
$$
取 $a=[XY^2]Q$，$b=[Y]Q$，$l=[Y^2]Q$，$e=[Y^3]Q\ne0$，$N=[X]P$。[矩形卷积](../J2/Coefficients/Plane.lean)把偏导和乘法降为有限和。[比较系数](../J2/Triple/Rows.lean)后，用到的四行为
$$
\begin{aligned}
5a^4-36a^2e+54e^2&=0,\\
l(5a^2-16e)&=0,\\
N(3e-a^2)+l(8b-7\mu a)&=0,\\
N(b-\mu a)&=W(0)\ne0.
\end{aligned}
$$
记第一行左侧为 $A$。直接展开
$$
(5a^2-20e)(5a^2-16e)-5A=50e^2,
\qquad -(5a^2-21e)(3e-a^2)-A=9e^2.
$$
故第二行给出 $l=0$，第三行给出 $N=0$，矛盾。这里用到的两个多项式恒等式同时处理正文 §2.1 的两个共轭根，无须在 Lean 中另建二次扩域。
