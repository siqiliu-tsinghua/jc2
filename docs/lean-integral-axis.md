# 四重、五重整轴角的共同证明

对应正文 §3.3 和 §3.46 中的两条路径。Lean 保留局部换元、角方程与模素数消元，把两条路径归入同一个三阶变分。下文的 $p$ 表示覆盖次数，剩余特征记作 $\ell$。

| 次数对 | $(p,k)$ | 局部模型 | $\ell$ | 排除定理 |
| --- | --- | --- | --- | --- |
| $(195,260)$ | $(3,4)$ | [four](../J2/IntegralAxis/Model.lean) | 53 | [no_four](../J2/IntegralAxis/Four.lean) |
| $(198,264)$ | $(2,5)$ | [five](../J2/IntegralAxis/Model.lean) | 61 | [no_five](../J2/IntegralAxis/Five.lean) |

[图表代入公式 `IntegralAxis.chart_at_power`](../J2/IntegralAxis/Power.lean)允许任意分歧次数 $d$。[378 次四旋五重根](../J2/Axis378/Weight.lean)和 [380 次两旋八重根](../J2/Octuple380/Quadratic.lean)均取 $d=3$，覆盖次数分别为 $4,2$。后者的三行方程见[分支笔记](lean-octuple380.md)。

## 从穿越列到三阶变分

两条路径都有 $m=pk+1$。[保留格点与下边界](../J2/IntegralAxis/Lower.lean)，[反转压缩](../J2/IntegralAxis/Chart.lean)后把各共轭点的平移写入同一个[次数为 $p$ 的多项式](../J2/IntegralAxis/Bend.lean) $R$。设新坐标为 $x,v$，得到
\[
 P=x^3 A+x^2 F+x H+M,\qquad
 Q=x^4 B+x^3 G+x^2 I+xN+Q_0,\qquad
 [P,Q]=J(v+R(x))^{k-2},\quad J\ne0 .
\]
这里 $\deg_v A=3k,\ \deg_v B=4k$，其余各行都严格低于各自的首行次数。再由[下边界](../J2/IntegralAxis/Width.lean)控制 $x$ 方向的逐次偏导，[消掉三次式的二次项](../J2/IntegralAxis/Center.lean)得
\[
 \deg(3AH-F^2)\le4k,\qquad
 \deg(27A^2M-9AFH+2F^3)\le6k .
\]

记 $[U,V]_{i,h}=iUV'-hU'V$。首行满足 $[A,B]_{3,4}=j\ne0$。后续两次用到同一个[线性方程](../J2/IntegralAxis/Cramer.lean)。若
\[
 [U,B]_{3-n,4}+[A,V]_{3,4-n}=jT,\quad
 W=(3AV-4UB)/j,\quad m'=7-n ,
\]
则 $m'U=3AT-[A,W]_{3,m'}$，对 $V$ 也有相应公式。由 GD 首项次数比较，$W$ 中只有次数 $m'k$ 可能逃过次数界。

* $n=1$ 时 $T$ 是常数。除去 $A^2$ 的常数倍后，$W$ 至多一次。对 $Q$ 减去 $P$ 的合适倍数，得到 $F=L_3 A,\ G=L_4 B$，其中 $L_i U=(sv+u)U'-iksU$。
* [对括号逐行求导](../J2/IntegralAxis/Transport.lean)，第三行的混合项相消。令
  \[
  M_*=3M-3L_1H+L_1L_2L_3 A,\qquad
  N_*=3N-3L_2I+L_2L_3L_4 B .
  \]
  这对多项式满足 $n=3$ 的线性方程，$T$ 至多一次。此时除去 $B$ 的常数倍后，$W$ 至多二次。

将 $A,B$ 化为首一并令 $[v^{3k-1}]A=0$。[比较首两项](../J2/IntegralAxis/Leading.lean)得到
\[
 M_*=(av^2+bv+c)A'-3k(av+b)A+\text{常数}.
\]
$a,s,u$ 不全为零。四重情形用源项的一次系数，五重情形还要由[下方各行](../J2/IntegralAxis/Degree.lean)排除 $F=0$。

## 反转与良约化

设 $t=1/v,\ D=t\,d/dt,\ f=t^{3k}A(1/t),\ g=t^{4k}B(1/t)$。首行给出 $\theta_{4,3}(f,g)=jt^{7k-1}$。由 [GD 截断根](../J2/IntegralAxis/Root.lean)得到
\[
 \phi_0=1,\quad \phi_1=0,\qquad
 f\equiv\phi^3,\quad g\equiv\phi^4\pmod {t^{7k-1}},\quad f^4\ne g^3.
\]
记 $S_i h=s(ih-Dh)+tu(kh-Dh)$。按 $3k$ 次反转前三个低行，令 $U=S_0\phi$。两个消项次数界使 $F,H,M$ 的反转分别与 $3\phi^2U,3\phi U^2,U^3$ 在所需阶数内一致。$H$ 的第 $2k$ 项可能有误差，恰好被 $S_{2k}$ 中的 $2k-D$ 消掉。[合并三阶变分](../J2/IntegralAxis/Cube.lean)并[约去 $3\phi^2$](../J2/IntegralAxis/Equation.lean)，得到
\[
 t S_{2k}S_kS_0\phi+(a+tb)D\phi-ct^2(k\phi-D\phi)
 \equiv0\pmod{t^{2k+2}}.
\]

取 $\ell>12k$。先对 $f,g$ 和良约化的辅助多项式 $e$ 同时缩放。关键是[约化后仍有 $f^4\ne g^3$](../J2/IntegralAxis/Survival.lean)。若相等且 $\deg f+\deg g<7k-1$，刚性迫使三者全为 1，与归一化矛盾。另一种情形迫使 $f,g$ 都达到次数上界。逐根比较给出 $f^3\mid ge$，且在 $f$ 的每个根上都是严格的重数不等式。商的次数至多为 1，却因三者的一次系数全为零而只能是常数。

[由 $g/f$ 恢复整系数截断根](../J2/IntegralAxis/Reduce.lean)。换 $t$ 为 $rt$ 时，参数变为 $(s,ru,a/r,b,rc)$。再按权重 $(1,1,3,3,3)$ 归一，得到[约化的三阶等式](../J2/IntegralAxis/Specialize.lean)，五个参数不全为零。剩余域允许扩大。

## 从根系数到证书

[缺项引理](../J2/IntegralAxis/Gap.lean)保证存在 $k<i<2k$ 使 $\phi_i\ne0$。若这段全为零，令 $\psi$ 为 $\phi$ 到 $k$ 次的截断，$T=t^{2k}$。则
\[
 f=\psi^3+TR,\qquad 3g=3\psi^4+4\psi TR+T^2w,\qquad
 \deg R\le k,\quad w\text{ 为常数}.
\]
在 $27f^4-(3g)^3$ 中比较 $T^2$ 起的系数，会迫使 $R=w=0$，违背非完全幂条件。

取最小的 $i$。[三阶递推](../J2/IntegralAxis/Step.lean)给出两类[标准形](../J2/IntegralAxis/Cases.lean)。

* $a\ne0$ 时 $i=k+1$，可取 $a=-3/7$，$s=0$ 或 $1$。设 $r=\phi_{k+1}$。将 $f$ 的第 $2k+2$ 至 $3k$ 项写成 $\psi^3$ 的相应系数加上 $r$ 的任意倍数。递推出 $g$ 的高项后，证书逐项验证所用的缺项能除以 $2r^2/9$，再用所得商的多项式组合给出 $r^{k+1}=0$。
* $a=0$ 时可取 $s=1$，且 $b=(k-i)(2k-i)$。所有对角系数为零的位置都作为自由变量保留，同时保留该处的相容条件。由这些条件和 $g$ 的缺项，证书给出下表的消失幂。

| $k$ | $b$ | 逐项验证为零的幂 |
| --- | --- | --- |
| 4 | $-3$ | $\phi_5^7,\ \phi_7^5$ |
| 4 | $-4$ | $\phi_6^7$ |
| 5 | $-4$ | $\phi_6^8,\ \phi_9^5$ |
| 5 | $-6$ | $\phi_7^7,\ \phi_8^6$ |

[生成器](../tools/certificates/integral_axis.py)用有限域线性代数寻找多项式组合。Lean 从[根递推](../J2/IntegralAxis/Test/Recovery.lean)、[三次幂](../J2/IntegralAxis/Test/Left.lean)、[GD 四次幂递推](../J2/IntegralAxis/Test/Right.lean)到[最终组合](../J2/IntegralAxis/Test/Finish.lean)逐步核验。[系数打包](../J2/Check/Lanes/Cell.lean)同时检查次数和进位界。所有表都用 `decide +kernel` 检验，构建不依赖生成器或外部求解器。
