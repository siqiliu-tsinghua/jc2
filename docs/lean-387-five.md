# 387 次第五条的五旋情形

本页记录消元推导。形式化进度以[交接页](lean-handoff.md)和实际通过构建的 Lean 模块为准。

## 两个次数界

沿用 [FiveQuadratic](../J2/ThreeEightyNine/FiveQuadratic.lean) 中的记号。令
\(m\) 为种子，\(V=\mathrm{numer}(1),W=\mathrm{numer}(2)\)，
\(F\) 为三个八重位置组成的首一三次式，\(V\) 恰为四次。
中心和五个外点的估计给出
\[
 B=m W-V^2,\quad\deg B\le2,\qquad
 R=D V-A m(X-b) F^2,\quad\deg R\le1,
\]
其中 \(D\) 为首一三次。第一个界来自五次权平方的八个零矩。第二个界来自改进权的七个零矩，见 [FiveCubic](../J2/ThreeEightyNine/FiveCubic.lean)。

## 位置与残数

记三点为 \(x_i\)，\(t_i=V(x_i)/F'(x_i)\)，\(h=13m^7/(48J)\)。
[EightScale](../J2/ThreeEightyNine/EightScale.lean) 和 [EightDerivative](../J2/ThreeEightyNine/EightDerivative.lean)
在每点给出 \(\lambda_i=\kappa_i-1\)，满足
\[
 \lambda_i^2-\lambda_i+1=0,\quad
 t_i^2 F'(x_i)=h(1-3\lambda_i),\qquad
 B(x_i)/F'(x_i)=h(3-2\lambda_i).
\]
这里使用了 \(\lambda(1-3\lambda)=3-2\lambda\)。
把 \(L'\) 从两个导数式中消掉，得到
\[
 6F'V(mW)'=(F''V+10F'V')mW .
\]
记 \(V/F=U+\sum_i t_i/(X-x_i)\)，其中 \(U\) 恰为一次。
记 \(\gamma_i=3-2\lambda_i\)。对 \(V,B\) 的分式展开各求一次导数代入上式，可得
\[
 U(x_i)=\sum_{j\ne i}
 \frac{t_i\,6\lambda_i(1-\gamma_j/\gamma_i)/(2-10\lambda_i)-t_j}{x_i-x_j}.
\]

总能将三个位置按 \(u,v,w\) 排列，使前两点的标签同为 \(\lambda\)。
令 \(\mu\) 为第三点的标签，\(r=t_u/t_w,\ s=t_v/t_w\)。则
\[
 c=r^2+s^2=(3\lambda-1)/(1-3\mu),\qquad
 (x_u,x_v,x_w)=x_w+d(-s^2,r^2,0)
\]
且 \(d,r,s,c\) 均非零。同标时 \(7c=-7\)，异标时 \(7c=8-3\lambda\)。
令 \(b_{ij}=42\lambda_i(1-\gamma_j/\gamma_i)/(2-10\lambda_i)\)，则同标时为零。
异标时 \(b_{uw}=6\lambda-6,\ b_{wu}=-6\lambda\)。

## 四行消元

令 \(q_i=-s^2,r^2,0\)，\(p_i=r,s,1\)，依次对应 \(u,v,w\)。
取 \(K=49cr^2s^2\) 并记 \(U_i=K d U(x_i)/t_w\)，则
\[
 U_u=(7-b_{uw} r)\,7cr^2+49sr^2s^2,\quad
 U_v=(b_{uw} s-7)\,7cs^2-49rr^2s^2,\quad
 U_w=(b_{wu}-7r)\,7cr^2-(b_{wu}-7s)\,7cs^2.
\]
一次性给出 \(cU_w-r^2U_u-s^2U_v=0,\ U_v\ne U_u\)。
令 \(H(X)=D(x_w+dX)\)，其首项为 \(d^3\ne0\)。
比较 \(R/F\) 的无穷远首项，及每点的常数项，得到
\[
 \sum_i p_i H(q_i)=0,\qquad
 U_i H(q_i)+K\Big(p_iH'(q_i)+
 \sum_{j\ne i}p_j\frac{H(q_i)-H(q_j)}{q_i-q_j}\Big)=0.
\]
后三行的差商用三次式展开即可消去分母。
在 Lean 的 [四行系统](../J2/Eightfold/FourRows.lean) 中把 \(K\) 和三项 \(U_i\) 同乘七，记 \(q=7c\)。令
\[
 Q=7(r^2+s^2)-q,\quad
 \delta=(r^2+s^2)U_w-r^2U_u-s^2U_v,\quad E=\lambda^2-\lambda+1.
\]
[生成器](../tools/certificates/generate387_five.py) 先把 \(r^2,\lambda^2\) 按 \(Q,E\) 归约，搜索四行共享的四个乘子，再补回 \(Q,\delta,E\) 的倍数。
[内核逐列核验](../J2/Eightfold/Elimination/Final.lean) 后，前三列为零，末列在异标时为非零整数，在同标时为非零整数乘 \(r+s+1\)。
利用 \(H\) 的首项非零排除异标。同标时 \(r+s=-1,\ r^2+s^2=-1\)，所以 \(rs=1\)，代回便有 \(U_v=U_u\)。
整个五旋分支由 [Three.no_orbit_five](../J2/ThreeEightyNine/FiveEnd.lean) 排除。
