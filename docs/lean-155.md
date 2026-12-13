# 150 至 155 次的形式化

[主定理](../J2/Degree155.lean)从两个原多项式的常数非零 Jacobian 假设出发。[路径表与排除](../J2/OneFifty/End.lean)给出的唯一待处理次数对为 $(100,150)$。正母钟的轨道筛选在 $(M,B,u,v,D,c)=(40,10,5,1,10,4)$ 留下单个非零轨道重数列表 $[6,2]$。[同一列的两个投影](../J2/OneFifty/Input.lean)给出零点和另两个中心，重数分别为 $2,6,2$。

## 轻中心的通则

对局部方程 $\operatorname{localJac}_{E,F}(P,Q)=JX^{E+F-c}$，设 $\operatorname{ord}_0 P(0,Y)=k$ 且 $ck<E$。[轻中心定理](../J2/GD/Light.lean)证明，若以下有限测试无解，则逐次整剪切后可把 $P$ 的每项 $X^iY^j$ 限制到 $ki+Ej\ge Ek$。

测试寻找互素正数 $a,b$ 和 $0<n<k$，满足
$$b\le k,\quad bc<a,\quad ak<bE,\quad
(bn\le k\ \lor\ n\equiv k\bmod b),\quad bE-ak\mid(a-bc)n.$$
若首次真正分裂早于 $E/k$，在 $a<bc$ 用正母钟的次数比较迫使时钟为一次式，故所有根重合。在 $a>bc$ 用负母钟的整数极点条件和根轨道长度得到上述测试。

在两种钟之间的 $a=bc$，换元后的面积指数为零。[散度恒等式](../J2/GD/Flux/Transport.lean)使
$$W(Y)=[X^{E+F}]\,P(FQ-XQ_X)$$
满足 $W'=-J$。当面积指数严格为负时，$W'=0$。在任一根处作分歧代换，$W(0)$ 乘上分母 $b$。[对根重数与外部次数的双重归纳](../J2/GD/Flux/Zero.lean)证明 $W$ 在 $P(0,Y)$ 的每个根处为零。因而零指数下也只有一个不同的根。这里 $E=20,c=4,k=4$，两个轻中心都能走到斜率 5。

## 临界留数和有限开方

[重中心](../J2/OneFifty/Heavy.lean)在斜率 $1/2$ 真分裂，两个共轭子中心都走到 $9/2$。将 $Q^3$ 除以 $P$ 取余 $W$，考察 $[X^{71}Y^{19}]W$。[有限精度留数](../J2/OneFifty/Residue.lean)排除轻中心的贡献，并把重中心的系数转成子分支第 99 阶的两倍。若这个数为零，则[终角](../J2/OneFifty/Terminal.lean)的六次、九次首式 $A,B$ 满足 $[Y^5](B^3\bmod A)=0$。由 $2AB'-3A'B$ 为非零常数和奇偶性，[系数比较](../J2/OneFifty/Parameters.lean)给出首一化后的参数 $p\ne0$，而[整系数除法恒等式](../J2/OneFifty/Cube.lean)给出 $[Y^5]((32B)^3\bmod 4A)=-6804p^{11}$。

[任意幂的等号下降](../J2/Residue/PowerEquality.lean)把上述非零留数变成有限开方的次数限制。取首一 $S$ 使 $\deg_Y(P-S^2)<10$，写 $P-S^2=X^qT$，$f=T(0,Y)\ne0$。[开方与逆剪切](../J2/Approx/Root.lean)和[最后一行](../J2/Approx/Nonzero.lean)给出
$$0<q<20,\qquad \deg f<10,\qquad q+\deg f\le20.$$
若误差被 $X^{20}$ 整除，则它在下降后的坐标里只能是常数乘 $X^{20}$。逆剪切保留这一项，因而 $S$ 整除非零常数乘 $X^{46}$，与首一及次数矛盾。

[首误差行的局部估计](../J2/Approx/Weight.lean)只使用有限多项式。若 $P$ 在某个中心有阶 $2m$，一直走到斜率 $a/b$，则 $S$ 至少能走到 $\min(a/b,q/m)$。更早的首边会使其首式的平方与纯单项式之差次数小于 $m$，从平方差分解立即矛盾。因此 $f$ 在该点的阶数 $d$ 满足 $d\ge m$ 或 $bq+ad\ge2ma$。三个中心的阶数之和不超过 $\deg f$，这先给 $q\ge4$。

[分歧换元](../J2/Approx/Zoom.lean)把重中心处的误差传给两个子中心。若新误差首行为 $X^uL(Y)$，原重中心处 $f$ 的阶为 $d$，则
$$2q+\deg L\le u+12\le 2q+d.$$
对两子中心再用 $m=3,a=9,b=2$ 的估计，[整数不等式](../J2/OneFifty/Endgame.lean)已经无解。整个证明无需 Puiseux 级数、解析范数估计或外部代数系统。

[独立题面](../Checks/Degree155.lean)和[公理审计](../Checks/Axioms.lean)覆盖此区间。
