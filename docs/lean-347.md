# 从 344 次到 347 次

[Degree347](../J2/Degree347.lean) 以最小反例的次数下界 345 为起点。
[角点枚举](../J2/ThreeFortyNine/Cases.lean)和[路径表](../J2/ThreeFortyNine/Table.lean)
在 345 至 349 次留出七条路径。[路径恢复](../J2/Path/Survivor.lean)
同时保留两分量的确切次数，所以排除下表中 345 次的六条路径后，
[唯一剩余次数对](../J2/ThreeFortyNine/Remaining.lean)是 $(232,348)$。
在 348 次，七重根经归一化后有[两处或三处](../J2/Seven348/Input.lean)。两种情形的排除见 [359 次导读](lean-359.md)。

| 比例 | 横向质量 | 路径标记的重数 | 345 次的排除方法 |
|---|---|---|---|
| 3∶5 | 51 + 18 | 7 | [两处七重根](../J2/Seven345/Pair.lean)的第八项约束同一个四次式。消元时保留五次单位根。 |
| 4∶5 | 51 + 18 | 14 | [十四重角](../J2/Fourteen345/End.lean)的第三项非零，给出横向次数界，再对同一矩表使用递推。 |
| 2∶3 | 80 + 35 | 11 | [两个共轭十一重根](../J2/ThreeFortyNine/Eleven.lean)处的第十六项都为零，与模 23 检验矛盾。 |
| 2∶3 | 92 + 23 | 15 | [十五重角](../J2/ThreeFortyNine/Fifteen.lean)在斜率 $3/2$ 读出已核验的十五重检验所需的各行。 |
| 2∶3 | 95 + 20 | 2 或 3 | [共同入口](../J2/Twenty345/Input.lean)将两条路径归到同一个二十次多项式。下文详述。 |

## 五个三重根

取首一二十次式 $f$。在局部坐标下，$P,Q$ 的纵向次数为 $40,60$，
$x=0$ 时分别为 $f^2,f^3$。令 $M(G)$ 为 $GQ$ 除以 $P$ 所得余式的
$y^{39}$ 系数。行列式 $H_n$ 取自矩阵 $(M(y^{i+j}))_{0\le i,j<n}$。

[带符号节点](../J2/Twenty345/Column.lean)共十六个，权重是 $4m-5$，
$m=3,2,1,0$ 分别代表三重根、二重根、单根和补入的节点。
把这些节点的首一乘积写为 $F,D,L,G$。对[次数和相位](../J2/Twenty345/Shapes.lean)
应用特征 5 的约化和[分块核验](../J2/Twenty345/Verify.lean)，
只剩次数 $5,0,5,6$。于是 $f=F^3L$。

[十阶主子式](../J2/Twenty345/Minor.lean)中，五个三重根各占两行，首项阶数为 $15\cdot5=75$。反向给出的次数上界为 $5\cdot10+10^2/4=75$，故 $H_{10}$ 是 $x^{75}$ 的非零常数倍。相邻的[七至九阶主子式](../J2/Twenty345/Gap.lean)满足 $H_7=H_8=H_9=0$。

[两组局部权重](../J2/Twenty345/Spot.lean)给出[两个一次因子](../J2/Twenty345/Link.lean)
$A,U$。在 $F$ 的每个根上，$A^5U$ 和 $A^3U^2$ 分别是 $G,L$ 的固定非零倍数。

[第一变分](../J2/Twenty345/Variation/End.lean)借助特征 7 的六个条件排除
非平移的项。做一次共同平移后，$[x]P=0$。所有 $M(G)$ 都能被
$M(y^3)=\xi x^6$ 整除，$\xi\ne0$。
[归一化](../J2/Twenty345/Balance/Mean.lean)后记为 $\mu(G)=M(G)/M(y^3)$。

## 从外侧读矩

$H_6$ 是 $x^{39}$ 的非零常数倍。反向第一次真分裂后，两个分支各有
二十份，行列式在两边各取三行。因 $3$ 与 $20$ 互素，
[分配整除性](../J2/Twenty345/Reverse/Spring.lean)使每一侧都能
[保持到第五步](../J2/Twenty345/Reverse/Branch.lean)。
在 $x=\tau^{-2},\,Y=\tau^3 y$ 的坐标下，一处中心是
$d+b_1\tau+e\tau^2+s\tau^3+g\tau^4$，其中 $d\ne0$。
另一处由 $(\tau,Y)\mapsto(-\tau,-Y)$ 得到。在任一中心加上
$\tau^5 W$ 后，$\tau^{120}P$ 都可被 $\tau^{100}$ 整除。

取 $Z=y-b_1 x-s$ 以及

$$
D_t=d^2x^3+2de x^2+(e^2+2dg)x+t,\qquad V=Z^2-D_t.
$$

这里 $D_t$ 与上文二重根的乘积无关。$\tau^6 V$ 在两处均至少消失五阶。
由[末端分子的整除性](../J2/Twenty345/Reverse/Tip.lean)和
[反向换算](../J2/Twenty345/Reverse/Small.lean)，当 $j+2k\le39$ 时，

$$
[x^i]\mu(Z^jV^k)\ne0\quad\Longrightarrow\quad 2i+4\le 3j+k .
$$

因此 $\mu(V^k)=0$ 对 $0\le k\le3$ 成立，且 $\mu(ZV)=1$。
[第四、五次矩](../J2/Twenty345/Balance/Center.lean)给出 $b_1=0$，
并允许选 $t$ 使 $\mu(ZV^2)=0$。记 $b=\mu(ZV^3),p=\mu(V^4),q=\mu(ZV^4)$，
这三个量都是常数。$V^2-b$ 与 $1,Z,Z^2,Z^3$ 正交。若 $p=0$，
它还与 $Z^4$ 正交，常数行就得被五次式 $F$ 整除，次数不够。取 $u=q/p$，则

$$
R=(Z-u)(V^2-b)-p
$$

与 $1,Z,\ldots,Z^4$ 正交。由[五点插值](../J2/Twenty345/Balance/Nodes.lean)，
$R$ 的常数行就是 $F$。

## 两个一次因子和最后两项

$R-F$ 至少含 $x^2$，且纵向次数至多为 3。
故在 $\mu(R^2),\mu(ZR^2)$ 中用 $F$ 换去 $R$，
[交叉项为零](../J2/Twenty345/Balance/Replace.lean)，余下误差可被 $x^4$ 整除。
[比较两处读数](../J2/Twenty345/Balance/Samples.lean)后，$e=g=0$，
两个三次项依次为 $d^2p,-d^2q$。插值给出 $A,U$ 的根恰为 $s+u,s-u$。

[整数恒等式](../J2/Twenty345/Symmetry/Force.lean)将带符号微分方程的
非常数项组合成非零整数倍的常数项乘 $u^4$，从而 $u=0$。
[剩余系数](../J2/Twenty345/Symmetry/Apply.lean)迫使
$F=Z^5+c,\ L=Z^5+\alpha c,\ G=Z(Z^5+\gamma c)$，其中 $c\ne0$。
母方程给 $6\alpha^2-14\alpha+14=0$。
[外侧第 0 和 15 行](../J2/Twenty345/Exterior/Rows.lean)确定
$x^3 Z^{38},x^3 Z^{33}$ 两项。将其与[第三行原函数](../J2/Twenty345/ThirdRow/End.lean)
比较得到 $6\alpha^2-14\alpha+9=0$，两式相减即矛盾。

[七重根消元](../tools/certificates/generate345_pair.py)、
[节点分块](../tools/certificates/generate345_triple.py)、
[第一变分](../tools/certificates/generate345_variation.py)和
[对称性](../tools/certificates/generate345_symmetry.py)的生成程序只用于寻找和重建证书。
[独立题面](../Checks/Degree347.lean)与[公理清单](../Checks/Axioms.lean)
均通过 Lean 检查。
