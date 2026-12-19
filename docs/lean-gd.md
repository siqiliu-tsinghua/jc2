# 通用 Gelfand–Dickey 判据的形式化

本文跟踪[正文](jc2d_1_404.md)中能跨次数使用的定理。历次主定理见[项目首页](../README.md)。[交接页](lean-handoff.md)列出正在处理的路径和已得到的局部结论。用通则筛掉一个反向首标只排除相应的分配。证明某个次数对不存在仍须覆盖它的全部正向候选、水平行、反标和允许的后继。

## 正母钟与分数幂

[正部](../J2/GD/Positive/Part.lean)在有限多项式环中构造。设 $m,n>0$，$f$ 次数为 $d>0$，$md=nD$。用 $R(f)=Xf'$ 和

$$\theta_{m,n}(f,G)=mR(f)G-nfR(G)$$

逐次消去高项，得到唯一的首一 $G$，使 $\deg G=D$ 且 $\deg\theta_{m,n}(f,G)<d$。在 $f$ 首一时，这[等价于](../J2/GD/Positive/Power.lean) $G^n-f^m$ 在次数 $\ge(n-1)D$ 处的系数全零，故 $G=(f^{m/n})_+$。

[式（240）](../J2/GD/Positive/Clock.lean)中采用 $mSf'-nfS'=cf$，$c\ne0$ 的约定。当 $md=n$ 时无解。若 $f$ 次高项为零且 $D>1$，所有解均形如 $S=aX+bG$，其中 $a(md-n)=c$。比例条件直接保留 $b$，可以处理左向量为零的情形。[根判据](../J2/GD/Positive/Roots.lean)证明只需逐个不同根检验 $S$ 为零。

若 $f=X^e L(X^p)$，$p>1$，$L(0)\ne0$ 且 $\deg L>0$，则有以下结论。

- [式（241）](../J2/GD/Positive/Orbit.lean)给出 $D=1+pj$，$j>0$，正部 $G=X\kappa(X^p)$，$\kappa$ 首一且次数为 $j$。证明直接对非零系数的剩余类归纳。
- [式（242）](../J2/GD/Positive/Positions.lean)证明可解当且仅当 $\kappa$ 除以 $\operatorname{rad}L$ 的余式为非零常数。特别地，非零轨道数 $u\le j$。对于[单一非零轨道](../J2/GD/Positive/Single.lean) $L=(T-b)^r$，式（241）与 $n\nmid mr$ 合起来充要。
- [式（243）](../J2/GD/Jet/Moments.lean)适用于 $u=j$，将 $L$ 首一化后，可解当且仅当 $\kappa(0)\ne(\operatorname{rad}L)(0)$ 且 $\sum_i(mr_i-n)b_i^h=0$ 对所有 $1\le h<j$ 成立。这里 $b_i$ 为不同根，$r_i$ 为实际重数。若[全部等重](../J2/GD/Jet/Equal.lean)，必有 $\operatorname{rad}L=T^j-b$，$b\ne0$。

[有限截断](../J2/GD/Jet/Basic.lean)用 $F(0)=G(0)=1$ 及 $X^q\mid G^n-F^m$ 定义。任何 $q$ 上存在解，且模 $X^q$ 唯一。[等价微分式](../J2/GD/Jet/Theta.lean)给出三角递推

$$niG_i=\sum_{h=1}^i\big((m+n)h-ni\big) F_hG_{i-h}\qquad (0<i<q).$$

[对数导数](../J2/GD/Jet/Log.lean)由有限几何和与多项式乘积给出，式（243）的证明无需另建形式 Laurent 级数域。

## 负母钟与反向首边

令 $m,n>0$，$μ=m/n$。[负母钟](../J2/GD/Negative.lean)用清分母恒等式定义 $nR'+m(f'/f)R=c$，其中 $R=N/D$。从原雅可比等式到这里有两个入口。

- [Keller.negative](../J2/GD/Face.lean) 用于 $w_0>0,w_0+w_1<0$ 且首权为正的面。
- [Layer.negative](../J2/GD/Local.lean) 用于局部平移和有限 Laurent 前缀后的层，允许带号的外部次数。

在[有限极点](../J2/GD/Orders.lean)清掉公因子后，若 $D$ 在 $z$ 的阶是 $j>0$，则 $m\operatorname{ord}_z f=nj$。因此 $D^n\mid f^m$。将 $f^m=J^nB$ [拆开](../J2/GD/Decompose.lean)，使 $B$ 的每个重数小于 $n$。代入 $L=JR$ 就得到[多项式等价式](../J2/GD/Polynomial.lean)

$$nBL'+B'L=cBJ.$$

取 $Q=\operatorname{rad}B$，$BT=B'Q$。[式（245）](../J2/GD/Radical.lean)的未知量为 $W=L/Q$。方程是 $n(QW'+Q'W)+TW=cJ$。当 $B$ 非常数时，[长除](../J2/GD/Division.lean)每步严格降次，余式次数小于 $\deg Q-1$，余式为零当且仅当有解。这里的等价是有理解与多项式解之间的等价。

[极点与零点字符](../J2/GD/Integer.lean)给出（246）的必要方向，并适用于多轨道。[计数](../J2/GD/Count.lean)得到（247）。从[长边](../J2/Opposite/Start.lean)平移到唯一根后，[斜率](../J2/Opposite/Slope.lean)必有 $k>p$。设 $A,B$ 是顶点除以次数比 $r$ 后的坐标，[反向首权](../J2/Opposite/Bound.lean)满足

$$p\le w=pA-kB<A-B.$$

[矩形界](../J2/Opposite/Rectangle.lean)给出 $B+2d\le A$ 及 $A/d+B\le A+1$，其中 $d=\gcd(A,B)$。最小反例的轴截距是 $r$ 的正整数倍，故这里可直接用 $p\le w$。

[步长传递](../J2/Transfer/Rotate.lean)先转到 $(1,-1)$ 再转向反向面，适用于原正边与反边行列式非正的情况。[反向根重数](../J2/Opposite/Step.lean)也满足 $D\mid c_0 j$，其中 $D,c_0$ 是原正边的参数。将 [非零轨道](../J2/Opposite/Orbits.lean) 写成 $f=X^eL(X^p)$ 后，[计数](../J2/Opposite/Count.lean)每个代表算 $p$ 次。重数允许相同。

[MinBad.gd_candidate](../J2/Opposite/Sieve.lean) 证明最小反例的真实分配一定落在这些整数组合中。它给出同一多项式对的正、反两面和实际代表多项式。这一层只用（246）的整除必要条件与（247）的个数界。[全路径筛选](lean-paths.md)进一步处理约分分母、中间边、水平行、角点、轨道分拆及真分裂的递归。式（245）的一般多位置余式尚待逐类利用。

## 核验与试跑

`lake env lean Checks/GD.lean` 用内核检查几张小表。以下是 `lake env lean Checks/ReverseStats.lean` 的探索性输出，便于检验筛选层的相对作用。各列的基数与正文 §4.1 的配置口径有别。这里按穿越参数及所选重数计候选，以候选和允许的水平高度计矩形，以矩形和反向分配计首标。

|较大次数|原候选|矩形界后候选|矩形|首标|整除后|计数后|有保留标候选|
|---|---:|---:|---:|---:|---:|---:|---:|
|1–139|17|17|18|94|63|49|17|
|140–150|15|15|15|100|57|39|15|
|151–200|88|85|94|1316|741|514|85|
|201–250|209|201|243|5793|2940|1888|201|
|251–300|536|513|699|27104|13180|8099|513|
|301–350|809|780|1147|71558|33883|20521|780|
|351–400|1592|1517|2454|218745|98803|56199|1517|
|401–404|0|0|0|0|0|0|0|

例如 151–200 次中三个候选全部在矩形界处退出，见 `Branch.excluded_rectangles`。后面的负母钟减少每个候选所需处理的首标。整张统计表没有作为证明输入。

## 同时检验两端

[穿越边和局部真分裂](../J2/GD/Positive/Face.lean)直接从多项式对推出位置证据。穿越边取 $f$ 为 $H(X,1)$ 的首一化，$p=u$，$j=(M-B)/D$。真分裂的分母 $b>1$ 时取 $p=b$，$j=(ck-D)/d$。每一端都得到实际的 $L,\kappa$、余式等式以及饱和时的矩方程。

[正向分配](../J2/GD/Positive/Labels.lean)预留一个已知重数 $k$，只枚举余下的整数分拆，长度由（242）控制。零根阶 $e$ 须满足 $ce<D$，非零代表重数 $i$ 须满足 $ci\ne D$。每个 $ci>D$ 的代表都能重新选为穿越边的中心。把全部代表重数与 $M$ 或 $B$ 取最大公因数，若其中之一与 $D$ 互素，[相应投影的刚性](../J2/GD/Positive/Rigid.lean)迫使该代表直接终止，否则再检验格点递归。

[MinBad.support_candidate](../J2/GD/Sieve.lean)把原最小反例归到下面的两端共同候选，记录两边的实际多项式、重数和相应的表项。整数筛选使用（242）的轨道数上界，尚未穷解所有位置方程。以下为 `lake env lean Checks/PositiveStats.lean` 的试跑结果。最后一列只按具有正向分配的候选重算反向首标，同一候选有多种正向分配时没有重复计算反向首标。

|较大次数|反向筛选后候选|两端筛选后候选|其中正向分配唯一|正向分配总数|反向首标|
|---|---:|---:|---:|---:|---:|
|1–139|17|17|15|19|49|
|140–150|15|13|12|14|36|
|151–200|85|76|64|110|459|
|201–250|201|153|123|208|1395|
|251–300|513|343|255|554|5507|
|301–350|780|491|350|844|12402|
|351–400|1517|898|597|1598|29584|
|401–404|0|0|0|0|0|

[独立内核检查](../Checks/GD.lean)包含两支 140 次候选的唯一分配和两个 144 次候选的空分配。`Branch.excluded_supports` 直接证明了后两种实际分支不可能出现。

## 有限迹

[首一余数](../J2/Trace/Residue.lean)给出 $[Y^{-1}]U/P$。在幂基 $1,Y,\ldots,Y^{m-1}$ 上，[乘法矩阵](../J2/Trace/Matrix.lean)确实保持乘法，且它的 $j$ 次幂的迹等于 $[Y^{-1}]Q^jP_Y/P$。证明比较相邻两列的对角元再求和，允许重根。

[微分](../J2/Trace/Derivative.lean)把分母变成 $P^2$，用有限长除消去 $Y$ 全导数。[任意阶矩](../J2/Trace/Moment.lean)和[标量纤维](../J2/Trace/Fiber.lean)分别处理常雅可比及局部单项式源。若 $[P,Q]=J$，则

$$\partial_X\operatorname{Tr}_{P-U}(Q^j)=-jJ[Y^{-1}]\frac{Q^{j-1}}{P-U}.$$

局部式中令 $P_U=P-U X^E$。若 $\operatorname{localJac}_{E,F}(P,Q)=JX^n$，则

$$(X\partial_X-jF)\operatorname{Tr}_{P_U}(Q^j)=jJX^n[Y^{-1}]\frac{Q^{j-1}}{P_U}.$$

因此低于 $n$ 的系数除可能的 $jF$ 外全零。在 $i+n=jF$ 处，右端留数的 $X^i$ 系数为零，条件是 $j>0$ 且 $J\ne0$。

## 零面积指数与轻中心

[零指数定理](../J2/GD/Flux/Zero.lean)用散度系数和局部下降证明，面积指数为零、常数源非零时，正次首列只有一个不同的根。[轻中心定理](../J2/GD/Light.lean)综合正钟、零指数和负钟的整数极点筛选，给出何时只需整剪切即可到达零外部次数。其首次使用和具体数字见 [150 次](lean-155.md)。
