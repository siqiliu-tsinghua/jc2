# 264 至 269 次证明导读

[主定理](../J2/Degree269.lean)和[外部检查](../Checks/Degree269.lean)把次数界提高到 269。这个区间有[八个候选角](../J2/TwoSixty/Cases.lean)，[全路径筛选](../J2/TwoSixty/Table.lean)后只剩两个次数对，较大次数都是 264。

* [$(198,264)$](../J2/TwoSixty/Third.lean) 与 $(195,260)$ 共用[整轴角的三阶变分](lean-integral-axis.md)。这里有两个共轭五重根，剩余特征取 61。
* [$(176,264)$](../J2/TwoSixty/Fourth.lean) 对应正文 §3.10 的 264-176-003。以下说明怎样将正文的 63 维乘法表和公导条件合并成一个不等式。证明只用到两端的上界，省去了精确算出公导次数 18 和验证 $T^{-30}$ 非零的步骤。

## 同一个结式的两端

在反向面选定的平移下取 $x=X,\ v=X^2Y$。[正端](../J2/SevenOrbit/Orbit.lean)将原分量分别乘以 $x^{16},x^{24}$ 和非零标量，得到 $P,Q$。第一分量关于 $v$ 首一，次数为 64。两式满足

\[
 (16P-xP_x)Q_v-P_v(24Q-xQ_x)=Jx^{39},\qquad J\ne0.
\]

取[赋值扩张](../J2/Pivot/Place.lean)中的无穷小元 $e$，记其乘性赋值为 $r<1$。写 $C(x)$ 为在 $P_v(x,v)$ 的全部 63 个根上 $Q_v$ 的赋值乘积，重根重复计数。[结式](../J2/Pivot/Resultant.lean) $F=\operatorname{Res}_v(P_v,16P-xP_x)$ 的首项因子来自非零常数，故 $\nu(F(x)) C(x)=\nu(x)^{39\cdot63}$。

对同一个非零多项式 $F$ 比较零点阶与次数，得到[两端不等式](../J2/Pivot/Product.lean)。若 $r^a\le C(e^i)$ 且 $r^b\le C(e^{-j})r^c$，则 $ci\le aj+bi$。计算局部上界时，[根的提升与分组](../J2/Pivot/Blocks.lean)保留重数，[两组根之间的乘积](../J2/Pivot/Lower.lean)由局部雅可比的阶和首行公导的次数控制。

## 正端的 63 个临界根

令 $x=e^8$。首行是 $f^2,f^3$，其中 $f=v^4(v-z)^{28}$，且 $z\ne0$。在 $z$ 处的斜率 $1/4$ 将 28 重根分成四个共轭七重根，随后都在斜率 $1/2$ 终止。[正端估计](../J2/SevenOrbit/Positive.lean)给出下表。

|位置|临界根数|阶数上界|
|---|---:|---:|
|零点|7|$7\cdot22\cdot8=1232$|
|$z$|55|$55\cdot166+3\cdot34+4\cdot13\cdot20=10272$|
|其余|1|$39\cdot8=312$|

总计 $a=11816$。这一步使用同一分量的全部临界根。

## 反端的公共导数

在 $x=e^{-2}$ 处取 $A=e^{64}P(e^{-2},v/e)$ 和 $B=e^{96}Q(e^{-2},v/e)$。[轴条件](../J2/SevenOrbit/Model.lean)只留下两个共轭十六重根 $\pm w$，在 $A,B$ 上分别为 32 和 48 重。[负指数 GD 检验](../J2/SevenOrbit/Width.lean)排除斜率 1 以前的分裂。对每个中心用 $v=\pm w+eW$ 并分别除以 $e^{32},e^{48}$，得到雅可比等于非零常数乘 $e$ 的[终端多项式对](../J2/SevenOrbit/Terminal.lean)，首行记作 $p,q$。

1. 在正端同时读水平首行和斜率 $1/4$ 的首行。由 56 重和 14 重两处的根阶等式与相邻面的次数界，得到[八阶周期](../J2/SevenOrbit/Period.lean)。对 $Q^2-P^3$ 依次减去 $x^8PQ,x^{16}P^2,x^{24}Q$ 的常数倍，再[配方](../J2/SevenOrbit/Cusp.lean)，得到
   \[
   x^{32}\mid (Q-tx^8P-ux^{24})^2-(P+\ell x^{16})^3 .
   \]
2. [反转](../J2/SevenOrbit/Reverse.lean)后该差式的总次数至多 128，两中心处的最低总次数都至少 96。因此其首个非零 $e^k$ 行满足 $2(96-k)\le128-k$，即 $k\ge64$。[在两个中心分别移入](../J2/SevenOrbit/TwoCenters.lean)得 $\deg(y^2-s^3)\le32$，其中 $s=p+\ell,\ y=q-tp-u$。
3. 记 $R=y^2-s^3,\ d=2sy'-3ys'$。由 $yd=sR'-3s'R$ 知若 $d\ne0$，则 $\deg d\le15$。若 $d=0$ 则 $y=sT$ 且 $T^2$ 是 $s$ 的非零常数倍。[雅可比的前两行](../J2/SevenOrbit/Nonzero.lean)迫使 $T'$ 整除非零常数，与 $\deg T=16$ 矛盾。因此得到 $p',q'$ 的[非零多项式组合](../J2/SevenOrbit/Defect.lean)，次数至多 15。

每个中心的 31 个临界根合计至多 $47\cdot31+15=1472$ 阶。剩下一个至多 81 阶，故[反端](../J2/SevenOrbit/Negative.lean)有 $b=2\cdot1472+81=3025$。反转 $Q_v$ 给出的因子为 $c=95\cdot63=5985$。[代入两端不等式](../J2/SevenOrbit/Finish.lean)就会得到

\[
 47880=5985\cdot8\le11816\cdot2+3025\cdot8=47832,
\]

矛盾。
