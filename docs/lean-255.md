# 255 次证明导读

[公开定理](../J2/Degree255.lean)把最小反例的较大次数下界提高到 256。[独立检查](../Checks/Degree255.lean)只用两个偏导的行列式、次数界和域假设。[余表](../J2/TwoFiftyFive/Table.lean)中五条路径的次数对都是 $(170,255)$。

| 序号 | $(M,B,u,v,D,c,k)$ | 证明入口 |
| --- | --- | --- |
| 1 | $(60,25,5,2,5,3,9)$ | [九重角的四个矩](../J2/TwoFiftyFive/NineEnd.lean) |
| 2 | $(65,20,4,1,15,3,11)$ | [单中心级数](../J2/TwoFiftyFive/Eleven.lean)接回 [225 次的十一重引理](../J2/TwoTwentyFive/Eleven.lean) |
| 3 | $(68,17,17,4,17,13,2)$ | [四旋轨道](../J2/TwoFiftyFive/FourEnd.lean)的幅度和母钟。重数列只有 $[2,1,1]$ 和 $[2,2]$ |
| 4、5 | $(70,15,5,1,5,4,2)$、$(70,15,5,1,5,4,3)$ | [十五次列](../J2/TwoFiftyFive/FifteenEnd.lean)上二重根与三重根的矩 |

## 第 1 条的局部坐标

对应正文 §3.44。Lean 将十一个反向首标一起处理。[半格上的单项式界](../J2/TwoFiftyFive/Nine/Lower.lean)先给出两张多项式表的公共对角线。[留数](../J2/TwoFiftyFive/Nine/Signal.lean)与[相邻边的周期](../J2/Transfer/Period.lean)约束反端分裂。在 [二次式的选取](../J2/TwoFiftyFive/Nine/Quadratic.lean)中两个大中心允许重合。

取 $Z=y/h$，$D$ 为上述首一二次式，$s=h^2D(Z)$。[换元](../J2/TwoFiftyFive/Nine/Exchange.lean)产生关于 $Z$ 的次数至多为 10、15 的 $T,U$，其局部雅可比源为 $(J/2)s^9D(Z)$。再取 $t=1/Z$，令 $A=t^{10}T$、$F=t^{15}U$，$B=a^2$ 为九重共轭点的像。[清分母](../J2/TwoFiftyFive/Nine/Clear.lean)给出
$$
 A W\equiv (s-B)^9 F\pmod{t^{10}}.
$$
从 $W$ 的第 6 至 9 项依次提出 $(s-B)^{6,4,2,0}$，得到 $p,b,c,d$。结合[原点的消失阶](../J2/TwoFiftyFive/Nine/Origin.lean)和[反端共同平移给出的次数界](../J2/Moment/FourDegree.lean)，若 $p(B)\ne0$，则
$$
 p,\quad pc-b^2,\quad p^2d-3pbc+2b^3
$$
[分别是](../J2/TwoFiftyFive/Nine/Powers.lean) $s^3,s^6,s^9$ 的常数倍。这些幂次按本证明保留的分母计算。

令 $u=s-B$，取 $t=u^2 z$。[变换源方程](../J2/TwoFiftyFive/Nine/Pressure.lean)后，从 $A,F$ 分别提出 $u^{18},u^{27}$。记前两层为 $g+up$ 和 $l+uq$，这里 $p$ 表示新的第一层。常数层满足 $2gl'-3g'l=Lz^{21}$，$L\ne0$。[一次层](../J2/TwoFiftyFive/Nine/Resonance.lean)可将 $q$ 减去常数倍的 $z^5g$，使 $2gq-3lp$ 被 $z^{22}$ 整除，商的次数至多为 1。此修正只改变商的一次变分的第 5 项。取 [6 至 9 项](../J2/TwoFiftyFive/Nine/Terminal.lean)与上段三个幂次的导数比较，即得正文五系数检验与第 6 项、二阶行列式三者的乘积为零。

## 九重角的剩余检验

[归一化](../J2/TwoFiftyFive/Nine/Exclude.lean)后 $f(0)=g(0)=1$，此处 $f,g$ 表示角上的九次式与十三次式。Gelfand–Dickey 的[有限幂级数定理](../J2/GD/Jet/Theta.lean)给出 $g^2\equiv f^3\bmod z^{22}$。将两个多项式倒序并加入零点，得到 [23 个互异位置](../J2/Ninefold/Factors.lean)。对应两式的根和零点权重依次为 $-3,2,1$。

在剩余特征 11 的赋值环内按直径缩放。每个剩余类的权重和被 11 整除，[至少一类非零](../J2/ClockReduction/Double.lean)。消去指数最低位，再用 [Frobenius 和第二位的一阶矩](../J2/Ninefold/Charge.lean)，得到原点外恰有两个权重和非零的位置。结合总重数 9 和 13，[一次系数定为 10](../J2/Ninefold/Normalize.lean)后只剩
$$
 (1+z)^8(1+2z),\qquad (1+2z)^5.
$$

[两型的平方根](../J2/Ninefold/Reduction.lean)在第 6 至 9 项分别为 $(2,9,6,8)$ 与 $(10,1,3,0)$。第一型直接代入即可。第二型用与正文模 121 检验等价的一阶提升。用平方根的第 2 至 21 项作未知量，取[平方的 12 个缺项与立方的 8 个缺项](../J2/Ninefold/Linear.lean)，再加[检验式的导数](../J2/TwoFiftyFive/Nine/Taylor.lean)。把 11 与各系数偏差放在一起选[最大绝对值](../J2/Ninefold/Deviation.lean)，共得到 21 个剩余域未知量，其中至少一个非零。Lean 从整数公式重建[矩阵并验证左逆](../J2/Ninefold/Rank.lean)，于是 21 个量应全为零。此法不要求赋值离散。候选矩阵可用 [Python 脚本](../tools/certificates/ninefold.py)复算。

## 第 4、5 条的共同处理

[十五次列的入口](../J2/TwoFiftyFive/FifteenGate.lean)用二重根的矩排除所有重数至多为 2 的情形。剩下的首一十五次式至少有三个三重根。其十二个母钟位置的权重为 $4m-5$，其中 $m$ 是该点的重数。[三重根的七次幂条件](../J2/TwoFiftyFive/Triple/Column.lean)随缩放传递到同一剩余类。

将三重、二重、单根及额外母钟点的个数依次记录。[有限分类](../J2/TwoFiftyFive/Triple/Classify.lean)中，唯一需要继续提升的分布为 $(4,1,0,4)$。保留外部三点给出的扰动，[局部母钟](../J2/TwoFiftyFive/Triple/LocalizedClock.lean)和[幅度关系](../J2/TwoFiftyFive/Triple/LocalizedPhase.lean)到三阶不相容。[证书生成脚本](../tools/certificates/generate255_triple.py)只负责搜索，余式、消元与提升均在 Lean 中验证。
