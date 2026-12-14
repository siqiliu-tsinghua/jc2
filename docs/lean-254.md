# 252 至 254 次证明导读

[公开定理](../J2/Degree254.lean)把最小反例的较大次数下界提高到 255。[独立检查](../Checks/Degree254.lean)从两个偏导的行列式和次数假设直接得到代数自同构。

[区间枚举](../J2/Sieve/Interval.lean)证明了两处缩减与原枚举等价。给定 $M,B,u$ 后，可用整除商确定候选 $v$。若区间宽度小于 $s$，其中至多有一个 $s$ 的倍数。Lean 核验了区间内的 [27 个角](../J2/TwoFiftyTwo/Cases.lean)和 [21 条路径](../J2/TwoFiftyTwo/Table.lean)。全部路径的较大次数都是 252。

## 路径与入口

序号按余表顺序。次数对先列较小者。

| 序号 | 次数对 | 排除依据 |
| --- | --- | --- |
| [1、2](../J2/TwoFiftyTwo/Levels/End.lean) | $(72,252)$、$(108,252)$ | 两个重数 15 的水平点同时给出接触条件。配合无穷远的精确衰减，应用[两点截面](../J2/Section/Two.lean)。 |
| [3](../J2/TwoFiftyTwo/Spectrum/End.lean) | $(105,252)$ | 五重终端，二次谱的两条第七层留数条件。 |
| [4](../J2/TwoFiftyTwo/SevenPair/Close.lean) | $(168,252)$ | 在两个七重根上比较第 33 项，乘入边界值为 1 的辅助多项式。 |
| [5](../J2/TwoFiftyTwo/Fifth.lean)、[6](../J2/TwoFiftyTwo/Single.lean) | $(72,252)$、$(108,252)$ | 高度 9 的额外三重点给出[精确方框界](../J2/Poles/SharpBox.lean)。第 5 条的双四重点还需要二阶矩。 |
| [7、11、12、15](../J2/TwoFiftyTwo/Links.lean) | $(168,252)$ | 八重根恰达到极点界。前三条沿侧边传递约束，最后一条直接检验。 |
| [8](../J2/TwoFiftyTwo/Eighth.lean) | $(180,252)$ | 一个或两个三重根的首幅与母钟共同排除余式第 9 项为零。 |
| [9](../J2/TwoFiftyTwo/Ninth.lean) | $(168,252)$ | 从斜率 11 的侧边传递消失条件，和七重根的非零首项矛盾。 |
| [10](../J2/TwoFiftyTwo/Tenth.lean) | $(168,252)$ | 高度 12 的两个重数 33 的点都要满足八重根的标记条件。 |
| [13、14](../J2/TwoFiftyTwo/Seventeen/Close.lean) | $(168,252)$ | 两种水平重数分配共用十七重根的带权矩消失与共振判据。 |
| [16](../J2/TwoFiftyTwo/Twenty/End.lean) | $(168,252)$ | 二十次母列的七重轨道和一次变分。 |
| [17](../J2/TwoFiftyTwo/DoubleCover/Six.lean) | $(168,252)$ | 在二重覆盖的两个六重点上分别求一次和三次分母的留数和，再用三循环的分裂律。 |
| [18](../J2/TwoFiftyTwo/DoubleCover/Nine.lean) | $(168,252)$ | 二重覆盖的九重点给出公共三次式、括号行和反向剪切约束。 |
| [19](../J2/TwoFiftyTwo/LevelTwo/Six.lean)、[20](../J2/TwoFiftyTwo/LevelTwo/Eight.lean)、[21](../J2/TwoFiftyTwo/LevelTwo/Ten.lean) | $(168,252)$ | 分别检查六、八、十重根的后续分裂。两个五重子点用 [GD 五重角的首幅关系](../J2/GD/Five23/Law.lean)。 |

## 第 3 条的二次谱

正文 §3.20 的三种反向标记共用[一对次数界](../J2/TwoFiftyTwo/Spectrum/Input.lean)。设 $x=a+cz+ez^2+z^3w$，其中 $\beta a=-1$ 且 $e=\beta(c+d)c$。在[消分母](../J2/TwoFiftyTwo/Spectrum/Line.lean)时用到
$$
 (x+dz)(1+\beta x)+cz
 = z^3\bigl(\beta(2c+d+ez+z^2w)(e+zw)-w\bigr).
$$
[链式法则](../J2/TwoFiftyTwo/Spectrum/Source.lean)给出源 $Jx(x+dz)$。[两条支撑边](../J2/TwoFiftyTwo/Spectrum/Edge.lean)给出 $(2,1)$ 权上界 5、12 和 $[z]P(z,0)=e[z^2w]P$。

[最高权行](../J2/TwoFiftyTwo/Spectrum/Top.lean)保证可将 $[w^5]P,[zw^3]P,[w^{12}]Q$ 都规范为 1。此时 $F=1+Z+bZ^2$，且
$$
1250b^3-1125b^2+300b-26=0.
$$
第七层未知二次式 $G$ 只通过 $5(FG'-F'G)$ 进入括号。将其余部分记为 $R=\sum_{j=0}^3r_jZ^j$。对两个不同的单根，$R/F^2$ 的留数同时为零等价于 $F'R'-F''R$ 被 $F$ 整除。除法的余式是
$$
 r_1-2br_0-2r_2+r_3/b + (1-4b)r_3Z/b .
$$
三次式排除了 $b=0,1/4$。于是可以直接用 $r_3$ 和 $r_1-2br_0-2r_2$ 这两个线性组合。两者都消去未知的 $G$。[证书](../J2/TwoFiftyTwo/Spectrum/Laws.lean)直接在原括号行上核验这些组合，并与第六层合用推出 $a^2=0$。

## 第 16 条的母钟

[二十次母列](../J2/TwoFiftyTwo/Twenty/Frame.lean)在二次轨道变量上给出次数 10 的 $L$。写 $L=(X-B)^7M$。由[母钟分解](../J2/TwoFiftyTwo/Twenty/Mother.lean)和[平移缩放](../J2/TwoFiftyTwo/Twenty/Normalize.lean)得到常数项为 1 的两个至多三次的多项式 $A,T$，满足
$$
 (17+15X)AT-X(1+X)A'T-4X(1+X)AT'=17.
$$
另一路由[七重角的一次变分](../J2/TwoFiftyTwo/Twenty/Response.lean)得到速度 $\theta$，且 $26\theta=7+4[X]A$。对角参数取范数后，$[X]A$ 满足五次式。[两个整数恒等式](../J2/TwoFiftyTwo/Twenty/Certificate.lean)分别核验五次式及其与六条非恒定系数方程的不相容性。

## 复核

[第 3 条](../tools/certificates/generate252_spectrum.py)、[第 16 条](../tools/certificates/generate252_twenty.py)、[第 18 条](../tools/certificates/generate252_nine.py)和[五重角](../tools/certificates/generate252_five.py)的生成器只提供候选线性组合。Lean 内核以整数运算核验，构建时无需运行这些脚本。
