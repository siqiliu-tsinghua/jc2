# 288 至 293 次

[主定理](../J2/Degree293.lean)把最小反例的较大次数下界提高到 294。[独立检查](../Checks/Degree293.lean)从非零常数 Jacobian 和总次数上界直接给出代数自同构。区间内有 [30 个候选角](../J2/TwoEightyEight/Cases.lean)。应用全路径筛选后剩下的 [29 条路径](../J2/TwoEightyEight/Table.lean)全在 288 次，属于 23 个分支。

## 逐条核对

序号与 `Sieve.to293` 的列表顺序相同。表中给出较小次数、角的两个坐标 $(M,B)$ 以及步长和重数 $(D,k)$。同样的角可能有不同的前段、水平或重数列。

|序号|较小次数|$M,B$|$D,k$|排除定理|
|---:|---:|---|---|---|
|1|216|12, 4|4, 3|[ThreeQuartets.first](../J2/ThreeQuartets/End.lean)|
|2|216|12, 4|4, 3|[CommonRow.second](../J2/CommonRow/Octuple.lean)|
|3|192|24, 9|3, 8|[TwoEightyEight.third](../J2/TwoEightyEight/Pair.lean)|
|4|192|24, 9|3, 8|[TwinNine.fourth](../J2/TwinNine/End.lean)|
|5|192|24, 9|3, 8|[TwoEightyEight.fifth](../J2/TwoEightyEight/Side.lean)|
|6|216|33, 12|3, 11|[ElevenLink.sixth](../J2/ElevenLink/Sixth.lean)|
|7|192|36, 12|12, 9|[TwoEightyEight.mixed_row](../J2/TwoEightyEight/Nine.lean)|
|8|192|36, 12|12, 9|[TwoEightyEight.mixed_row](../J2/TwoEightyEight/Nine.lean)|
|9|192|40, 16|8, 3|[TwoEightyEight.ninth](../J2/TwoEightyEight/Triple.lean)|
|10|192|42, 15|3, 8|[TwoEightyEight.tenth](../J2/TwoEightyEight/Eight.lean)|
|11|216|42, 15|3, 11|[ElevenLink.eleventh](../J2/ElevenLink/Four.lean)|
|12|216|44, 12|4, 3|[TwoEightyEight.twelfth](../J2/TwoEightyEight/Pair.lean)|
|13|192|44, 12|4, 7|[TwoEightyEight.mixed_row](../J2/TwoEightyEight/Nine.lean)|
|14|192|44, 12|4, 7|[TwoEightyEight.fourteenth](../J2/TwoEightyEight/Seven.lean)|
|15|192|51, 18|3, 8|[TwoEightyEight.fifteenth](../J2/TwoEightyEight/Eight.lean)|
|16|216|51, 18|3, 11|[TwoEightyEight.sixteenth](../J2/TwoEightyEight/Eleven.lean)|
|17|216|56, 16|8, 6|[TripleTrace.seventeenth](../J2/TripleTrace/End.lean)|
|18|216|56, 16|8, 12|[TwelveOrbit.eighteenth](../J2/TwelveOrbit/End.lean)|
|19|216|56, 16|8, 14|[TwoEightyEight.nineteenth](../J2/TwoEightyEight/Fourteen.lean)|
|20|192|57, 21|6, 17|[SeventeenLink.twentieth](../J2/SeventeenLink/End.lean)|
|21|216|60, 12|12, 6|[SixSplit.twentyFirst](../J2/SixSplit/End.lean)|
|22|216|60, 12|12, 8|[FiveOrbit.twentySecond](../J2/FiveOrbit/End.lean)|
|23|192|60, 21|3, 8|[TwoEightyEight.twentyThird](../J2/TwoEightyEight/Eight.lean)|
|24|192|60, 24|12, 20|[CommonRow.twentyFourth](../J2/CommonRow/Twenty.lean)|
|25|192|66, 24|6, 17|[TwoEightyEight.seventeen](../J2/TwoEightyEight/Seventeen.lean)|
|26|192|66, 24|6, 17|[TwoEightyEight.seventeen](../J2/TwoEightyEight/Seventeen.lean)|
|27|192|69, 24|3, 8|[TwoEightyEight.twentySeventh](../J2/TwoEightyEight/Eight.lean)|
|28|192|72, 24|24, 18|[Broad.twentyEighth](../J2/Broad/End.lean)|
|29|192|76, 20|4, 7|[SexticClock.twentyNinth](../J2/SexticClock/End.lean)|

第 7、8、13 条都用同一横行的各个允许位置限制角数据。第 25、26 条共用十七重角的入口。第 28 条的十八重根经[宽度约化](../J2/Eighteen/Reduction.lean)后，沿[三个根的分裂](../J2/Broad/Exclude.lean)比较下一层的源项和斜率。

## 最后一条路径的双七重角

这一条对应正文的 288-192-280。下面记录 Lean 中使用的局部消元。令 $N=X(X-1)$。[归一化](../J2/DoubleSeven/Twin.lean)和[清分母](../J2/DoubleSeven/Clearing.lean)后，两个首列分别为 $f^2,f^3$，其中 $f=N^7M$，$M$ 为六次首一多项式，在 0 和 1 处均非零。存在七次多项式 $T$ 满足

$$17N'MT-NM'T-4NMT'=1.$$

先在两个端点应用 Gelfand–Dickey 的[连续两阶变分](../J2/TwoTwentyEight/SevenVariation.lean)。[两端比较](../J2/DoubleSeven/Capped.lean)迫使首留数相消。[外侧分组](../J2/DoubleSeven/Three.lean)只剩 $24+16$ 和 $16+16+8$，这里按四十次首列的根数计，除以二即正文的两种分布。对于第一种，[三次权的平方](../J2/DoubleSeven/LastProbe.lean)给出额外方程，结合两端的变分方程得到[矛盾](../J2/DoubleSeven/Pair.lean)。

### 三组外根的矩

在第二种分布中，先证明八重组的前两项负次修正对整组相同。由此可用[修正三次权](../J2/LightEight/Extra.lean)和另外三个因子的任意乘积作[矩测试](../J2/LightEight/Tests.lean)。读取第 $r$ 行时，四个指数 $j,l,k,i$ 满足

$$0\le r\le3,\qquad l+k+i\le r,\qquad 16j-8l-k+8i\le 8r+23.$$

留数取多项式除以 $N^m$ 的余式的第 $2m-1$ 次系数。[乘法与约分](../J2/LightEight/Read.lean)将所有测试化为四行有限运算。把第一行的两端取值之差归一为 1 后，[混合矩](../J2/LightEight/Agree.lean)给出两端角参数相同，以及八重组的中心 $w$ 满足 $w^3=-(w-1)^3$。

记归一化的三行为 $F,G,H$。[第一行公式和次数界](../J2/LightEight/Short.lean)给出 $G-F^2$ 至多四次，$H-3FG+2F^3$ 至多七次。解出[二阶项](../J2/LightEight/Direction.lean)后，三阶行有七条方程。两个候选解之差在前六条作用下依次降到五次、三次、一次，再由两个端点值确定为零，见[唯一性](../J2/LightEight/Unique.lean)。代入[显式解](../J2/LightEight/Solution.lean)，第七条给出标量约束。写 $m=2w-1, n=w(w-1)$，角参数为 $r,s$，一次位移参数为 $e,g$，则

$$(n-m^2)(r^2-s)=n^3g(e+g).$$

### 端点导数和最后两个行列式

[同一次角变分](../J2/LightEight/Motion.lean)同时读出 $M$ 的对数导数和三个留数行的导数。上式使[三阶导数项](../J2/LightEight/Oriented.lean)中的自由参数消去。[比较两端](../J2/LightEight/Force.lean)后，在 5189 上方的同一赋值环检查五组角参数，排除 $n=-1$，得到 $w=1/2$ 和[边界条件](../J2/LightEight/Boundary.lean)

$$M(0)=M(1),\qquad -M'(0)=uM(0),\qquad M'(1)=uM(1).$$

$u$ 的剩余值属于 $4871,3938,3183,3521,1523$。令 $V=2X-1$，则 $V^2=1+4N$。由原微分方程在两端的值及其导数可写成[下列形式](../J2/SexticClock/Form.lean)

$$M/M(0)=1+uN+N^2(a+bN+cV),$$
$$17M(0)T=V(1+fN+gN^2+hN^3)+N^2(d+eN).$$

[展开](../J2/SexticClock/Expand.lean)得到十一条标量关系，[消去](../J2/SexticClock/Eliminate.lean)七次多项式的五个参数。若 $c\ne0$，剩下的三条奇部条件除去 $c$ 后是关于 $a,b$ 的一次约束。若 $c=0$，三条偶部条件把 $a^2,ab,b^2$ 写成仿射式。对 $a^2b$ 与 $ab^2$ 各作两种约化，相减得到两条一次约束，再将第一条乘 $b$ 并约化，得到第三条。于是两种情形都要求相应的[三阶行列式](../J2/SexticClock/Determinants.lean)为零。两个行列式仅依赖 $u$，在五个剩余值处全部[核验非零](../J2/SexticClock/Check.lean)，不需要假定 $a,b,c$ 在该赋值环中整。
