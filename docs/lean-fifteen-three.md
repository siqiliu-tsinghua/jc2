# 400 次第 23 条的两个中心

[第 23 条](../J2/FourHundred/FifteenThree.lean)已由 `J2.FourHundred.track23` 排除。
本条的公共首项次数为 20，指数对为 $(3,5)$。根有两个，0 的重数为 5，
$z\ne 0$ 的重数为 15。[分裂表](../J2/FourHundred/FifteenThreeSplit.lean)
的 `resolve` 把后一根的第一层归为整数分裂 $(12,1,1,1)$ 或
$5/4$ 分裂 $(7,2,2,2,2)$。[Pair.fourth](../J2/FourHundred/FifteenThreeRemaining.lean) 已排除整数分裂。以下是该证明用到的两处读数与行列式。

## 局部读数

用 $P^2/Q$，在两个中心分别移动至多项式 $\alpha(x),\beta(x)$，
常数项依次为 $z,0$。记 $H=y-\alpha$，$D=y-\beta$。
$\alpha$ 包括十二重子根所给的一次项，$\beta$ 沿轻根移到权 4。
考虑分子 $H^pD^q P^2$ 的第 $i$ 个读数。

- 轻根要求 $i\ge24+4q$，在 $q=0,i=24$ 时乘 $H^p$ 使结果乘上 $(-z)^p$。
- 重根先按权 1 放大得到公共偏移 $16+p$。子根上的指标 $j=i-16-p$
  小于 10 时，三个单根均无贡献。十二重子根的新角为 $2/5$，要求
  $5j\ge26+2p$，合并得到 $5i\ge106+7p$。这里只需要 $p\le 8$
  直到第一项的界，以及 $p=10,i\le24$ 的消失。
- 在 $(p,i)=(2,24),(7,31)$ 恰取等号。$D^q$ 在首项上乘以 $z^q$。
  交换分子分母的终角判据中 $w=p,t=2$，分别用特征 37 的三阶和四阶证书检验非零。

实现见 [Centres](../J2/FourHundred/FifteenThreeCentres.lean) 和 [Moments](../J2/FourHundred/FifteenThreeMoments.lean)。

## 行列式

主 Hankel 行列式的阶数为 $h$ 时，非零首项的指标至多为 $20h+h^2$
（取精度 512，仅需检查下述指标）。先用基 $1,H,H^2$ 的各级前缀。
所有读数至少从 22 开始，$H$ 至少从 23 开始，$H^2$ 至少从 24 开始。
一阶与二阶先迫使低项消失，三阶的 72 项为 $H^2$ 的 24 项的负立方，
因此该项为零。其重根贡献非零，于是轻根的 24 项非零，$H^8,H^{10}$
在 24 处也均非零。

改用 $D,HD,\ldots,H^{h-2}D,H^{h-1}$。模 $x$ 先在 0 取值，可见
最后一个基向量与前面的线性无关，再除去因子 $y$ 即知其余的也无关。
令 $A,C,E,F$ 为 $H^pD^2$ 在 $(p,i)=(2,24),(4,27),(6,30),(7,31)$
的项，$A,F$ 均非零。以行权加列权提取各项。

- 五阶行列权均为 $(11,12,13,15,12)$，总和 126 超过 125。
  最后一行仅末项 $L$ 非零，第三行仅首项 $A$ 非零。沿这些行及
  对应列展开得到 $AE=C^2$。
- 六阶行列权均为 $(11,12,13,15,16,12)$，总和 158 超过 156。
  同样删掉第三行第一列与第一行第三列，剩下
  $\left(\begin{smallmatrix}A&C&0&0\\C&E&F&0\\0&F&T&U\\0&0&U'&L'\end{smallmatrix}\right)$。
  由五阶关系，行列式为 $-AF^2L'\ne0$，矛盾。

[Basis](../J2/FourHundred/FifteenThreeBasis.lean) 处理两个基和首项，
[Small](../J2/FourHundred/FifteenThreeSmall.lean) 证明三阶抵消，
[End](../J2/FourHundred/FifteenThreeEnd.lean) 用核向量验证最后两阶不相容。

## 尚余的分裂

$5/4$ 情形有原点的七重根，另有一个由四个二重根组成的轨道。
对 $P^2/Q$ 附任意多项式权，先在子图读第 $j$ 阶，精度取 128。
[OuterPoint](../J2/FourHundred/FifteenThreeOuterPoint.lean) 的
`double_zero` 与 `Fourth.select` 已证 $j\le 8$ 时只留下原点。

具体地，二重根到达 $11/5$ 终角前，可作三次平移消去 $[x^3 y^5]P$。
终角读数的下标为 $5j-33$，在此范围内非负时只可能是 2 或 7。
[Outer](../J2/FourHundred/FifteenThreeOuter.lean) 列出两列的允许项，
[OuterLeading](../J2/FourHundred/FifteenThreeOuterLeading.lean) 处理首列，
[OuterGap](../J2/FourHundred/FifteenThreeOuterGap.lean) 和
[OuterFlat](../J2/FourHundred/FifteenThreeOuterFlat.lean) 从雅可比方程推出第 1、2、4、7 行消失。
[OuterSilent](../J2/FourHundred/FifteenThreeOuterSilent.lean) 将这些缺行传给带权读数。
$j=9$ 时下标为 12，不能沿用缺行结论。在原点的七重根，终角为 $3/5$，
$5j\ge24+3p$，而 $j=4i-80-5p$。因此此前行列式所需的
$i\le31$ 范围内，仍有 $5i\ge106+7p$。
[Fourth](../J2/FourHundred/FifteenThreeFourth.lean) 用特征 23 的二阶和三阶证书证明
$(p,j)=(2,6),(7,9)$ 的中心项非零。前者没有外根贡献。
假设后者在四个外根加入后仍然非零，整数分裂的行列式证明同样推出矛盾。
[FourthCancel](../J2/FourHundred/FifteenThreeFourthCancel.lean) 的
`Pair.cancel_seven` 与 `Fourth.balance` 因而给出七次权在第 9 阶必须整体为零。

[Eleven](../J2/FourHundred/FifteenThreeEleven.lean) 已证明十一次权在同一阶不能再次抵消。
二重根处，若权在根上为零，放大后可提出 $x^5$，余下权在第 1、2、4、7 行仍有缺项，因此第 9 阶仅看权在根处的取值。
各非零根都满足 $t^4=b\ne0$，所以七次权换成十一次权会把四个贡献都乘以 $b$。
与此同时原点贡献变成零。回到两中心，轻根被 $D^4$ 推到至少 40 阶，故
`Pair.eleven` 给出 $[x^{36}]M(H^{11}D^4G)\ne0$，只需 $G(0,z)\ne0$。

## 尚缺的矛盾

五、六阶主子式已用于七次权的抵消。后续可尝试更高阶子式或无穷远处的共同平移。
例如按两个中心的下界试算，五至十一阶主子式的最低指标都超出 $20h+h^2$，
但十二阶恰好可以取 384。因此不能仅凭这套估计断言十二阶也消失。
这段高阶试算没有写入 Lean 定理。

## 由简单商返回无穷远

[Sharp](../J2/FourHundred/FifteenThreeSharp.lean) 的 `Pair.forty_one` 用 $Q/P$。
轻根下界为 44，重根的 41 阶对应子指标 $4\cdot41-155=9$。
二重根下界为 11，七重根恰在 9 阶非零。[Regular](../J2/FourHundred/FifteenThreeRegular.lean)
经唯一水平极点和无穷远处的次数界，得到无穷远的共同深度 4。
[Turn](../J2/FourHundred/FifteenThreeTurn.lean) 的 `Setup.turn` 用权 $(1,5)$ 返回，
在同一个常数项为零的平移后，两张混合图总次数至多 60 和 100。

### 反向坐标方案

以下以第一张混合图 $U$ 为例，第二张把 $3,60,45,21$ 分别换成 $5,100,75,35$。

1. [Frame](../J2/FourHundred/FifteenThreeFrame.lean) 和 [Assemble](../J2/FourHundred/FifteenThreeAssemble.lean) 已核验。再加仿射平移，使合成位移和重根路径模 $x^2$ 一致。于是 $\deg U\le60$，
   $4i+5j\ge225$，原点子角 $3/5$ 给 $5i+7j\ge297$。
   轻根在 $y=d(x)$，其中 $d(0)\ne0$，使 $U(x,d(x)+x^4v)$ 被 $x^{60}$ 整除。
2. [Invert](../J2/FourHundred/FifteenThreeInvert.lean) 和 [Limits](../J2/FourHundred/FifteenThreeLimits.lean) 已核验。置 $F(t,z)=t^{60}U(1/t,z/t)$，同样得到 $G$。雅可比为非零常数乘 $t$。
   对 $t^kz^j$ 有 $4k-j\le15$ 和 $5k-2j\le3$。
   沿轻根反求 $t=A z+B+C/z+D/z^2+u/z^3$，其中 $A\ne0$。
   此时 $F$ 是关于 $u,1/z$ 的多项式，$1/z$ 的次数至多 6。
   实作中取 $x=1/z,T=c(x)+x^4u$，其中 $c=A+Bx+Cx^2+Dx^3$。
   直接证明 $U$ 的 $y$ 方向反转在代入 $T$ 后可除以 $x^{60}$，商的普通雅可比为 $JT$。
   两条支撑线在 $(6,9)$ 交会，交点系数非零。
3. [Exchange](../J2/FourHundred/FifteenThreeExchange.lean) 已核验。令 $X=u,Y=u^2/z$，则 $p=X^3F,q=X^5G$ 仍是多项式。
   局部括号为非零常数乘 $Y^4+DXY^3+CX^3Y^2+BX^5Y+AX^7$。
   首一化后关于 $Y$ 的次数为 6 和 10。
4. [Transfer](../J2/FourHundred/FifteenThreeTransfer.lean) 和 [Board](../J2/FourHundred/FifteenThreeBoard.lean) 已核验。外根的 $11/5$ 终角给三次平移 $Y=w+\sigma(X)$，使两多项式的 $(5,4)$ 权上界为 24 和 40。
   具体取 $z=s^5Z$，$Z=w(s^5)+s^{11}v$，$t=s^{-20}$。设 $U=s^5X$，$V=s^{15}Y$，
   则 $U=Z^3-Ds^{10}Z-Cs^{15}Z^2-Bs^{20}Z^3-As^{25}Z^4$，$V=U^2/Z$。
   原图在 $(s^{20},s^{25}Z)$ 处被 $s^{397m}$ 整除，变换后的极点阶至多 $405m-397m=8m$。
   令 $r=w(0)$，三次平移的首项系数是 $r^{-4}$，$s^4(Y-\sigma(X))$ 在 $s=0$ 时为 $-4r^4 v$。
   由此最高权项不能相消。常数平移消掉六次式的五次项，保留所有界。
5. [EdgeRows](../J2/FourHundred/FifteenThreeEdgeRows.lean) 和 [EdgeSolve](../J2/FourHundred/FifteenThreeEdgeSolve.lean) 已核验。
   权差 0 给 $[x^4w]p\ne0$，差 1、2、4、7 依次给 $[x^3w^2]p,[x^2w^3]p,[x^4]p,[xw^3]p$ 为零。
   这些结论只用顶端 15 条系数关系，无须回到九根和六根表的共同系数。
6. [Sextic](../J2/FourHundred/FifteenThreeSextic.lean) 把 $p$ 写成 $T^3+(hw+s)T+jw+b$，$T=w^2+\tau$。
   [Reverse](../J2/FourHundred/FifteenThreeReverse.lean) 取 $A=t^6p(x,1/t),B=t^{10}q(x,1/t)$，
   [Binomial](../J2/FourHundred/FifteenThreeBinomial.lean) 只保留 $(A-1)^n$ 的 $0\le n\le6$ 项，误差在括号中被 $t^{14}$ 整除。
   [Match](../J2/FourHundred/FifteenThreeMatch.lean) 已核验存在 $a_0=1,a_1,\dots,a_5$ 使
   $D=\sum a_i(t^2x)^i A^{(5-i)/3}$ 按上述截断后满足 $t^{11}\mid B-D$。
   [Negative](../J2/FourHundred/FifteenThreeNegative.lean) 得 $[t^{11}]D$ 是非零常数，$[t^{13}]D$ 真为六次。
7. [Identity](../J2/FourHundred/FifteenThreeIdentity.lean) 以整数系数算出这两格，按[原文 §5.97](jc2d_1_404.md#597-d400-四旋二重的二次余表和负三格排尽四百次六十三号)用两条负奇数行消元。
   记 $I=243[t^{11}]D$、$II=243([t^{13}]D+\tau[t^{11}]D)$。由这两条恒等式有
   $I=jL+hD_0+R_1$，$II=j(D_0-45hj)+R_2$，其中 $\deg R_1\le1$、$\deg R_2\le5$。
   $I$ 为非零常数而 $j$ 真四次，所以 $h$ 为非零常数。消掉 $D_0$ 得
   $(I-R_1)j+hR_2-hII=(L+45h^2)j^2$。左边真六次，右边为零或至少八次。
   [Close](../J2/FourHundred/FifteenThreeClose.lean) 的 `Degrees.eliminate` 据此给出矛盾。
