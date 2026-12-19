# 384 次第 25 条的十五张图

原路径在 [表](../J2/ThreeEightyFour/Table.lean) 中的次数为 (256,384)。本文用 [AtlasPositive](../J2/ThreeEightyFour/AtlasPositive.lean) 的分支次序。[track25](../J2/ThreeEightyFour/Atlas.lean) 已排除全部十五张图。

| 图号 | 正角首分及后继 | 已有结果 |
|---|---|---|
| 0–2 | 整宽 1，二十三重与单根 | [AtlasEight](../J2/ThreeEightyFour/AtlasEight.lean) 的 `eight` 已排除 |
| 3–5 | 半步的两个十二重，同轨子钟再分十一与单 | [AtlasDozen](../J2/ThreeEightyFour/AtlasDozen.lean) 的 `no_pair` 已排除 |
| 6–8 | 四旋，分别含一、二、三个二重轨，余为单根轨 | 在 `Remaining` |
| 9–11 | 四旋，一个二重轨与一个四重轨，四重分三与单 | [EightRows.impossible](../J2/ThreeEightyFour/Atlas.lean) 已排除 |
| 12 | 四旋与零二十重 | [AtlasSeven](../J2/ThreeEightyFour/AtlasSeven.lean) 的 `seven` 已排除 |
| 13 | 七旋与零十七重 | [AtlasSix](../J2/ThreeEightyFour/AtlasSix.lean) 的 `six` 已排除 |
| 14 | 十三旋与零十一重 | [AtlasFour](../J2/ThreeEightyFour/AtlasFour.lean) 的 `four` 已排除 |

## 二三次折回

`Atlas.input` 给出反向的非零平移，宽 3 的两侧次数界和原源。`separate` 分出六张可在整数中心折回的图，得到
\[
 P=A s^2+B s+C,\qquad Q=D s^3+E s^2+F s+G,\qquad
 [P,Q]_{s,X}=J(Xs^4+ws^3+zs^2+vs+u).
\]
`System.middle` 给出 $\deg B=q+8$。$A,D$ 的次数为 $2q,3q$，判别式 $4AC-B^2$ 在 $q=8,7,6,4$ 分别至多 16、14、14、15 次。$q=8$ 由 `System.model` 接到 `Discriminant.Sixteen.exclude`，十六次判别式及二十四次同伴的证书由 `tools/certificates/discriminant.py` 的 `generate(8)` 产生，按系数分块。

## 十三旋

[Atlas/Thirteen](../J2/ThreeEightyFour/Atlas/Thirteen) 把 `System 4` 归一为角及八个自由参数的消元问题。用 `python3 tools/certificates/generate336_single.py --atlas` 生成。模 97 的五组角标为 10、16、22、30、33。各组按权重逐层恢复系数，再对自由参数的幂逐个给出理想成员证书。`verify_grouped` 对长组合分段核验。解释器只给出候选和，每段仍由内核重算。`Thirteen.Eight.exclude` 和 `four` 已通过构建和公理检查。

## 两个长角

以下到第二次长除和斜率的结论已经 Lean 核验。[AtlasPrime](../J2/ThreeEightyFour/AtlasPrime.lean) 的 `specialize_angle` 在 $6q<p$ 时，用倒序齐次欧拉方程和 `Good.specialize` 取得同一伸缩后的首一 $A,D$ 的整模型。剩余域的 `Apex` 保留次数、共同单零和 $\deg(A^3-D^2)\le q+2$。下列次数证明用 $p>40$。

在 [AtlasBlocks](../J2/ThreeEightyFour/AtlasBlocks.lean) 中，$L$ 是 $D$ 除以 $A$ 的商。记
\[
 A=L^2+f,\quad 2D=2L^3+3Lf+V,\quad
 U=4LV-3f^2,\quad H=-9fU-8V^2 .
\]
`Blocks.sizes` 给 $\deg V=2\deg f-q,\ \deg U=3\deg f-2q$。[AtlasCeiling](../J2/ThreeEightyFour/AtlasCeiling.lean) 以 $256 V^2(A^3-D^2)$ 的展开限制 $H$，在 $q=7$ 还给 $\deg(27U^3-32HV^2)\le11$。原点值 $U(0),V(0),H(0)$ 为 $L(0)$ 的四、三、六次幂。[AtlasLarge](../J2/ThreeEightyFour/AtlasLarge.lean) 用 $V\mid H^2+27U^3$ 及原点值同时排掉两种低次，故 $\deg f=q-1$。

[AtlasPivot](../J2/ThreeEightyFour/AtlasPivot.lean) 取 $V=eU+Z$，直接写
\[
 s=-9f,\qquad w=s-8e(V+Z),\qquad c=108L-16es+64e^2 V-8ew.
\]
由 $s^2+27U=108LV$ 立即得到
\[
 wU=8Z^2+H,\qquad cV=w^2+8weZ-8e^2 H+27U .
\]
两式对 $U,V$ 有公根也成立。`Pivot.short` 排掉短余式，故 $\deg Z=q-4$。

[AtlasLadder](../J2/ThreeEightyFour/AtlasLadder.lean) 从这两式恢复 $\deg w=q-5,\ \deg c=q-6$，再作 $Z=gw+R$，取常数 $d,t$ 使 $w=gc+t$ 且 $U=8g^2w+16gR+d,\ H=dw-8R^2$。[AtlasSlope](../J2/ThreeEightyFour/AtlasSlope.lean) 在 $q=7$ 先证 $\deg(27U-32He^2)\le3$，再与长除后的方程相消得到 $4e_1(R_1-g_1t)=81g_1^2$。[AtlasValues](../J2/ThreeEightyFour/AtlasValues.lean) 用 $l=L(0), k=1-le(0)$ 计算各原点值，全程可取 $l=0$。[AtlasBase](../J2/ThreeEightyFour/AtlasBase.lean) 的 `Ladder.base` 在 $q=7,p\ne257$ 排除 $l=0$。若取零，令 $u=g(0),y=g_1/e_1,m=ye(0)$，代入后四个系数依次给 $c_1/g_1=-486,\ 9u=5m,\ 425y=2016u^2,\ u(y-12u^2)=0$，与 $y\ne0$ 矛盾。$q=6$ 用 `Blocks.base_ne` 和 $\deg H\le1$。[AtlasScale](../J2/ThreeEightyFour/AtlasScale.lean) 和 [AtlasMarked](../J2/ThreeEightyFour/AtlasMarked.lean) 的 `Ladder.marked` 已核验除以 $l$ 的相应幂、用 $(g-g(0))/l$ 作坐标后的恢复公式。仍需在各自剩余角上核验共同源的低层系数条件。
## 图 12 的四参数消元

[Twenty/Coordinates](../J2/ThreeEightyFour/Atlas/Twenty/Coordinates.lean) 已在模 43 处验证下列条件结论。按 $(k,u,y,b)$ 的顺序取四变量，其中 $k=1-le(0),u=g(0)/l,y=g_1/(l^2e_1),b=c_1/g_1$。若满足 `Twenty.db0` 的四个方程且 $y,b$ 非零，则 $k$ 满足一个 132 次式，$u,y,b$ 分别由 $k$ 的至多 131 次式给出。看 `Twenty.coordinates` 和 `equation_eval`、`second_eval`、`ratio_eval`、`slope_eval`。

[generate384_atlas.py](../tools/certificates/generate384_atlas.py) 的 `rows` 取折叠式的四个正次系数。18 批消元中只约去 $y$ 或 $b$，保留任意退化情形。最后核验乘 $k$ 的边界等式，由 [BoxSpan](../J2/Check/BoxSpan.lean) 逐次核验从 $1$ 到 $k^{132}$ 的低次表示，再线性组合读出上述四式。行约化和选基不作证明依据。

[AtlasReadings](../J2/ThreeEightyFour/AtlasReadings.lean) 的 `Marked.samples_zero` 已由折叠式读出四个正次系数。[AtlasEncode](../J2/ThreeEightyFour/AtlasEncode.lean) 的 `Twenty.inputs`、`Twenty.representation` 将其接入上述证书。下一步由一元表示恢复 $A,D$，在低两层方程中核验满秩。

## 两个长角共用的低层约束

[AtlasVariation](../J2/ThreeEightyFour/AtlasVariation.lean) 在特征零以 $Q$ 减常倍 $P$ 消去 $N=2AE-3BD$ 的 $4q$ 次项。由角方程和第一变分得
\[
 \theta_{2,1}(A,N)=X(2JXB-JwA).
\]
左边不共振，因此 $\deg N\le10-q$。取 $N=4JX p$，则 $\deg p\le9-q$，且 $B=V_2(A,p),E=V_3(D,p)$，其中 $V_j(A,p)=4p A'-jA(p'+(p-p(0))/X)$。

[AtlasLower](../J2/ThreeEightyFour/AtlasLower.lean) 以 $T=C-C(0)$ 消常数。保留 $4AT-B^2$ 的 14 次界及 $B E'-2B'E+2AF'-A'F-3T'D$ 的全部正次系数为零。[AtlasRescale](../J2/ThreeEightyFour/AtlasRescale.lean) 核验伸缩，[AtlasReduction](../J2/ThreeEightyFour/AtlasReduction.lean) 按 $p,T,F$ 权重 $1,2,2$ 同时约化，至少有一项非零。与原角的归一合并为 [AtlasCandidate](../J2/ThreeEightyFour/AtlasCandidate.lean) 的 `System.candidate`。

[Twenty.restore](../J2/ThreeEightyFour/Atlas/Twenty/Restore.lean) 已从 132 次一元表示还原图 12 的 $A,D$。[Strips](../J2/Check/Strips.lean) 用两变量复核系数表的 16 个关系，第一变量取参数，第二变量任意，利用剩余域无限性得多项式恒等式。重生表格用 `tools/certificates/generate384_restore.py`。

[AtlasDual](../J2/ThreeEightyFour/AtlasDual.lean) 的 `Lower.project` 取两个乘子 $a,b$，次数分别不超过 21、35，对上述两式加权取 36 次系数。将导数转移到乘子，得到两个乘积的 37 次系数以及关于 $p$ 的二次型。[AtlasWindow](../J2/ThreeEightyFour/AtlasWindow.lean) 的 `Lower.read` 验证两个乘积的系数窗口，可分别提取 $T_i,F_j$，下标 37 表示该项消失。`System.candidate` 也已保留 $A$ 的真次数。

图 12 的 $p$ 次数至多 2，六个二次单项及 $T_1,\dots,T_{16},F_0,\dots,F_{23}$ 共 46 列。用 `tools/certificates/generate384_dual.py` 生出六列和四对乘子。[Twenty.columns](../J2/ThreeEightyFour/Atlas/Twenty/Evaluation.lean) 和 `Twenty.isolate0` 至 `isolate3` 逐对核验，分别得到 $p_0^2=p_1^2=p_2^2=F_7=0$。于是 $p=0$，第一次数界和 $T_0=0$ 给出 $T=0$。若 $F\ne0$，第二式的最高项要求 $\deg F=7$，与 $F_7=0$ 矛盾。见 [Lower.vanish](../J2/ThreeEightyFour/AtlasVanish.lean)。[AtlasSeven](../J2/ThreeEightyFour/AtlasSeven.lean) 的 `seven` 已排除图 12，公理核验通过。

## 图 13 的三个参数

[AtlasThree](../J2/ThreeEightyFour/AtlasThree.lean) 的 `Seventeen.constant_ne` 利用 $A$ 的真次数为 12 排除 $c_0=0$，否则 $\deg L\le5$。由 $b=r=0$，折叠式的前三项分别消去 $y,1,c_0$，得到三个方程。用 `tools/certificates/generate384_atlas.py --seventeen` 生成四步线性消元与 42 次幂表。`Seventeen.representation` 已核验一元方程及 $u,y$ 的一元表示。

[Seventeen.restore](../J2/ThreeEightyFour/Atlas/Seventeen/Restore.lean) 由上述一元表示恢复 $A,D$。重生用 `tools/certificates/generate384_restore.py --seventeen`。低层有十个二次单项和 39 个线性列，用 `tools/certificates/generate384_dual.py --seventeen` 生成十组乘子及三次消元。前七组将七个二次单项用 $p_1p_3,p_2p_3,p_3^2$ 表示。若 $p_3\ne0$，除以 $p_3^2$ 得三个比值的七个二次方程。它们的一次式组合在 42 次关系下等于 1，见 [Seventeen.cubic](../J2/ThreeEightyFour/AtlasCubic.lean)。故 $p_3=0$，另三个平方也为零。末三组给 $T_1=T_2=F_6=0$，由 [Lower.vanish](../J2/ThreeEightyFour/AtlasVanish.lean) 得矛盾。[AtlasSix](../J2/ThreeEightyFour/AtlasSix.lean) 的 `six` 已排除图 13。

[AtlasRemaining](../J2/ThreeEightyFour/AtlasRemaining.lean) 已合并上述六图。由 `remaining` 转至分母为 2 或 4 的图。

## 图 3–5 与四旋入口

[AtlasMoment](../J2/ThreeEightyFour/AtlasMoment.lean) 保留零根至少八重，以总次数和二十四重根推出恰好八重。上侧次数界给第 34 格为零，原轴恢复平移后须至少在第 36 格，故二十四重根贡献为零。[AtlasDozen](../J2/ThreeEightyFour/AtlasDozen.lean) 以 `Chart.half_zero` 将首分的第 43 格传给其中一个十二重父。在其宽 3 的分裂后第 4 格，轻单无贡献，十一重终角则由 `no_sparse_gap` 给出非零，矛盾。

[AtlasQuarters](../J2/ThreeEightyFour/AtlasQuarters.lean) 的 `Remaining.quarters` 将余下图 6–11 归为四组，`first_site` 给出四旋父的第 11 格为零。


[AtlasFourStage](../J2/ThreeEightyFour/AtlasFourStage.lean) 的 `stage` 归一化四旋父。由旋转特征，第 11 格留数只依赖于 $z^4$，且在商多项式 $L$ 的根上和为零。重数至多二时恰在二重根上非零。若 $f=(X-z)^2 T$，则 $6v_z^3T(z)^2=-J$。图 6 只有一个二重轨道，故由 `Stage.one_double` 排除。

[AtlasFifth](../J2/ThreeEightyFour/AtlasFifth.lean) 直接使用单个五次权。记 $F=y-a-cx$，取 $F^2(yF^2-abx^2F+abcx^3)$。代入 $y=x^4Y-bx^2$ 后二、三次项均消失。在另一端代入 $x=t^4,y=a+ct^4+t^5Y$ 后第 20 次项为 $aY^4$。因此原第 39 格在四旋父上成为第 11 格的带权矩。[AtlasDirected](../J2/ThreeEightyFour/AtlasDirected.lean) 由 `Stage.directed` 得 $\sum t u(t)=0$，与原矩联立，`Stage.two_doubles` 排除图 7。

图 8 可省去带权矩。[AtlasTripleOrbit](../J2/ThreeEightyFour/AtlasTripleOrbit.lean) 先令 $L=B^2$、$f=A^2$，其中 $A=B(X^4)$。时钟由 $7/8$ 化为 $7/4$，上面的立方律成为 $v_z^3 A'(z)^4=-J/6$。这正是 `GD.OrbitCubic.impossible` 的输入。至此 `Remaining.last_four` 只留下图 9–11 的 $[4,2]$。

## 图 9–11

接续 `Remaining.last_four`。二重轨道在 $11/3$ 终止，四重轨道在宽 1 后分为三重与单份。两条轨道均须保留实际落点和原输出的尺度。

[AtlasRecast](../J2/ThreeEightyFour/AtlasRecast.lean) 的 `recast_pair` 已核验前两次换指标的源项为 $J x^{33} y$。[AtlasQuint](../J2/ThreeEightyFour/AtlasQuint.lean) 与 [AtlasClear](../J2/ThreeEightyFour/AtlasClear.lean) 已核验 `recast_bound`。五次平移 $L$ 满足 $\deg(\beta L^2+x^4 L(x+\eta)+b x^8)\le6$，故原有限轴两变量权重至多 $-1,-4$。代入 `Side.low` 直接给出两个总次界。

### 三个四次式的试算路线

[AtlasRim](../J2/ThreeEightyFour/AtlasRim.lean) 的 `tables` 已证两表总次界及精确雅可比式。[AtlasOrbitMap](../J2/ThreeEightyFour/AtlasOrbitMap.lean) 已证 $T(xy,y^4)=y^E B(x,y)$，其中 $B$ 是 `focus` 表，$T$ 为 `recast`。[AtlasPlaces](../J2/ThreeEightyFour/AtlasPlaces.lean) 核验首列母式的两轨分解。[AtlasForkFour](../J2/ThreeEightyFour/AtlasForkFour.lean) 以二重父的重数给出 `Parent` 指标 2，`Stage.four` 与 `terminal_three` 已核验四重父宽 1 的三加一分裂和三重子再宽 1 的终角。[AtlasTangentMap](../J2/ThreeEightyFour/AtlasTangentMap.lean)、[AtlasDiskPoint](../J2/ThreeEightyFour/AtlasDiskPoint.lean) 用一阶可逆性反推两种局部界。若四重父在 $z$，三重子在 $t$，平移前两格取 $z^4,4z^2t$，覆盖盘里的线性系数为 $z,4z^3$。[AtlasRayBound](../J2/ThreeEightyFour/AtlasRayBound.lean) 与 [AtlasDiskLift](../J2/ThreeEightyFour/AtlasDiskLift.lean) 已验证 `ray_data`、`disk_lift`。在三重方向得到 $i+j\ge 4r,i+2j\ge 7r$ 以及首式 $C\{y^3(y-dx)\}^r$。[AtlasChildren](../J2/ThreeEightyFour/AtlasChildren.lean) 的 `Stage.rays` 已合并这两个局部界，还由单根宽 $7/2$ 和三重宽 1 的终角推出 `front_lift`，子盘的前四行可开平方。[AtlasOrderFour](../J2/ThreeEightyFour/AtlasOrderFour.lean) 用 `PowerRow.order_of_lift` 回传到四重父，并以二重终角 $11/3$ 验证二重父。[AtlasNineOrders](../J2/ThreeEightyFour/AtlasNineOrders.lean)、[AtlasNineLift](../J2/ThreeEightyFour/AtlasNineLift.lean) 已合并三处，`Stage.nine_lift` 返回总次至多八且满足 $x^9\mid P-S^2$ 的平方根，$P$ 在五次平移后的倒序坐标中。[AtlasFrame](../J2/ThreeEightyFour/AtlasFrame.lean) 的 `Remaining.frame` 已将上述结论全部接回末三图，构建和公理检查通过。[AtlasSweep](../J2/ThreeEightyFour/AtlasSweep.lean) 与 [AtlasCorrections](../J2/ThreeEightyFour/AtlasCorrections.lean) 的 `Sweep.correct` 已验。在倒序表记 $P,Q$，由三加一的单根，横向次数在 10 以上必为 4 的倍数。连续减去 $x^8 P Q,x^{16}P^2,x^{24}Q$ 的倍数，把 $Q^2-P^3$ 的横次降至 10。[AtlasAdjust](../J2/ThreeEightyFour/AtlasAdjust.lean)、[AtlasUpdated](../J2/ThreeEightyFour/AtlasUpdated.lean) 的 `Frame.updated` 已验。用 $P+t x^{16}, Q-e x^8P-l x^{24}$ 实现这三项修正，两张表的雅可比、支撑、首式和九行平方根保留。

[AtlasDegree](../J2/ThreeEightyFour/AtlasDegree.lean) 以首列在 $0$ 的重数和横次上界推出范数总次至多 20。[AtlasNormRow](../J2/ThreeEightyFour/AtlasNormRow.lean)、[AtlasExactRow](../J2/ThreeEightyFour/AtlasExactRow.lean)、[AtlasNorm](../J2/ThreeEightyFour/AtlasNorm.lean) 证明等号。记 $D=X^3(X-d)$，横次 10 行满足 $8D^2g'-10g(D^2)'=k D^3$，其中 $k\ne0$。齐次解在 $d$ 处阶数将为 $5/2$，故解唯一。显式解正比于 $X^4(X-d)^2(128X^4-64dX^3-16d^2X^2-8d^3X-5d^4)$。其次数 10 强制范数总次达到 20，首式正比于 $\{X^2(X+c_T)(X+c_T-c_D)\}^5$。`Frame.normal` 构建与公理检查通过。

[AtlasCut](../J2/ThreeEightyFour/AtlasCut.lean)、[AtlasPieces](../J2/ThreeEightyFour/AtlasPieces.lean) 的 `Frame.pieces` 已验。未归一化时写 $P=S^2+2x^9U,\ 2Q=2S^3+6x^9SU+3x^{18}V,\ U^2-SV=x^9D$。总次至多 $8,7,6,5$。利用
$$
4(Q^2-P^3)=x^{27}\{4U^3-12S^2D+x^9(9V^2-36UD)\}
$$
得 $x=0$ 的首列满足 $U_0^2=S_0V_0,\ U_0^3=3 S_0^2 D_0$，花括号的横向消失阶至少 11。

[AtlasBand](../J2/ThreeEightyFour/AtlasBand.lean)、[AtlasOrders](../J2/ThreeEightyFour/AtlasOrders.lean)、[AtlasCore](../J2/ThreeEightyFour/AtlasCore.lean) 证明四式沿 $i+j$ 消失阶至少 $4,3,2,1$。若 $U_3=0$，则 $D$ 消失阶至少 3，范数的十次首式将被 $X^6$ 整除，与显式解矛盾。[AtlasRatioRows](../J2/ThreeEightyFour/AtlasRatioRows.lean)、[AtlasAligned](../J2/ThreeEightyFour/AtlasAligned.lean) 的 `Pieces.aligned` 已验。横向首行和总次首列都有 $XU=eS,\ XV=eU,\ 3XD=eV$。由立方关系，非零根的重数足以迫使 $S\mid XU$。比较相交系数可知两组的 $e\ne0$ 相同。

[AtlasAcross](../J2/ThreeEightyFour/AtlasAcross.lean) 给出 $i+2j$ 消失阶至少 $7,5,3,1$。[AtlasLight](../J2/ThreeEightyFour/AtlasLight.lean) 已将二重父宽 $11/3$ 的界保存在 `Frame.far`，配方后仍保留。[AtlasQuartic](../J2/ThreeEightyFour/AtlasQuartic.lean) 证明 $S^4=3P^2+6S^2P-8SQ-12x^{27}D$。若 $x$ 阶 $u$，$P,Q$ 阶至少 $2l,3l$，且 $27u>4(l-1)$，则 $S$ 阶至少 $l$，$U,V$ 阶至少 $2l-9u,3l-18u$。

[AtlasSpot](../J2/ThreeEightyFour/AtlasSpot.lean)、[AtlasSites](../J2/ThreeEightyFour/AtlasSites.lean) 用局部坐标的雅可比单位把两处换元接回折叠表。`Frame.axis` 给出原轴权 $(1,4)$，`Frame.double` 给出二重父权 $(3,11)$。[AtlasSiteOrders](../J2/ThreeEightyFour/AtlasSiteOrders.lean)、[AtlasTwelfth](../J2/ThreeEightyFour/AtlasTwelfth.lean) 分别给出 $S,U,V$ 下界 $7,5,3$ 和 $21,15,9$。二重处雅可比单位迫使范数真阶 132。若 $V$ 阶至少 13，则 $S,U$ 阶至少 $22,17$，故 $D$ 阶至少 7。由于 $7\notin 3\mathbb N+11\mathbb N$，$D,U$ 阶至少 $8,18$，从而范数阶至少 133，矛盾。`Pieces.nonvanishing` 已验。

[AtlasChainData](../J2/ThreeEightyFour/AtlasChainData.lean) 归一化 $U=eI,V=e^2 M$，以下 $D$ 也除以 $e^2$，即 $I^2-SM=x^9D$。记 $Z=S-yI$。[AtlasDifference](../J2/ThreeEightyFour/AtlasDifference.lean) 说明 $Z=xR$，且 $R$ 总次至多 7、沿 $i+j$ 阶至少 4。[AtlasAxisOrder](../J2/ThreeEightyFour/AtlasAxisOrder.lean) 和 [AtlasSecondPower](../J2/ThreeEightyFour/AtlasSecondPower.lean) 得 $R$ 首列有 $0,-c_T,c_D-c_T$ 三个零点，阶数至少 $4,2,2$。在原轴的临界等号情形，$S_7^2=-2U_5$ 而右侧次数至多一，迫使两者都是常数。于是 $x^2\mid Z$，用两次行列式关系可写
$$
 I-yM=x^2T,\qquad S-2yI+y^2M=x^4X_0,\qquad T^2-X_0 M=x^5D .
$$
`ChainData.descend` 构建和公理检查通过。

[AtlasReduced](../J2/ThreeEightyFour/AtlasReduced.lean)、[AtlasTwoEnds](../J2/ThreeEightyFour/AtlasTwoEnds.lean)、[AtlasQuarticHead](../J2/ThreeEightyFour/AtlasQuarticHead.lean) 的 `Frame.reduced` 和 `Reduced.heads` 已验。以下用 $z=c_T,v=c_D$ 表示常数，$F=X_0,N=T$ 表示所得四次和五次余式。两者沿 $i+j$ 阶至少 2，首列在 $x=0$ 满足
$$
 F_0=k^2 X^2(X+z)^2,\quad N_0=kX^2(X+z)^2(X+z-v),\quad M_0=X^2(X+z)^2(X+z-v)^2.
$$
由二重处 $V$ 不能到 13 阶得 $F_0(v-z)\ne0$，故 $k\ne0$。原轴上 $S,I,M,F$ 各至少 $8,7,6,2$ 阶。

原轴上的五次项和四次余式的精确阶已由 `Reduced.axial_f_exact` 核验。`Reduced.quadratic` 给出三个二次行的公因子 $X(X-d)$。`Reduced.bend` 取 $R=-(y+z-v)/\kappa+\rho x$，构造 $xY=N+RF$ 和 $x^2 V=M+2RN+R^2F$。`Bend.det` 给出 $Y^2-FV=x^3D$，`Bend.shift` 仍允许变动 $\rho$。

[AtlasBendRows](../J2/ThreeEightyFour/AtlasBendRows.lean) 已核验 $Y,V$ 总次至多 4 且阶至少 2。若 $Y$ 首列为零，则 $x^2\mid V$，$(Y/x)^2-F(V/x^2)=xD$ 在原轴使 $Y/x$ 消失，迫使 $F$ 阶至少 3，与精确阶矛盾。`Bend.nonzero` 对所有平移均成立。`Reduced.trim` 消去 $Y_2$ 的二次项，`Bend.forms` 给出 $Y_0=lX^3(X+z),\ V_0=(l/\kappa)^2X^4,\ l\ne0$。

[AtlasDetEdges](../J2/ThreeEightyFour/AtlasDetEdges.lean) 已用同一个三次关系确定 $D_0=(e/3)X(X+z)^2(X+z-v)^2$ 和 $D_1=(e/3)z^2(z-v)^2(X-d)$。由 $F_2=\kappa^2 z^2 X(X-d)$ 和 $Y_2$ 次数至多一，[Bend.rows](../J2/ThreeEightyFour/AtlasDetRows.lean) 得到 $Y_2=t(X-d),V_2=t^2/(\kappa^2z^2),-dt^2=(e/3)z^2(z-v)^2$，其中 $t\ne0$。

[AtlasReversePair](../J2/ThreeEightyFour/AtlasReversePair.lean)、[AtlasReverseRows](../J2/ThreeEightyFour/AtlasReverseRows.lean) 已核验 $s=1/x,Z=y/x$ 后的恒等式。按各自上界倒回，$R=-(Z+(z-v)s)/\kappa+\rho$，$N=Y-RF,M=V-2RY+R^2F,I=N+ZM,S=F+2ZN+Z^2M,D=Y^2-FV$。由 $[p,q]=-3e^2([S,D]-e[I,M])$，括号里的总次至多 5。

[Bend.faces](../J2/ThreeEightyFour/AtlasFaces.lean)、[scale_exists](../J2/ThreeEightyFour/AtlasScalars.lean)、[Faces.normalize](../J2/ThreeEightyFour/AtlasNormalFaces.lean) 已核验七个首式及归一化。取旧变量 $s=a x-(d/z)y,Z=d y$，其中 $a=-\kappa/(d(z-v))$，令 $c=-(z-v)^2/(\kappa^4 z^2)$。按 $c,dc,d^2c,d$ 缩放 $F,Y,V,R$，按 $c,dc,d^2c,d^2c^2$ 缩放 $S,I,M,D$。则 $w=-t/(\kappa^2z^2),\ 3w^2d=e c,\ q=d v/(z(z-v)a),\ b=d^4 c l z a$，其中 $w,q,b$ 均非零。$R$ 变为 $x+qy+d\rho$。三个四次首式为 $-x^2y^2,bxy^3,-b^2y^4$，横向二次行依次为 $y(1-y),w(y-1),-w^2$，$D$ 的五次首式为 $-w^2 y x^2(x+qy)^2$。

[Brackets.rescale](../J2/ThreeEightyFour/AtlasBrackets.lean) 与 [Remaining.quartics](../J2/ThreeEightyFour/AtlasQuartics.lean) 已从末三图推出同一组四次式。记 $R=x+qy+e_0$。$M=V-2RY+R^2F,I=Y-RF+yM,S=F+2y(Y-RF)+y^2M,D=Y^2-FV$。$[S,D]-3w^2[I,M]$ 总次至多 5，七个首式如上。

[Quartics.pin](../J2/ThreeEightyFour/AtlasSlide.lean) 已平移 $x$ 消去 $F$ 的 $xy^2$ 项。[Remaining.grid](../J2/ThreeEightyFour/AtlasGrid.lean) 已将余下的系数列为 24 个标量。`Grid` 与下述脚本改用 $s,z,l$ 记这里的 $x,y,b$。令 $F$ 的 $x$ 项常数为自由参数 $a$。

[生成器](../tools/certificates/generate384_quartics.py) 给出逐项核验的展开。[AtlasLeadingTable](../J2/ThreeEightyFour/AtlasLeadingTable.lean) 已由行列式顺次解出十二个标量。四张表和十三个雅可比方程分别在 `AtlasPlaneTables`、`AtlasEntryTables` 与五个 `AtlasRead*` 文件中核验。雅可比 $(6,1)$ 格是 $13 w^2(a+2w+1)$。

[Grid.Valid.eight](../J2/ThreeEightyFour/AtlasEightScalars.lean) 已用雅可比的 $(6,1),(6,4),(1,9),(1,8),(4,6)$ 解出 $a,j,g,n,v_0$，换 $b=v+2w+1,i=u-h-l+ew$，得到 [EightRows](../J2/ThreeEightyFour/AtlasEightRows.lean)。其中 $q,w,l\ne0$。

[末端生成器](../tools/certificates/generate384_eight.py) 用加权次数 34 的整系数恒等式替代[早期结式试算](../tools/certificates/explore384_quartics.py)。在权 $(1,2)$ 下，三个双次数为 $(20,8),(21,9),(12,5)$ 的[二元式](../J2/ThreeEightyFour/AtlasObstructions.lean)的多项式线性组合等于 $N v^2(v-1)^4 w^4(v^2-4w-1)^3$，$N$ 是非零正整数。模素数仅用于选择子矩阵，实际证书是整系数恒等式。[Grid.Endgame.impossible](../J2/ThreeEightyFour/AtlasIdentity.lean) 已通过内核和公理检查。

[AtlasCramer](../J2/ThreeEightyFour/AtlasCramer.lean) 以 $U=u^2$ 为新变量，把两对角和四个第五行系数化为六个分子恒等式，共同分母为 $80v(v-1)(v^2-4w-1)^2$。所有等式均不要求分母非零。[EightRows.regular](../J2/ThreeEightyFour/AtlasExceptional.lean) 排除两个特例。若 $v=0$，有 $w=5/52$，其余方程化为 $U$ 的三个二次式。若 $v=1$，有 $w=-32/35$，余下三个二次式改用 $q$。两种情形均由常数线性组合得 $1=0$。若 $v^2-4w-1=0$，第二个对角方程迫使 $v=0$。

[AtlasHomogenized](../J2/ThreeEightyFour/AtlasHomogenized.lean) 先将 $(4,3),(4,2)$ 和 $U=u^2$ 齐次化，再由 [AtlasBridges](../J2/ThreeEightyFour/AtlasBridges.lean) 代入六个分子。分母非零时可消去公共因子，得到三个二元式。整系数恒等式与非零条件一起推出矛盾。[Atlas](../J2/ThreeEightyFour/Atlas.lean) 将这个结论应用于图 9–11，再合并已经排除的其余十二图。两条定理 `EightRows.impossible` 与 `track25` 的公理检查均只给出 `propext`、`Classical.choice`、`Quot.sound`。
