# 384 次第 25 条的十五张图

原路径在 [表](../J2/ThreeEightyFour/Table.lean) 中的次数为 (256,384)。本文用 [AtlasPositive](../J2/ThreeEightyFour/AtlasPositive.lean) 的分支次序。所有子图排完才能给出整条路径的矛盾。

| 图号 | 正角首分及后继 | 已有结果 |
|---|---|---|
| 0–2 | 整宽 1，二十三重与单根 | [AtlasEight](../J2/ThreeEightyFour/AtlasEight.lean) 的 `eight` 已排除 |
| 3–5 | 半步的两个十二重，同轨子钟再分十一与单 | [AtlasDozen](../J2/ThreeEightyFour/AtlasDozen.lean) 的 `no_pair` 已排除 |
| 6–8 | 四旋，分别含一、二、三个二重轨，余为单根轨 | 在 `Remaining` |
| 9–11 | 四旋，一个二重轨与一个四重轨，四重分三与单 | 在 `Remaining`，已核验 `four_list` |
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
