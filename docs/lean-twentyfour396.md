# 396 次第 30 条的排除

[区间表](lean-398.md)第 30 条对应次数对 $(297,396)$。[`J2.ThreeNinetyEight.track30`](../J2/TwentyFour396/End.lean) 已从路径见证推出矛盾，并由 [Last](../J2/ThreeNinetyEight/Last.lean) 接入 [404 次主定理](lean-404.md)。原路径的标记重数是 24，分裂后只需考虑三旋的 $[7,1]$。

建议先读 [End](../J2/TwentyFour396/End.lean) 的 `Stage.exclude`。证明中的三个输入来自同一组换元参数。

1. [Reduce](../J2/TwentyFour396/Reduce.lean) 排除八个单轨道。[Frame](../J2/TwentyFour396/Frame.lean) 保留两端的支撑界，[Sites](../J2/TwentyFour396/Sites.lean) 把七重位和轻位分别归一为 $1,w$，并选定 $w$ 化为 4 的剩余特征 43。
2. [Heavy](../J2/TwentyFour396/Heavy.lean) 从七重位读出三层方程。[ContactRead](../J2/TwentyFour396/ContactRead.lean) 在零位和轻位构造模 $t^6$ 的立方根，并保留二阶接触中的 $D$。
3. [Double](../J2/TwentyFour396/Double.lean) 给出远端次数上界。[Centre](../J2/TwentyFour396/Centre.lean) 在有限轴选取共同中心，满足 $d^2(l+v)=l(d(h-2l)+D)$。[Degrees](../J2/TwentyFour396/Degrees.lean) 和 [Quadratic](../J2/TwentyFour396/Quadratic.lean) 将五个二次界和接触条件合为边界方程。

[SevenClose](../J2/TwentyFour396/SevenClose.lean) 用模 43 证书排除这组方程。下文先给坐标记号和三阶消元，再按路径说明各项输入。前两节省略非零缩放常数，精确倍率见[三层源的读取](#三层源的读取)和[七重位接入三层方程](#七重位接入三层方程)。

## 坐标与次数界

设父层局部表为 $U,V$，重数 24 的非零中心为 $\beta$。在平移 $y\mapsto\beta+y+rx$ 后记作 $p,q$。
把三旋重位缩到 1，轻位记作 $w$，$e=1-w$，$\epsilon=s-1$，$H=s(s-w)\epsilon^7$。
先写简化坐标
$$
  y=1/X,\qquad t=1/x=X(sX^2-hX-D),\qquad
  Z=y/x+r=sX^2-hX-D+r
$$
在这个记号下考察 $A=x^{-27}p, B=x^{-36}q$ 的 $X$ 的 9 次项和 12 次项，分别为 $H^3,H^4$，源为 $\kappa X^2(sX^2-hX-D)$。实际证明对小表使用下列支撑界。

* 父层与有限轴的支撑界给出 $p(0,y)=y^{72}(y+\beta)^9$ 和九根的共同中心 $X_c=C+\lambda/s+\mu/s^2+O(s^{-3})$，其中 $C^2\mu=\lambda(C(h-2\lambda)+D)$。这来自 $Z+\beta t=r+(1-X/C)(sX^2-hX-D)$，其中 $C=-1/\beta$，$r=C\lambda$。早先草稿漏掉了 $D$。具体所需是平移后第 $j$ 项的 $s$ 次数至多 $27-3j$。
* [Forward](../J2/TwentyFour396/Forward.lean) 和 [Backward](../J2/TwentyFour396/Backward.lean) 由正向第 18 项得到反向第 37 项非零。它确定反向重数的两种可能，随后用来证明 $X=0$ 处的正则性。
* 在 $T=1/X$ 处，令 $P=T^9 A$。七重位使 $[T^i]P$ 含因子 $\epsilon^{21-3i}$。轻位作 $s=w+u+aT+bT^2$ 后，前 3 项被 $u^3$ 整除，第 3 至 5 项被 $u^2$ 整除。零位作 $s=u+hT+DT^2$ 有同样界。分别需要轻位斜率 $8/3$ 与 $t$ 有限时的代入。

## 三阶比较的记号

参考原稿 5.85 的前三层。令 $J=s(s-w)/e$，$\sigma=\epsilon m$，$d^3=Jm^2$，$m+\epsilon m'=s J^{-5/3}m^{35/3}$，$m(0)=d(0)=1$。
令 $F$ 为七重位的七次末表，$Y_i=[u^i]F^{1/3}$，$Y_0=1$。末表的 $4/3$ 次幂在 10 到 15 次均为零。
形式开方 $R=P^{1/3}$，$R_0=H$。由两处低阶整除性，$R_i$ 在 0 和 $w$ 到 $i=5$ 均正则。
令
$$
  r_i=\epsilon^{3i}R_i/H,\quad
  L=\nu\epsilon+\lambda\epsilon^2+C\epsilon^3,\quad \nu=\mu-\lambda.
$$
**必须平移共同中心**。直接对 $Jr_i$ 使用二次界只在 $i=4$ 自动成立。对 $i=1,\ldots,5$ 应在 $X$ 上先平移 $C+\lambda/\epsilon+\nu/\epsilon^2$，再证明
$$
  J\sum_{j=0}^i {3-j\choose i-j}L^{i-j}r_j
$$
是次数至多 2 的多项式。这里 $i=5$ 的和为 $r_5-Lr_4$。有限轴给出无穷远处的界。零位另给 $R_1(0)=-hH'(0)$。

由原雅可比方程，第一层为零、第二层扣去大表剪切、第三层带源。用以下记号表示模 $\epsilon^4$ 的比较式
$$
 r_i=d^{-i}\left(Y_i+(10/3-i)b_2 Y_{i-1}\sigma^2+
    ((36/11-i)b_3-2h/11)Y_{i-1}\sigma^3\right).
$$
令 $S_i$ 为上面的平移后多项式，$A_i=Jr_i$，$R_i=\epsilon^{7-3i}A_i$（此处 $H$ 也除以 $e$）。零位在二阶还给出
$$
 R_2(-1)+h R'_1(-1)+D(b-1)+h^2(7-8b)=0,\qquad b=(1-w)^{-1}.
$$
这里 $S_1=A_1+3JL$，$S_2=A_2+2LA_1+3JL^2$。用 $S_1(-1)=(1-b)h$ 和二次界，
$S'_1(-1)=2A_1(0)-A'_1(0)-3\nu-2(1-b)h$。二阶条件中的 $R'_1(-1)$ 为
$-4(1-b)h+S'_1(-1)-3(1-b)L(-1)$，$R_2(-1)=-S_2(-1)+2L(-1)(1-b)h$。
代入消去 $D$ 得到 [Boundary.center](../J2/TwentyFour396/Boundary.lean) 的三次式。平移后五个三次系数与零位一次式另给六条线性式（固定 $\nu$ 后）。

## 母位置

已在 [Clock](../J2/TwentyFour396/Clock.lean) 按三旋读取时钟 $-3S$ 的 $uV(u^3)$ 部分，对应下式
$$
 (Z-1)(Z-w)(V+3Z V')-5 Z(8Z-7w-1)V=(Z-1)(Z-w).
$$
[Site](../J2/TwentyFour396/Site.lean) 通过对偶递推读出十二次母位置多项式，改成 $20615w$ 的首一式后用模 107 的 Frobenius 证书证明不可约。[Sites](../J2/TwentyFour396/Sites.lean) 的 `Stage.sites` 已从实际路径得到两个三旋因子 $(X^3-a)^7(X^3-aw)$，$a,w$ 非零，$w\ne1$，并选定剩余特征 43 的赋值环，使 $w$ 化为 4。已编译和复核公理。

## 三阶消元试算

模 43 且 $w=4$，把末表第一项系数归一为 1，六个缺项条件的试算给出以第二项为参数的 56 次多项式，因子次数为 1、4、51。最早的行列式试算只涉及 $D=0$。下面给出保留 $D$ 后的核验证书，不依赖这些试算。

## 变分内核已核验

[Variation](../J2/TwentyFour396/Variation.lean) 使用反序变量 $t$ 和 $\delta=t\,d/dt$，双线性项为
$$
 B_{ab}(p,q)=(a-6)p(12q-\delta q)-(b-8)(9p-\delta p)q .
$$
首层 $B_{00}(f,g)=2k t^{16}$。第 $n$ 变分 $L_n=B_{n0}(p,g)+B_{0n}(f,q)$，令 $\Delta=3fq-4pg$，则
$$
 (14-n)\delta f\,\Delta -6 f\,\delta\Delta+9n f\Delta
    =(14-n)kt^{16}p-3 f L_n .
$$
右边被 $t^{17}$ 整除。在第一、三层，$9n-6i$ 不会为零，故 $\Delta$ 也被 $t^{17}$ 整除。第二层允许 $t^3 f^2$，代回后消去。已证明第一层两表都为零，第二层小表为 $b_2 t(7 f-\delta f)$，第三层小表的 11 倍为 $t((75b_3-6h) f-11b_3\delta f)$。原坐标的三层由 [Layers](../J2/TwentyFour396/Layers.lean) 接入。

接入时可直接用 $D_*=1/d$ 的三阶多项式。原小表按 $J^3 D_*^i$ 提取第 $i$ 项，大表按 $J^4D_*^j$ 提取第 $j$ 项。卷积中 $B_{00}$ 的倍率只依赖 $i+j$，为 $J^7D_*^{i+j}(1-\epsilon(J'/J+3D_*'/D_*)/2)$。当 $i+j=16$ 时前三阶正是 $1+\epsilon$。二阶变分与第一阶倍率相乘后在三阶的贡献为零，需保留 $\sigma^2=\epsilon^2+2m_1\epsilon^3$。

## 已核验三阶换算及开立方

[Units](../J2/TwentyFour396/Units.lean) 和 [Expand](../J2/TwentyFour396/Expand.lean) 直接取 $\epsilon D_*'/D_*$ 的前三个系数 $u,v,w_*$，用 $s.\mathrm{e}j(m,i)$ 表示 $[\epsilon^j]J^m D_*^i$。已证对任意 $b$ 存在三阶归一化且全部交叉项具有预期倍率。[Layers](../J2/TwentyFour396/Layers.lean) 从原坐标的三层行方程、次数及首项推出小表响应。[Root](../J2/TwentyFour396/Root.lean) 的 `Cubic.lift` 从模 $t^6$ 的四行开立方等式读出上面所需的 $Jr_i$ 模 $\epsilon^4$。这里 $p(n)$ 表示第 $n$ 层、以 $t$ 为变量的多项式，$r(n)$ 是立方根对应层，故 $(r(n))_i=[\epsilon^n]Jr_i$。下文从实际路径提取 `Layers`、`Cubic` 和中心平移后的次数界。

## 中心方程的两次齐次化

[Boundary](../J2/TwentyFour396/Boundary.lean) 已证 `Lift.conditions`。[Homogeneous](../J2/TwentyFour396/Homogeneous.lean) 已证 `Conditions.scale`。将末表变量伸缩 $\alpha$，用 $(z,u)=(\alpha\nu u,u)$ 表示平移参数，并令
$$
  x=\mu(\alpha u^2 b_2,\alpha u^3 b_3,\alpha u^3 h,\alpha u^3 C,\alpha u^2\lambda,1).
$$
此处 $\mu$ 为另选的射影倍率。六条线性式和 [Live.center](../J2/TwentyFour396/Homogeneous.lean) 的三次式在模 43 下分别处理 $u=1$ 和 $(z,u)=(1,0)$。

[Modular](../J2/TwentyFour396/Modular.lean) 证明 $b\mapsto14$ 时 $(u,v,w_*)\mapsto(23,38,31)$，并将七个方程全部约化。[Limit](../J2/TwentyFour396/Limit.lean) 的 `Layers.specialize` 使用好约化保住七次、九次和立方根前六项。其输入为 `Layers`、`Cubic`、`Boundary`、`Red O b 14` 及剩余域中七次表一次项非零。输出含两种射影情形的 `Limit` 与一次项为 1 的 `Plate`。全部已编译及复核公理。

## 七次末表的两个分支

[SevenRead](../J2/TwentyFour396/SevenRead.lean) 中 `Plate.first` 由七次项非零和六个缺项推出一次项非零。`Seven.one` 与 `Seven.root` 读出一次项归一为 1 时的缺项和根的前六项。证书由 [generate396_terminal.py](../tools/certificates/generate396_terminal.py) 生成（需要 python-flint），`SevenJets` 复算欧拉递推，`SevenNonzero` 核验一次项为 0 时的 17 步消去。三个模块和公理检查已通过。

## 已核验 56 次参数关系

[SevenParameter](../J2/TwentyFour396/SevenParameter.lean) 的 `Seven.parameter` 从归一化的 `Plate` 得到 $t=F_2$ 的首一 56 次关系与 $Y_1,\ldots,Y_5$ 关于 $t$ 的表达式。`SevenDrops`、`SevenRelations` 共核验 23 次利用 $F_7\ne0$ 的约消。`SevenBatch`、`SevenMatrix`、`SevenPowers` 分块核验由此推出的线性组合，包括 $F_2$ 的乘法和各次幂。结论只需这些关系成立，不用断言存在 56 个不同解。公理复核通过。`SevenCheck` 为后续乘积保留 128 个数位，已核验。随后从 `Live` 读出七行整数系数，按 $(z,u)=(z,1)$ 和 $(1,0)$ 分别消元。

## 模 43 消元完成

[SevenClose](../J2/TwentyFour396/SevenClose.lean) 的 `Layers.exclude` 已在特征零代数闭域上证明 `Layers p q b h k`、`Cubic p r`、`Boundary r b h d l v`、`Red O b 14` 和剩余特征 43 同时成立会推出矛盾。`red_inverse` 将 $w\mapsto4$ 转成 $b=(1-w)^{-1}\mapsto14$。
[SevenRows](../J2/TwentyFour396/SevenRows.lean) 从六条线性式乘 66 后及共同中心三次关系乘 6 后读取整数行。[SevenCharts](../J2/TwentyFour396/SevenCharts.lean) 在无穷远点 $(z,u)=(1,0)$ 推出六个坐标为零，在 $u=1$ 用 $z$ 至多五次的组合推出六个立方为零。对 56 次关系的倍数同检，没有使用因式分解或行列式的外部结论。证书由 [generate396_charts.py](../tools/certificates/generate396_charts.py) 生成。整个消元分支及公理已核验。

## 路径输入的构造

以下从 `Stage.sites` 和 [Frame](../J2/TwentyFour396/Frame.lean) 出发构造 `Layers.exclude` 的全部输入。要点是立方根在 $0,w$ 两处的正则性，以及 $X$ 平移第五项中的 $-Lr_4$。

## 二次界读取和第十八项

[Quadratic](../J2/TwentyFour396/Quadratic.lean) 的 `Quadratic.boundary` 已从五个二次界、两条零位接触条件及含 $D$ 的中心式读出 `Boundary`。[Forward](../J2/TwentyFour396/Forward.lean) 的 `Stage.forward` 已证明 $[x^{18}y^{-1}]U^2/V$ 非零。它在三旋后是第 5 项，轻位无贡献，七重位使用已核验的 `FourHundred.SevenSwitch.test`（七次末表 $2/3$ 次幂第五项非零）。两个模块公理已核验。

反向用 $t=1/x,Z=y/x$，分母、分子分别除以 $x^{108},x^{162}$，无穷远余项第 107 行的第 $162-107-18=37$ 项非零。反向源高度为 $72,108$ 且 $c=-1$。由 `Piece.power_weight` 存在重数至少 72 的分母根。若为 72，`Piece.power_sharp` 直接给出斜率至少 1。若为 108，首次斜率 $a/b<1/2$ 时局部非零项要求 $(b-a)l\ge 72b-108a$，即 $l>36$，然而 $b\ge3$ 且正高各根重数被 36 整除。这排除了提前分裂。

## 两种反向重数

[frame](../J2/TwentyFour396/Frame.lean) 已从原路径同时保留有限轴 $i+3j\ge9r$ 和远端 $i+j\le27r$ 两个界。[Stage.backward](../J2/TwentyFour396/Backward.lean) 把第 18 项转成反向第 37 项，得到 $m=72,108$ 两种选择。[Back.edge72、Back.edge108](../J2/TwentyFour396/Early.lean) 在相应平移后分别证明大表的 $i\le36$ 或 $2i+j\le108$，已按上述不等式排除 $a/b<1/2$。编译、公理复核均通过。再把界转到小表，取另一根或二次轨道处的平移，处理 $s$ 坐标中的最高次数。

## 远端的三种形态已核验

[Exterior](../J2/TwentyFour396/Exterior.lean) 从外侧重数和局部雅可比方程把界转到小表。重数 72 时另一处小表的重数为 27。[Arc](../J2/TwentyFour396/Arc.lean) 在斜率 $1/s$（$s=1,2$）上，用 `Arc.focus` 和 $27\mid2k$ 将该根跟到深度 $3-s$，再截去平移的高阶部分。重数 108 且二次面不分裂时，$2<w_0/w_1<3$ 的非零根至少占四份 27，故可直接到三次面。

[Stage.far](../J2/TwentyFour396/Far.lean) 选出 $r$，使 $p,q$ 的横向次数分别不超过 27、36，小表满足 `Far` 三种形态之一。编译和公理复核通过。换元时先以 $t=1/x$ 取 $t^{9i}p(1/t,T)$，再代 $t=u/T^3$ 并乘 $T^{3i}$（$i=3,4$ 分别代入两张表），最后取 $u=a(1+\epsilon-hT-DT^2)$。三种远端形态依次选取 $(h,D)=(0,0),(-z^2/a,0),(Dc,-z/a)$。以下在此换元下核验小表的 $T$ 次数、两处接触、有限轴共同中心及三层方程。

## 三层源的读取

[Raw](../J2/TwentyFour396/Raw.lean) 的 `Stage.spans` 准备 $i\le9r,3i+j\ge24r$，这里 $r$ 改指 3 或 4。`Span.cover` 给出 $R(\tau Z,Z^3)=Z^{3r}\operatorname{focus}(\tau,Z)$，$R$ 是换元后的未归一化多项式。先前的剪切在三旋坐标中为 $Z\mapsto Z+b\tau^2$。[Source](../J2/TwentyFour396/Source.lean) 的 `panel_source` 允许两张表独立乘以 $\mu,\nu$。代入 $u=a(1+\epsilon-hT-DT^2)$ 后雅可比源为 $J a^2\mu\nu T^{16}(1+\epsilon-hT-DT^2)$。

[Scale](../J2/TwentyFour396/Scale.lean)、[ScaledRows](../J2/TwentyFour396/ScaledRows.lean)、[LayerRead](../J2/TwentyFour396/LayerRead.lean) 已从七重位的 $3i+j\ge7r$、首项 $\epsilon^{7r}(\mathrm{joint}\ b)^r$ 及换元后的源（$-2k=J a^2\mu\nu$）得到 `Layers`。全部编译和公理复核通过。下文由三旋轨道首项和局部斜率证明上述两项输入，同时由有限轴及远端给出的次数、零位和轻位条件。

## 七重位接入三层方程

[Leading](../J2/TwentyFour396/Leading.lean) 的 `Stage.childFace` 把两张表乘以非零常数 $\alpha,\gamma$ 后得到三旋子表。取 $\mu=\alpha(ea^9)^{-3}$、$\nu=\gamma(ea^9)^{-4}$ 后 $T=0$ 的首项符合要求。[Descent](../J2/TwentyFour396/Descent.lean) 用首项可逆把界传回。代 $Z=z+u$、$T=\tau Z$、$\epsilon=Z^3/a-1+hT+DT^2$ 后，$z^3=a$ 时两坐标的首项是 $z\tau,3z^2u/a$。[Heavy](../J2/TwentyFour396/Heavy.lean) 已把七重位处的界、首项、源及非零性合并为 `prepared_layers`，对任意 $h,D$ 得到 `Layers`。编译和公理复核通过。

[Light](../J2/TwentyFour396/Light.lean) 用斜率 $8/3$ 的强制路径取三旋轻位 $z^3=aw$ 处前两项 $u,v$。在 $(T,\epsilon)$ 坐标里相应平移为 $w-1+AT+BT^2$，$A=h+3zu/a,\ B=D+3v/a$。平移后 $3i+8j\ge24$。在零位按 $-1+hT+DT^2$ 平移也有同一界。两处已编译和复核公理。随后把界沿 $T=\epsilon^3 t$ 转到缩放后的表，构造模 $t^6$ 的立方根。

## 立方根到五阶

[Rays](../J2/TwentyFour396/Rays.lean) 给出 $\epsilon^{21} S=P(\epsilon^3 t,\epsilon)$，此处 $S$ 的变量顺序为 $t,\epsilon$，即 `turned (scaled 3 P)`。原来的平移 $c+AT+BT^2$ 在 $c\ne0$ 时改为 $c+A't+B't^2$，其中 $A'=Ac^3,B'=3Ac^2 A'+Bc^6$。支撑界仍为 $3i+8j\ge24$。

[JetCube](../J2/TwentyFour396/JetCube.lean) 和 [LiftCube](../J2/TwentyFour396/LiftCube.lean) 已证明可取多项式 $Q$ 满足 $t^6\mid S-Q^3$，首项为 $J$。若已吻合到 $t^{n-1}$，在上述任一平移后首项有简单零点，故 $i<n,i\le2$ 的各项也都有零点。于是 $n<6$ 时立方的第 $n$ 项至少有双零点。两处互素，余项的第 $n$ 项可除以 $3J^2$。上述结论均已编译和复核公理。

[ContactRead](../J2/TwentyFour396/ContactRead.lean) 的 `root_of_sites` 已将立方根读为 `Cubic` 和 `Contact`。零位的两个平移系数是 $-h,D-3h^2$。结合一阶消元恰好给出带 $D$ 的二阶接触公式。编译和公理复核通过。余下几何条件是远端的 $T$ 次数至多 9，以及有限轴给出的五个二次界和中心关系。

## 远端正则性

[AtPanel](../J2/TwentyFour396/AtPanel.lean) 用有理函数域读出小表
$P(T,\epsilon)=\mu T^9 (u/T^3)^{27} p(T^3/u,T)$，$u=a(1+\epsilon-hT-DT^2)$。
[Outer](../J2/TwentyFour396/Outer.lean) 直接处理三次形态和一次形态。后者 $D=-z/a,h=Dc$，使 $T-zT^3/u-c$ 的次数至多 $-1$。
[Double](../J2/TwentyFour396/Double.lean) 处理二次形态，取 $D=0,h=-z^2/a$，再代 $\epsilon=T(2zY+Y^2)/a-1$ 使 $u=T(z+Y)^2$。于是二次反向表的参数为 $(z+Y)/T,z+Y$。按权 $(1,-1)$ 用平移后的界，再沿首项传回。`Far.cap` 已将三种形态合为某组 $h,D$ 使 $P$ 的 $T$ 次数至多 9，编译和公理复核通过。

令 $X=d+l/\epsilon+v/\epsilon^2+W/\epsilon^3$，$d=-1/\beta$，$r=adl$。取 $d^2(l+v)=l(d(h-2l)+D)$ 后，$a(1+\beta X)((1+\epsilon)X^2-hX-D)+r$ 的 $\epsilon$ 次数至多 $-2$。由有限轴支撑界证明 $X^9P(1/X,\epsilon)$ 的 $\epsilon$ 次数至多 0。乘以 $\epsilon^6$ 得到 $S$ 的倒序表沿共同中心平移后每项次数至多 6，读出立方根的五个二次界。

[Height](../J2/TwentyFour396/Height.lean)、[Centre](../J2/TwentyFour396/Centre.lean) 和 [Finite](../J2/TwentyFour396/Finite.lean) 已证明上面的中心关系和 $X^9P(1/X,\epsilon)$ 的有理函数次数界。具体记 $N=v+W/\epsilon,M=l+N/\epsilon,X=d+M/\epsilon$，$Z=(1+\epsilon)X^2-hX-D$。则 $Z=d^2\epsilon+U+R/\epsilon$，其中 $U=d^2+2dl-hd-D$，$R$ 次数不超过 0。$d^2v+lU=0$ 恰保证 $a(1+\beta X)Z+r$ 的次数至多 $-2$。编译和公理复核通过。

## 五个次数界已核验

[Translated](../J2/TwentyFour396/Translated.lean) 令 $S$ 的次数按 $t$ 计至多 9，$L=v\epsilon+l\epsilon^2+d\epsilon^3$。倒序再平移得到 $(W+L)^9 S(1/(W+L),\epsilon)=\epsilon^6 X^9 P(1/X,\epsilon)$，故每个 $W$ 系数的次数至多 6。[Binomial](../J2/TwentyFour396/Binomial.lean) 和 [Upper](../J2/TwentyFour396/Upper.lean) 读取 $W$ 的 8 至 4 次项，只用到 $S$ 的前六项。各式为修正后立方根系数的立方卷积，第五项修正为 $a_5-La_4$。[Degrees](../J2/TwentyFour396/Degrees.lean) 逐次扣去已知次数至多 6 的项，再用 $\deg(3J^2)=4$ 得到 `Quadratic`。编译和公理复核通过。

## 第 30 条已排除

[End](../J2/TwentyFour396/End.lean) 先以 `frame` 提取两端支撑界，再从同一路径构造三层方程、立方关系和共同中心的边界方程。轻位的参数在剩余域中取值 4，故归一化参数取值 14。调用 `Layers.exclude` 得到矛盾。`J2.TwentyFour396.Stage.exclude` 和 `J2.ThreeNinetyEight.track30` 均已通过编译和公理复核。
