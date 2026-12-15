# 295 至 299 次的核验

[主定理](../J2/Degree299.lean)证明特征零代数闭域上的 `J2.jc2_le_299`。[独立检查](../Checks/Degree299.lean)只以次数界和非零常数 Jacobian 为条件。由[区间筛选表](../J2/TwoNinetySeven/Table.lean)，只需排除次数对 $(198,297)$ 的三条路径。

## 从 $(81,18)$ 到 $(33,12)$

[第一条路径](../J2/TwoNinetySeven/First.lean)有一条斜率为 8 的中间边。沿这条边，只有重数 12 的中心可能贡献所需的留数，其余重数之和等于 6。[传递定理](../J2/Eightfold/Link.lean)在该中心处使用已有的八重角判据，给出水平行原函数极阶至多为 3。由于 $3\cdot18<81$，这与[单中心极阶界](../J2/Residue/Ceiling.lean)矛盾。

## $(72,27)$ 的二十四重角

[唯一分裂](../J2/EightCycles/Stage.lean)发生在斜率 $1/3$，得到八组三旋。二十四个单根都在 $5/2$ 终止。要证第 10 阶留数非零，只须排除子图在第 5 阶相消。设子图的首一位置式为 $f(Z)=L(Z^3)$，其中 $L$ 是八次式。每组三个根的贡献相等。[取轨道代表](../J2/EightCycles/Orbits.lean)后，相消会给出
$$\sum_{L(a)=0} W_a=0,\qquad W_a^2 a^2 L'(a)^3=t\ne 0.$$

对 $L$ 的倒序式应用 [GD 轨道定理](../J2/GD/Jet/FreeOrbit.lean)，得到一个精确到 13 阶的 $2/3$ 次幂展开，伴随式次数至多为 5。由[辅助三次式](../J2/EightCycles/Balance.lean)和[消元](../J2/EightCycles/Label.lean)，伸缩坐标后八次式的系数只依赖 $u^2+3=0$。取 [97 上方且 $u$ 约化为 26 的赋值](../J2/EightCycles/Place.lean)，八次式约化为
$$M=X^8+89X^7+10X^6+2X^5+27X^4+42X^3+17X^2+63X+62.$$

[约化引理](../J2/EightCycles/Reduction.lean)证明了各根仍互异，且同时伸缩后的留数满足 $b_a^2 a^2 M'(a)^3=1$。此处采用 97 和 Frobenius 迭代来处理正文在 79 处检验的符号选择。若留数和为零，[八次线性计算](../J2/EightCycles/Frobenius.lean)从原式和它的七次 Frobenius 迭代推出 $\sum b_a a^k=0$，其中 $0\le k<8$。代入多项式 $M(X)/(X-a)$ 即得 $b_aM'(a)=0$，与[权因子可逆](../J2/EightCycles/Inverse.lean)矛盾。

因此[第 10 阶首次非零](../J2/EightCycles/End.lean)，极阶至多为 $12-10=2$，且 $2\cdot27<72$。

## $(77,22)$ 的一或两个八重根

[求和定理](../J2/Poles/TwoContributors.lean)处理至多两处同重根贡献首项的情形。这里其余各根的重数至多为 3。八重根在 $4/3$ 终止，[终角公式](../J2/Eightfold/AngleLaw.lean)保证每处第 12 阶留数非零。若两处相消，写 $f=(X-a)^8(X-b)^8 M$，则 $\deg M=6$，$u=M(a),v=M(b)$ 必须满足
$$(u^2+v^2)\bigl(343(u^2-v^2)^2+400u^2v^2\bigr)=0.$$

[将两点移到 0 和 1](../J2/TwoEights/Clock.lean)，令 $N=X(X-1)$ 和 $V=2X-1$。由 $3Sf'-11fS'=f$，置 $T=13S/N$，并将 $M$ 的两端值归一成 $1-z,1+z$，可得
$$13VMT+3NM'T-11NMT'=13M,\qquad T=V+N(g+hV+jN).$$
用 $V^2=1+4N$ 展开得到[九个方程](../J2/TwoEights/System.lean)。前五式依次确定 $M$ 的其余五个参数。剩余[四式](../J2/TwoEights/Equations.lean)对 $g,h,j$ 的权 $1,1,2$ 齐次化，加入权一的齐次坐标。相消条件要求
$$(z^2+1)(25z^4+293z^2+25)=0.$$
在 109 上方，$z$ 为整元，剩余值只有 $\pm 3,\pm 33,\pm 36$。交换两端可改变符号。[加权约化](../J2/Check/Parameter.lean)保持这个参数并保证至少一个正权坐标非零。对三个代表，[幂证书](../J2/TwoEights/NoPair.lean)逐个迫使所有正权坐标为零，因而排除了相消。

[最后一条路径](../J2/TwoEights/End.lean)的极阶遂至多为 $15-12=3$，且 $3\cdot22<77$。三条路径都与水平行的次数不等式冲突。

## 复核

`lake build`、`lake env lean Checks/Degree299.lean` 和 `lake env lean Checks/Axioms.lean` 分别检查全工程、外部陈述与公理依赖。用于生成证书的脚本为 [位置式](../tools/certificates/generate297_positions.py)、[Frobenius 计算](../tools/certificates/generate297_frobenius.py)和[双八重角](../tools/certificates/generate297_pair.py)。Lean 从原始方程核验所有证书，构建时无需运行这些脚本。
