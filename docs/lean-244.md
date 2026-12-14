# 243 至 244 次证明导读

[筛表](../J2/TwoFortyThree/Table.lean)留下 $(162,243)$ 的两条路径。[总定理](../J2/Degree244.lean)通过 [afterNine 的完备性](../J2/Eightfold/Screen.lean)接回所有闭合路径。[独立检查](../Checks/Degree244.lean)从雅可比行列式恒等于非零常数推出代数自同构。

## 中间边

[第一条路径](../J2/TwoFortyThree/Bridge.lean)穿过方向 $(13,3)$，由高度差读出质量 $3$。把下层的八重角留数传回中间边后，第 49 项迫使极点阶数至多为 $3$。唯一水平要求的严格界与 $3\cdot18<63$ 发生冲突。

## 高度 21 的母钟

[第二条路径](../J2/TwoFortyThree/Double.lean)有一个或两个八重根。若只有一个，终角振幅非零，直接用单中心判据。若有两个，先证留数不相消，再应用轴向次数界和共同平方条件。两次均用下列径向母钟。

将母多项式写成 $H^8M$，其中 $H=(X-a)(X-b)$，$\deg M=5$。从母钟中[除去不同根的乘积](../J2/Eightfold/Pair.lean)得到七次多项式 $G$ 和
$$(13H'M-HM')G-3HMG'=1.$$

[二点换元](../J2/TwoRoots/Binary.lean)把 $n$ 次多项式 $F$ 送到 $(1-x)^n F((a-bx)/(1-x))$，常数项和最高项分别是 $F(a)$ 与 $(-1)^nF(b)$。Lean 在多项式环内证明乘法、次数界及链式法则。将变换后的 $M,G$ 各自归一到常数项 $1$，仍用原字母表示。[换元后的方程](../J2/Eightfold/Binary.lean)为
$$13MG-x(M'G+3MG')=13(1-x)^{12}.$$

## 两端相消的排除

[求和公式](../J2/Eightfold/Cancellation.lean)和[端点比值](../J2/Eightfold/Opposite.lean)表明，若相消，则 $z=[x^5]M$ 满足
$$(z^2+1)(343(z^2-1)^2+400z^2)=0.$$
令 $u=-[x^7]G$，最高行给出 $zu=1$。将各系数的权取为它到较近端点的距离。[赋值约化](../J2/Eightfold/Five/Lift.lean)保留非零坐标，且 $z,u$ 都是单位。在特征 37 中，$z$ 只可能为 $6,10,11,26,27,31$。从两端各消去三行，只剩中间五行。[六组证书](../J2/Eightfold/Five/Exclude.lean)逐次迫使所有正权坐标为零，给出矛盾。可用[生成器](../tools/certificates/generate243.py)重算组合。

## 平方条件的排除

不相消后，原局部表两个输出的横向次数分别至多为 $6,9$。[共同平方恒等式](../J2/Eightfold/Paired.lean)把轻根因子写成相差 $H^2$ 的常数倍的两个因子的乘积，次数分别为 $1,4$。[同一换元](../J2/Eightfold/Factored.lean)给出
$$M=(1+Ax)\big((1-x)^3(1+Ax)+Dx^2\big).$$

[有理消元](../tools/certificates/square243.py)先去掉七个辅助系数，再以 $A,D$ 的权 $1,2$ 在权 $15$ 求单位等式。将组合代回十二行，得到 [374 项的整数证书](../J2/Eightfold/Five/Identity.lean)。内核检查这些行的组合为非零常数，因而[这种因式形状不可能成立](../J2/Eightfold/Five/Factor.lean)。
