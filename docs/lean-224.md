# 224 次

[区间定理](../J2/Degree224.lean)接续 223 次的结论。用 [Sieve.to224](../J2/TwoTwentyFour/Table.lean) 计算筛选后的路径，六个次数对共留下八条。表中 $k$ 是穿越边上选定的非零重数。

|次数对|$(M,B)$|$k$|排除方法|
|---|---|---:|---|
|$(84,224)$|$(21,7)$|3|[两个三重根](../J2/TwoTwentyFour/First.lean)共用 $7,2$ 覆盖。按角参数分成有理和三次两种，在特征零逐项消元。|
|$(96,224)$|$(24,8)$|5|[普通留数](../J2/TwoTwentyFour/Second.lean)在第 33 项非零。下降到总次数界之后，取线性乘子和二次分母，第 11 项给出矛盾。|
|$(64,224)$|$(24,8)$|6|[半整数分裂](../J2/TwoTwentyFour/Half.lean)后追踪原点四重根。[第 41 和 27 项](../J2/TwoTwentyFour/Third.lean)分别用于下降和排除。|
|$(128,224)$|$(24,8)$|6|把两个不同的终端方向放进[同一张系数表](../J2/TwoTwentyFour/Fourth/Frame.lean)，从[归一化方程](../J2/TwoTwentyFour/Fourth/System.lean)得到[特征零证书](../J2/TwoTwentyFour/Fourth/Certificate.lean)。|
|$(160,224)$|$(24,8)$|6|[两个共轭三重根](../J2/TwoTwentyFour/Fifth.lean)在指定项的贡献相等。单点首项非零，与全局消失冲突。|
|$(168,224)$|$(40,16)$|5|[七重角](../J2/TwoTwentyFour/Sixth.lean)的兼容条件和六个缺项在特征 71 导出矛盾。|
|$(168,224)$|$(42,14)$|6|[提升首一二次式](../J2/TwoTwentyFour/Seventh/Lift.lean)，[中心化六次式](../J2/TwoTwentyFour/Seventh/Center.lean)，最后用[八次幂与下一缺项](../J2/TwoTwentyFour/Seventh/EighthPower.lean)排除。|
|$(168,224)$|$(44,12)$|3|[两或三个三重根](../J2/TwoTwentyFour/Eighth.lean)之外都是单根。用[整列不相消定理](../J2/GD/Triples/End.lean)同时处理。|

## 七重角与后续次数的共用部分

[消去齐次余项](../J2/ThreeFives/Remove.lean)之后，[带权关系](../J2/ThreeFives/Weights.lean)只剩四列。对 $3:4$，取[权 20 行列式](../J2/ThreeFives/Minor.lean)，[约化](../J2/ThreeFives/Reduction.lean)保留七次项非零。将行列式和 $f^{4/3}$ 的第 11 至 16 项写成七个方程，再以七次项为可逆元验证[消元证书](../J2/ThreeFives/Cert/Unit.lean)。[生成器](../tools/certificates/generate224_sixth.py)只提供组合系数。Lean 核对[行列式](../J2/ThreeFives/Cert/Determinant.lean)、[级数](../J2/ThreeFives/Cert/Series.lean)以及每一步等式。

同一穿越边在 $2:5$ 时对应 $(112,280)$。[两个子式](../J2/ThreeFives/Minors.lean)约束首式，结合截断二项式已可[直接排除这条路径](../J2/ThreeFives/Binomial.lean)。280 次全部七条路径的合并见 [284 次定理](lean-284.md)。

运行 `lake build`、`lake env lean Checks/Degree224.lean` 和 `lake env lean Checks/Axioms.lean` 可分别复核总入口、原始表述和公理依赖。接续的十条路径见 [225 至 227 次导读](lean-227.md)。
