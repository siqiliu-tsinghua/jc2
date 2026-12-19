# 273 至 278 次证明导读

[主定理](../J2/Degree278.lean)和[独立检查](../Checks/Degree278.lean)把最小反例的较大次数下界提高到 279。[角表](../J2/TwoSeventyThree/Cases.lean)有 20 项，[路径表](../J2/TwoSeventyThree/Table.lean)有 8 项，下文按路径表编号。

## 275 次

[第 1 条](../J2/TwoSeventyThree/First.lean)为 $(200,275)$ 的三重根。在斜率 $13/8$ 处用倾斜的线性权检验 $Q^6/P^8$。若 $R$ 为 $XB^6$ 模 $A^8$ 的余式，则留数给出 $[X^{191}]R=0$。由 GD 缺项定理得到压缩后小多项式的一次项为零，与[五行递推](../J2/TwoSeventyThree/Triple.lean)和首项次数矛盾。

[第 2 条](../J2/TwoSeventyThree/Pairs.lean)为 $(165,275)$ 的二重根，第三个矩用二次权。它与第 5、7、8 条共用下文的二重根判据。

[第 3 条](../J2/ShortNine/End.lean)为 $(110,275)$ 的九重根。沿用 220 次的无共振结论、九行关系和前缀二次式。在特征 31 的剩余域中，三组多项式的根阶 $i,j,k$ 满足 $5i\equiv2j\equiv k\pmod{31}$。每个支点耗费 $2i+j+k\ge19$，总量至多 54，故至多有两个支点。[形状分类](../J2/ShortNine/Shapes.lean)后，对三种形状逐一验证单位理想证书。[生成脚本](../tools/certificates/generate275_nine.py)只用于找证书，[核验](../J2/ShortNine/Verify.lean)在 Lean 内完成。

## 276 次

[第 4 条](../J2/TwoSeventyThree/Eleven.lean)为 $(207,276)$ 的十一重根。它和 228 次共用[参数化的十一重根证明 `Full.impossible`](../J2/TwoTwentyEight/First.lean)。由第一次非零留数控制外侧界，第三个矩消失又迫使尾部导数为零，与素数 19 的母钟判据矛盾。

## 二重根的统一处理

[二重根判据](../J2/DoubleTests/Exclude.lean)在全覆盖上对每个二重根使用同一三次方关系。若有单根且总次数小于 $3(l+1)$，则前 $l$ 个矩消失就能排除二重根。[第 8 条](../J2/TwoSeventyThree/Pairs.lean)直接取四个低次权。[第 5、7 条](../J2/TwoSeventyThree/Wide.lean)需要八个和七个矩。[反向宽度界](../J2/DoubleTests/Reverse.lean)控制反向各根处的展开，由此[构造检验权](../J2/DoubleTests/Width.lean)，使另一端的留数消失。

## 273 次的四重根

[第 6 条](../J2/TwoSeventyThree/Sixth.lean)与第 5 条同处 $(182,273)$ 的高度 26 图。在 $P$ 上加 $dX^{26}$ 保持 Jacobian 等式。[轻根处的一阶展开](../J2/LightJet)确定可用的 $d$，再用旋转对称性同时处理同一轨道上的五个轻根。[三个权](../J2/FiveQuad/Weights.lean)在同一终角上给出三个零留数。

[终角计算](../J2/FourAngle/Moments.lean)用 $\deg(A^3-B^2)=5$ 和带余除法把这三个条件化成低次多项式关系，最后要求一个四次式为平方。它在非零常数值处有三阶接触，与其平方根至多二次矛盾。
