# 210 至 215 次

[区间定理](../J2/Degree215.lean)从 210 至 215 次只筛出三条路径，都在 210 次。下文的阶数和次数均指所用局部坐标。

## 三重根和九重根

* $(84,210)$ 的非零重数列是 $(3,2)$。[三重根证明](../J2/TwoTen/Triple.lean)在反向次数 46 处用整列消失定理。这个位置只有三重根有贡献。其终角的斜率为 $23/5$，常括号方程给出的贡献非零。
* $(140,210)$ 有一个九重根，其余根的重数至多为 3。在斜率 $3/2$ 的终角，分别对 $B$ 和 $W^2 B$ 除以 $A$。[两次长除](../J2/TwoTen/Nine/Division.lean)和括号方程说明所需的[两个余项](../J2/TwoTen/Nine/Sixth.lean)都非零。[第一次](../J2/TwoTen/Nine/Column.lean)给出 $Q/P$ 的 15 阶留数非零。[等号情形](../J2/Poles/EqualityCap.lean)允许剪切后把两列的总次数定为 28 和 42。再取沿九重根中心的测试式 $(y-z-\alpha x)^2$，18 阶应有非零项，其总次数 $18+27=45$ 超过 $42+2$。

## 十重根的两张表

$(126,210)$ 对应正文“210的源、边界及取余”。把十重根移到零，母式成为 $Y^{10}(Y+z)^2$。[半格分裂](../J2/TwoTen/Ten/Split.lean)在 $x=s^2,\ Y=sW$ 后给出 $b,-b$ 两个五重中心，各自在新格的 $1/3$ 终止。[五重角](../J2/TwoTen/Ten/Angle.lean)的非消失条件和两个中心的对称性给出 [$Y P^2/Q$ 的七阶留数非零](../J2/TwoTen/Ten/Local.lean)。[外侧的 GD 矩估计](../J2/TwoTen/Ten/Diagonal.lean)和[反向次数界](../J2/TwoTen/Ten/Reverse.lean)给出统一的[支撑不等式](../J2/TwoTen/Ten/Support.lean)。两个中心之差记为 $\delta$，这一步也容许 $\delta=0$。

对 $r=3,5$ 分别取 $E=6r$，把这一列记作 $P$。第一张表为
$$
D(t,Y)=t^E P(1/t,Y),\qquad F(x,Z)=D(\delta x+x^2Z,1/x).
$$
[换元](../J2/TwoTen/Ten/Transform.lean)逐项证明所得表达式是多项式。[重端](../J2/TwoTen/Ten/HeavyFace.lean)使用上述两个五重根的界，[轻端](../J2/TwoTen/Ten/LightSlope.lean)用 GD 消失估计和首行的重数限制到达三阶。归一 $b^2$ 后，第二张表取
$$
T=(Z-1)^{-1},\qquad x=c+aT+mT^2+wT^3.
$$
[两列](../J2/TwoTen/Ten/Table.lean)对 $(T,w)$ 的次数至多为 $(3,6),(5,10)$，源为 $Jx((1+T)x+\delta T)$。在 $u=1/T$ 处反转，加入缩放参数 $e$，得到[完整的局部方程](../J2/TwoTen/Ten/Form.lean)
$$
\operatorname{localJac}_{3,5}(P,Q)=Jp((1+eu)p+\delta e^2u^3),
\qquad p=w+mu+au^2+cu^3.
$$
[高端](../J2/TwoTen/Ten/Boundary.lean)与[低端](../J2/TwoTen/Ten/Infinity.lean)的边界条件分别以权 $(2,1)$ 和 $(3,1)$ 的支撑界保留。

## 模 37 的消元证书

[首行](../J2/TwoTen/Ten/Head.lean)反转为次数 5、8 的两个多项式，应用纯角的好约化定理使 $J$ 在特征 37 仍非零。[剪切](../J2/TwoTen/Ten/Affine.lean)消去 $M_6$，去掉两列的常数。在[加权约化](../J2/TwoTen/Ten/Reduction.lean)中，$e,\delta,m$ 的权为 1，$a,c$ 的权为 2、3，$u^i$ 层的系数权为 $i$。至少一个正权坐标在剩余域仍非零。

取第一列反转后的首行 $f=1+f_1t+\cdots+f_5t^5$。[首行括号系数比较](../J2/TwoTen/Ten/Missing.lean)利用 $f_5\ne0$ 排除 $f_1=0$。再缩放至 $f_1=1$。[纯角消元](../J2/TwoTen/Ten/Shape.lean)给出 $f_3$ 的 29 次关系和其余系数的多项式表示。在相应的商环上[同时恢复](../J2/TwoTen/Ten/Initial.lean)第二列首行及 $J$，无需判定 29 次式的不可约性。

这里保留完整的三阶源方程，将 $c$ 也作为未知量，无需另证正文的 $c(m+a)=-a(a+\delta)$。把[源与边界条件](../J2/TwoTen/Ten/Rows.lean)按权编成系数行。[前三层](../J2/TwoTen/Ten/Layers.lean)留下关于 $e,\delta,m$ 的一个二次关系和五个三次关系。乘到五次，[线性组合](../J2/TwoTen/Ten/Death.lean)给出 $e^5=\delta^5=m^5=0$。最后两层线性方程使所有正权坐标消失，与[约化的非消失条件](../J2/TwoTen/Ten/End.lean)矛盾。

[纯角脚本](../tools/certificates/corner210.py)与[分层脚本](../tools/certificates/generate210_layers.py)提供组合系数。[Lean 检查器](../J2/Check/PackedStage.lean)验证每条恒等式，包括除以 29 次关系得到的商。为加速卷积，[打包算法](../J2/Check/Packed.lean)用非负系数和控制进位，再逐位验证模 37 的整除性。脚本、外部计算库和枚举结果均不进入定理假设。
