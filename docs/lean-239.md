# 234 至 239 次证明导读

[内核验证的筛表](../J2/TwoThirtyFour/Table.lean)留下 $(156,234)$ 的两条路径。二者的输出次数比都是 $2:3$。[总定理](../J2/Degree239.lean)和[外部检查](../Checks/Degree239.lean)使用原来的常雅可比条件。

## 中间边上的八重根

[第一条路径](../J2/TwoThirtyFour/First.lean)经过方向 $(9,2)$ 的正边，质量由高度差确定为 $3$。[跨边引理](../J2/Eightfold/Link.lean)将其接入通用八重角判据。[严格水平界](../J2/Residue/Ceiling.lean)处理水平端可能取等的情形。

## 十七重根的三个主矩

[第二条路径](../J2/TwoThirtyFour/Second.lean)直接到达高度 $21$。由单轨道条件和平移可写母根 $H=Y^{17}T$，其中 $T(0)=u\ne0$，$\deg T=4$。其余各根的重数至多为 $2$。下面在局部表的坐标 $X,Y$ 中计算。

记 $M_{ij}$ 为 $Y^jQ$ 除以 $P$ 的余式中 $X^iY^{41}$ 的系数。终端换元为 $X=t^3,\ Y=tW$，两输出分别除以 $t^{34},t^{51}$。令 $f$ 为终端小输出首式倒序压缩后的归一多项式，$k_i$ 为其常数项为 $1$ 的平方根的第 $i$ 个系数。[留数局部化](../J2/Seventeen/Moments.lean)给出

$$M_{60}=uk_6,\qquad M_{73}=uk_7,\qquad M_{86}=uk_8.$$

[终端系数判据](../J2/Seventeen/Lift.lean)证明 $k_6k_7\ne0$。更一般地，若 $7\nmid a,\ 7\nmid b,\ 7\mid c$，则

$$a k_6k_8+b k_7^2+c f_1k_6k_7\ne0.$$

这个带混合项的版本使后续只需两阶变分。证明在特征零下分别处理[第六项](../J2/Seventeen/Sixth.lean)和[第七项](../J2/Seventeen/Seventh.lean)，再利用[除以七的 Euler 方程](../J2/Seventeen/Divided.lean)与[约化后的形状](../J2/Seventeen/Shape.lean)控制各项的相对阶数。

## 外侧极点与两阶变分

[外侧方向](../J2/Seventeen/Outside/Angles.lean)的重数都是六的倍数。经过[整数剪切](../J2/Seventeen/Outside/Lower.lean)，只需考察小斜率界及 $1,1/2,1/3,2/3,2/5$。对权 $(b,a)$，取 $E=42a-12b,\ \lambda=(j+1)a-(i-6)b$。[加权极点界](../J2/Residue/WeightedPole.lean)在重数 $k$ 的根上要求 $\lambda k\ge E$ 才能有贡献。再放大时还可扣掉分子在该根的消失阶数。[外侧分类](../J2/Seventeen/End.lean)由此给出两种关系。

1. 有非零的 $c$ 满足 $M_{72}=cM_{60},\ M_{85}=2cM_{73}$。[一阶变分](../J2/Seventeen/Proportions.lean)推出 $5k_6k_8=6k_7^2$，与系数判据冲突。
2. 有 $M_{72}=M_{71}=0,\ M_{84}=dM_{73},\ [XY^{41}]P=-12d$。此时终端一阶行消失。[二阶变分](../J2/GD/CubicVariation.lean)引入两个系数 $z,v$，给出 $zk_6+5vk_7=0$ 及 $dk_7=-4zk_7-8vk_8$。

在第二种情形，[母钟](../J2/Seventeen/Quartic.lean)给出 $v\ne0$。[有理原函数](../J2/Seventeen/Primitive.lean)限制物理坐标中 $[X]P$ 的形状。[读出第 31、33、41 次系数](../J2/Seventeen/Physical.lean)得到 $116d+406z-49vf_1=0$，从而

$$928k_6k_8-290k_7^2+49 f_1k_6k_7=0.$$

取上面判据的 $(a,b,c)=(928,-290,49)$ 即得矛盾，完成排除。
