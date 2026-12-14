# 245 至 249 次证明导读

[余表](../J2/TwoFortyFive/Table.lean)只有 $(147,245)$ 一条路径，次数比 $3:5$，母多项式 $f$ 为七次。零点是单根，非零二重根有一、二、三处。[分支定理](../J2/TwoFortyFive/End.lean)覆盖这三种配置。[次数界](../J2/Degree249.lean)和[外部检查](../Checks/Degree249.lean)仍使用原雅可比条件。

## 共用的三次留数

交换两个输出，考察 $P^3$ 除以 $Q$ 的余式中 $X^{30}Y^{34}$ 的系数。[反向极点界](../J2/TwoFortyFive/Local.lean)使它为零。单根上没有贡献，所以[所有二重根上的贡献](../J2/TwoFortyFive/Collect.lean)之和为零。

在斜率 $10/3$ 的二重根 $a$ 处，写 $u_a=[T^2]f(a+T)$，$v_a$ 为对应贡献。复用 [225 次的 GD 角标定律](../J2/GD/Double35/Law.lean)得到
$$3472875 v_a^5u_a^4=1024\alpha_a J^3,\qquad
  \alpha_a^2-3\alpha_a+1029=0.$$
因而每个 $v_a$ 非零，排除了单个二重根。

把 $f$ 写为 $H^2M$，其中 $H$ 是二重根的首一乘积。母钟中[除去不同根的乘积](../J2/TwoFortyFive/Reduced.lean)后得到
$$(5H'M-HM')G-7HMG'=1.$$

## 两处二重根

文档用三次和四次两个留数。这里把三次留数和母钟联用，免去四次留数。记二重根为 $a,b$，令 $r=-M(b)/M(a)$。[二点换元](../J2/TwoFortyFive/PairClock.lean)后由[五行系数](../J2/TwoFortyFive/Ratio.lean)推出
$$r^4+10r^3+20r^2+10r+1=0.$$
若 $v_a+v_b=0$，角标定律给出 $\alpha_a r^4+\alpha_b=0$，故
$$(r^4+1)\big(343(r^4-1)^2+3r^4\big)=0.$$
[整数线性组合](../J2/TwoFortyFive/Pair.lean)证明两式互素。

## 三处二重根

这时 $M=X$，$G$ 二次。由母钟[四行系数](../J2/TwoFortyFive/Cubic.lean)得 $H$ 的三个根同时缩放后只能是以下两个多项式之一的根。
$$X^3+7X^2+14X+7,\qquad X^3+7X^2+21X+21.$$

令 $x,y,z$ 为缩放后的根。乘入[共同因子](../J2/TwoFortyFive/Amplitudes.lean)后，三项的五次幂与 $\alpha_x(yz)^4(y-z)^8$ 及其循环置换成比例。用[三个五次根之和的对称判据](../J2/GD/Triples/Criterion.lean)消去五次根。[赋值约化](../J2/TwoFortyFive/Witness.lean)保留根和、角标与相消方程。两个三次式在模 97 下的根分别为 $23,28,39$ 和 $48,58,81$，角标只能取 $46,54$。[内核穷举](../J2/TwoFortyFive/Finite.lean)排除两组根上的全部标记。
