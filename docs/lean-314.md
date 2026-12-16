# 312 至 314 次的核验

[主定理](../J2/Degree314.lean)把最小反例的次数下界提高到 315。[外部检查](../Checks/Degree314.lean)直接用偏导行列式和代数自同构表述结论。

[分段枚举](../J2/ThreeFourteen/Cases.lean)和[路径表](../J2/ThreeFourteen/Table.lean)给出三条路径，都在 312 次。每条排除定理从实际多项式出发，次数对按小分量、大分量排列。

| 次数对 | 方向 | 排除依据 |
|---|---|---|
| $(234,312)$ | $(3,1)$ | [中间边的三阶界](../J2/ThreeFourteen/First.lean)与十一重角的水平留数条件冲突 |
| $(208,312)$ | $(3,1)$ | [二十三重角](../J2/TwentyThree/End.lean)的三项系数检验与反向分裂 |
| $(208,312)$ | $(13,4)$ | [四重覆盖](../J2/FourSix/Input.lean)上四个六重根的共同截断 |

## 二十三重角

[整化和模 19 约化](../J2/TwentyThree/Integral.lean)对平方根短截断的系数给出
$s_8\ne0$ 和 $5s_8s_{10}\ne 6s_9^2$。[第九项](../J2/TwentyThree/Ninth.lean)在特征零中另证。若它消失，GD 的三次截断恒等式给出一对低次互整除条件，继续消元导致矛盾。

[母钟](../J2/TwentyThree/Mother.lean)控制重心旁的一次系数。[一阶变分](../J2/TwentyThree/Variation.lean)将终角信息传给[正向矩](../J2/TwentyThree/Profile.lean)。反向选位和分裂使用同一组矩约束，覆盖母质量 28 和 32。后一个结论也适用于 360 次的一条路径。

## 四旋内两三重

按[正文](jc2d_1_404.md) §5.1 取覆盖坐标 $\sigma,W$。[反标](../J2/FourSix/Reverse.lean)强制五次平移量 $b\ne0$。四个非零六重根均在深度 2 分成两处三重根，随后达到 $9/2$ 的终角。允许一个子根位于零点。

形式化用有限多项式整除证明共同截断。[两个子根的重数界](../J2/FourSix/Fork.lean)排除第 34 阶前的平方误差行，[终角系数](../J2/FourSix/Terminal.lean)排除精确到模 $\sigma^{35}$ 的平方近似。因此在归一化坐标中有

$$
P=T^2+\sigma^{34}R,\qquad R(0,W)\ne0,\qquad \deg T\le26,\quad \deg R\le18.
$$

[水平与分裂面的首层微分关系](../J2/FourSix/Stride.lean)迫使第 117 阶前的首个非零谱行具有步长 26。[三次坐标修正和一次线性项扣除](../J2/FourSix/Spectrum.lean)给出
$Q^2-P^3=\sigma^{104}dP+\sigma^{117}E$。这些变换保持共同截断所用的条件，故可在变换后取 $T,R$。

[有限整除](../J2/FourSix/Quadratic.lean)令
$8Q-8T^3-12\sigma^{34}TR=\sigma^{68}U$，
$TU-3R^2-4d\sigma^{36}=\sigma^{34}D$，得到 $\deg D\le2$ 及

$$
16PD+8R^3+\sigma^{34}L=64\sigma^{15}E.
$$

[反向首行](../J2/FourSix/Lower.lean)给出代入 $W=\sigma^5 u$ 后 $P,E$ 的第 20、15 行，分别是 $p(u+b)^4$ 和 $\gamma(u+b)^3$，其中 $p\ne0$。若 $D$ 的最低权小于 10，右端的阶更高，左端会迫使一个立方在 $-b$ 处的重数为 4 或 5。故 $D=kW^2$ 且 $k\ne0$。消去 $(u+b)^3$ 后，剩下的[立方等式](../J2/FourSix/Cube.lean)要求 $a u^2(u+b)+c$ 是多项式立方，$ab\ne0$。比较一次和二次系数即可得出[矛盾](../J2/FourSix/Obstruction.lean)，无需假定 $\gamma\ne0$。
