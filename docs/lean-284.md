# 280 至 284 次证明导读

[主定理](../J2/Degree284.lean)把最小反例的较大次数下界提高到 285。[独立检查](../Checks/Degree284.lean)直接从非零常数 Jacobian 和次数条件推出存在多项式自同构。这个区间的 [13 个候选角](../J2/TwoEighty/Cases.lean)经过[全路径筛选](../J2/TwoEighty/Table.lean)后剩下七条路径，较大次数都为 280。

## 七条路径

下表的编号与 `Sieve.to284` 中的次序相同。列出的次数对取自原来的两个输出。

|路径|次数对|排除所用的条件|
|---|---|---|
|[1](../J2/TwoEighty/First.lean)|112，280|十三重根上的[九阶矩](../J2/Thirteen/Angle.lean)与[十七阶二项式展开](../J2/Thirteen/Binomial.lean)冲突。|
|[2](../J2/ThreeFives/Binomial.lean)|112，280|三个五重根的五次角先取平方近似，余下的三次项违反十六阶整除。|
|[3](../J2/TwoEighty/Third.lean)|224，280|二重覆盖下的切向条件迫使余式的第 19 次系数消失，与五重角的分数幂展开冲突。|
|[4](../J2/TwoEighty/Fourth.lean)|112，280|两条三重分支若抵消，[四次幂关系](../J2/TwoEighty/TripleLaw.lean)迫使 Jacobian 常数为零。|
|[5](../J2/TwoEighty/Fifth.lean)|224，280|八次式与十次式被迫出现共同临界纤维，违背原点条件。|
|[6](../J2/TwoEighty/Sixth.lean)|224，280|先排除[一个五重根与七个单根](../J2/TwoEighty/Single.lean)，再在[两个五重根](../J2/FivePair/Finish.lean)处比较前三行。|
|[7](../J2/TwoEighty/Seventh.lean)|168，280|十一重角的二阶、三阶中心系数不能同时满足实际根宽。|

## 十一重角的二阶约束

对应正文 §3.34。[外端换元](../J2/ElevenThird/Shear.lean)证明平移多项式的三次系数为零。[轻根处的 Hessian](../J2/Light/Cubic.lean)和[它与原三次式的括号](../J2/Light/Third.lean)给出同一次换元下的两个次数界

$$
\deg(3AC_2-C_1^2)\le16,\qquad
\deg(27A^2C_3-9AC_1C_2+2C_1^3)\le24.
$$

把 $A,B$ 在次数 12、20 处反射并归一化，得到 $f,g$，满足 $5f'g-3fg'=Jq^{28}$。[原微分方程](../J2/ElevenFive/Variation.lean)给出一阶和二阶变分。[消去二阶自由列](../J2/ElevenFive/Flow.lean)后，第一条次数界在反射坐标中给出[六个余项](../J2/ElevenFive/Test.lean)。[特征 29 的分类](../J2/ElevenFive/Survivors.lean)证明归一化参数 $u\ne0$，只留下纯幂 $j=2,5,10$ 和 $f=(1+q)^7(1+tq)^3$ 中 $t(t^2+20t+25)=0$ 的情形。

对三个纯幂，Lean 在 $q=-1$ 平移整个多项式，直接对两端系数取最小赋值。[$f,g$ 的双端方程](../J2/ElevenAdic/Angular.lean)保留了非常数源项。[加权截断环](../J2/ElevenAdic/Truncate.lean)给出二阶式的首项。表中列出令 $\rho$ 为单位权后的指数。

|$(j,k)$|左右步长|截断幂|六个首项的权|
|---|---|---|---|
|[(2,13)](../J2/ElevenAdic/Exclude2.lean)|1，1|7|4，4，4，5，6，6|
|[(5,18)](../J2/ElevenAdic/Exclude5.lean)|1，1|7|4，4，4，5，6，6|
|[(10,7)](../J2/ElevenAdic/Exclude10.lean)|6，8|67|48，48，54，54，60，66|

[逐步代入和幂消元](../J2/Check/Descent.lean)证明每一组的 33 个非基准坐标全为零，与归一化矛盾。这里允许平移参数为零。

## 三阶检验

[先撤去一阶变分](../J2/ElevenThird/Transport.lean)，原第三行变成齐次线性变分。这样无需选择二阶导子的共振系数。[同一组归一化参数](../J2/ElevenThird/Model.lean)给出[次数至多 53 的原函数](../J2/ElevenThird/Degree.lean) $I$，且 $X^2\mid I$。它的贡献为

$$
X^3 A^2\theta_{5,3}(A,I),\qquad
\theta_{5,3}(A,I)=X(5IA'-3AI').
$$

在 $I$ 的第 20、49 次处，主元 $60-3i$ 在特征 29 消失。先在特征零减去 $B,X^{29}B$ 的倍数，再把余下两列的系数放宽为相互独立的参数。[高次独立性](../J2/ElevenThird/Independent.lean)保证共同取余后仍能恢复原约束。这样无需在剩余域除以 29。

从 92 次下降到 41 次后，[余式](../J2/ElevenThird/Positive.lean)在 40 次的系数为 $u^3(1+18t+9t^2)$。括号内的逆元是 $1+21t+7t^2$，计算模 $t(t^2+20t+25)$。原次数界在这一写法中要求余式次数至多 30，故两类正母一并排除。

## 复核

`tools/certificates/` 下的 `generate280_response.py`、`generate280_support.py`、`generate280_initial.py`、`generate280_descent.py`、`generate280_third.py` 可重新生成十一重角的有限证书。Lean 内核核对多项式恒等式、消元次序与非零条件。正常构建不运行 Python。
