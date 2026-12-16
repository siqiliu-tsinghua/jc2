# 330 至 335 次的核验

[总定理](../J2/Degree335.lean)把最小反例的次数下界提高到 336。[分段枚举](../J2/ThreeThirtyFive/Cases.lean)和[路径表](../J2/ThreeThirtyFive/Table.lean)在 330 次留下七条路径，331 至 335 次没有余项。[独立检查](../Checks/Degree335.lean)直接从常数非零的偏导行列式推出多项式自同构。

| 表中编号 | 次数比 | 排除方法 |
|---|---|---|
| 1 | 3 比 5 | [十重根下的两个五重子角](../J2/ThreeThirtyFive/Ten.lean) |
| 2 | 2 比 5 | [十四重根分裂后在八重子角读出第七阶](../J2/FourteenSix/Finish.lean) |
| 3 | 2 比 5 | [两个共轭三重根的第十七阶带权留数](../J2/ThreeThirtyFive/Triples.lean) |
| 4 | 2 比 5 | [两个五重根的三层方程和有限除法](../J2/TwinQuint/Finish.lean) |
| 5 | 2 比 3 | [十一重根处的水平衰减](../J2/ThreeThirtyFive/Eleven.lean) |
| 6 | 2 比 3 | [一至三处六重根的共同平方截断](../J2/ThreeSixes/Finish.lean) |
| 7 | 2 比 3 | [十四重角的二阶行列式、角变分和母钟](../J2/Fourteen23/Finish.lean) |

## 六重根与正文 §5.18

[公共谱行](../J2/ThreeSixes/Exterior.lean)被迫出现在第 45 阶。在两侧宽度界下，[同一个近似平方根](../J2/DoubleRim/Root.lean)使小输出与平方之差恰好从第 13 阶开始。经过[两次除法](../J2/ThreeSixes/Quadratic.lean)和[中心比较](../J2/ThreeSixes/Centers.lean)，第二个权重下必须有

$$
g^3=a(X+b)^4X^2+c(X+b)^3,\qquad ac\ne 0.
$$

这里保留了第 45 阶谱行贡献的非零系数 $c$。即使 $b=0$，右边也有非零单根。因此这个分支可以在此结束。

## 十四重根的三个矩

1. 在斜率 $2/3$ 的终角把 $B/A$ 按三格压缩。[模 23 约化](../J2/Fourteen23/Shape.lean)只留下两种幂次组合。[商的第 5、6、7 项](../J2/Fourteen23/Rows.lean)全非零，对应权重 0、3、6 的矩。
2. 若公共谱行早于第 46 阶，则双向宽度界迫使第六矩消失。[谱行定位](../J2/Fourteen23/Index.lean)由此排除所有早期行。
3. 若二阶 Hankel 行列式第 22 阶非零，反向阶数界取等，行数按重数分配。[等分的两支各保留一个整步](../J2/TwoRows/Half.lean)，再次得到与第六矩冲突的宽度界。[行列式消失](../J2/Fourteen23/Zero.lean)允许用一次平移同时消去第一矩第 11 阶和第二矩第 12 阶。
4. [第 46 阶源项的次数界](../J2/Fourteen23/Difference.lean)排除第一变分的高次共振。由零矩消去平移，再用 [GD 二次变分](../J2/Fourteen23/Second.lean)消去第二变分。于是其余六份构成的多项式在重根中心的对数导数为零。
5. [母钟](../J2/Fourteen23/Clock.lean)的系数方程给出一个权 36 的整数恒等式，迫使六次多项式的首系数六次幂为零。这一步对三种轻根分配同时成立。

## 计算核验

[双五重分支](../tools/certificates/generate330_quint.py)和[十四重分支](../tools/certificates/generate330_clock.py)的生成脚本只用于寻找整数恒等式。Lean 从多项式等式重新读取系数，检查逐步代入以及[权 24](../J2/TwinQuint/Certificate.lean)和[权 36](../J2/Fourteen23/Certificate.lean)的线性组合。构建无需运行 Python。
