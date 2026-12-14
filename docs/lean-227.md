# 225 至 227 次

[区间定理](../J2/Degree227.lean)接续 224 次的结论。[筛选表](../J2/TwoTwentyFive/Table.lean)列出十条路径，较大次数都为 225。表中 $(M,B)$ 及 $k$ 取自相应的穿越边。

|路径|次数对|$(M,B)$|$k$|排除方法|
|---|---|---|---:|---|
|1|$(125,225)$|$(20,5)$|4|[满次折回](../J2/TwoTwentyFive/First.lean)的两个负一次系数和六层消元。|
|2|$(135,225)$|$(33,12)$|7|[七重角](../J2/TwoTwentyFive/Second.lean)的外向降阶与[共轭中心的二次换元](../J2/TwoTwentyFive/Pair.lean)。|
|3|$(135,225)$|$(36,9)$|2|[二重根的两种轨道](../J2/GD/Double35/End.lean)共用 $P^3/Q$ 的留数约束。|
|4|$(90,225)$|$(36,9)$|3|[两处三重根](../J2/TwoTwentyFive/Fourth.lean)用[三次乘子](../J2/Residue/TwoCenters.lean)分离。|
|5–7|$(150,225)$|$(42,15)$|8|[水平行的重数限制](../J2/TwoTwentyFive/Eight.lean)排除了额外的大中心，三种水平行共用一次证明。|
|8|$(150,225)$|$(45,15)$|11|[十一重根](../J2/TwoTwentyFive/Eleven.lean)的 $4/3$ 终角与缺项检验。|
|9|$(150,225)$|$(60,15)$|6|[一次和三次幂的留数和](../J2/TwoTwentyFive/Ninth.lean)同时处理一处和两处六重根。|
|10|$(150,225)$|$(60,15)$|12|[十二重根](../J2/TwoTwentyFive/Tenth.lean)在 $1/3$ 分裂后的普通与二次测试。|

## 第 1 条路径与正文 §3.74

[原始分支](../J2/TwoTwentyFive/First/Input.lean)给出总次数受限的多项式 $P,Q$。在四重根处平移后，
$P(0,Y)=Y^{20}(Y+z)^5,\ Q(0,Y)=Y^{36}(Y+z)^9$，其中 $z\ne0$。
[两个自由项的消去](../J2/TwoTwentyFive/First/Normalize.lean)保持局部括号和第六层的非零系数 $5z^4$。

对 $1\le n\le4$，[两点近似开方](../J2/Approx/Fold.lean)给出多项式 $S_n$，满足

$$
X^{5n+5}\mid Y^{36}Q^n-S_n^9,\qquad
\deg S_n\le5n+4,\qquad
S_n(0,Y)=Y^{4n+4}(Y+z)^n.
$$

在重根处辅助因子增加四个根阶。在另一处它是单位，沿 [GD 轻点判据](../J2/GD/Light.lean)给出的共同平移，仍可用[误差行估计](../J2/Approx/TwoPoint.lean)。两点的整除合并后逐行开方。[欧拉对数微分](../J2/Approx/FoldLog.lean)保持上述截断精度。

[系数换标](../J2/Fold/Index.lean)把 $X^iY^j$ 记为 $(k,m)$，其中 $i=6k-m,\ j=u+m-5k$。$P,Q,S_n$ 的 $u$ 分别取 $20,36,4n+4$。此时 $S_n$ 在 $k=n+1$ 没有项，而该行的 $i<5n+5$ 等价于 $m\ge n+2$。这给出正文的负一次条件。[雅可比行和开方行](../J2/Fold/Rows.lean)都用同一卷积计算。

[纯角递推](../J2/Fold/Head.lean)先排除一次项为零的情况，再把一次项归一化。[三个整数恒等式](../J2/TwoTwentyFive/First/Elimination.lean)推出二次项 $b$ 的 30 次方程和其余两项的线性关系。对 $202885350b$ 取首一整系数多项式，在特征 113 用 [Frobenius 证书](../J2/TwoTwentyFive/First/Frobenius.lean)排除次数不超过 15 的因子。[指定素位](../J2/TwoTwentyFive/First/Prime.lean)及[纯角约化](../J2/TwoTwentyFive/First/Angle.lean)因此对每个实际角都给出 $(5,7,4)$。

[共同伸缩](../J2/TwoTwentyFive/First/Initial.lean)使全部正层系数整，至少一个约化为一。[六层消元](../J2/TwoTwentyFive/First/Layers.lean)只用 $n=1,2$，由第四、五层余式推出 $\tau^7=0$，继而 $\upsilon^2=0$。逐层代回使全部正层系数为零，得到矛盾。脚本只生成组合系数和候选多项式，Lean 内核核验全部等式。

[外部检查](../Checks/Degree227.lean)直接以偏导行列式和多项式自同构表述。下一段见 [228 至 230 次证明导读](lean-230.md)。
