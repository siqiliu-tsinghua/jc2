# 300 次的核验

[主定理](../J2/Degree300.lean)把最小反例的次数下界从 300 提到 301。[独立检查](../Checks/Degree300.lean)对两个二元多项式直接假设偏导行列式是非零常数、总次数都不超过 300，结论是存在把两个变量分别送到这两个多项式的代数自同构。

## 从筛选表到局部问题

[穿越顶点枚举](../J2/ThreeHundred/Cases.lean)和[路径表](../J2/ThreeHundred/Table.lean)均由内核核验。表中共 38 条路径，某些路径只有水平重数分配不同。下表按次数对分组，序号按路径表从 1 起算。

| 次数对 | 条数 | 序号 | 代表性排除 |
| --- | ---: | --- | --- |
| $(120,300)$ | 1 | 4 | [高度 15 的覆盖](../J2/ThreeHundred/Covers.lean) |
| $(180,300)$ | 7 | 1–3、8、9、16、20 | [中间三重边](../J2/ThreeHundred/SevenGap.lean)、[七重角与相邻三次式](../J2/QuarticSeven/End.lean) |
| $(200,300)$ | 21 | 7、15、17–19、21–23、26–38 | [十一重角](../J2/ThreeHundred/Eleven.lean)、[两个五重角](../J2/TwinFives/Long.lean)、[十二重角](../J2/Twelve/End.lean)及下文的十六重角 |
| $(225,300)$ | 5 | 10–12、24、25 | [唯一水平极点](../J2/ThreeHundred/Wide.lean)、[六重](../J2/SixOrbits/End.lean)与[九重](../J2/NineBranches/End.lean)的加权留数 |
| $(240,300)$ | 3 | 5、13、14 | [十四重角](../J2/ThreeHundred/Fourteen.lean)和[附加水平点](../J2/ThreeHundred/FivePlace.lean) |
| $(250,300)$ | 1 | 6 | [六重角的整列排除](../J2/Six56/Column.lean) |

## 第 38 条路径的七个矩

这条路径的水平重数为 80，高度为 20，穿越方向为 $(5,1)$。对十六重中心的[分裂筛选](../J2/Sixteen/Cases.lean)、[反向提升](../J2/Sixteen/Lift.lean)和[低阶平移](../J2/Sixteen/Lower.lean)把最后的问题化到斜率 $6/5$。五旋轨道的位置多项式为三次式，重数分配只剩 $[1,1,1]$ 和 $[2,1]$。

[折回原系数](../J2/FiveRows/Raw.lean)后，记 $m$ 为行号、$k$ 为行内反向位置，即 $[x^m y^k]$。设 $A_r=r-x\partial_x$，$B_r=r-y\partial_y$，$[P,Q]_{r,s}=(A_rP)(B_sQ)-(B_rP)(A_sQ)$。宽度为 $8,12,18$ 的三个多项式满足[同一组方程](../J2/FoldPlane/Source.lean)
$$
[P,Q]_{8,12}=Jx^6y^{17},\qquad
[P,W]_{8,18}=2y^{11}Q,\qquad
[Q,W]_{12,18}=3y^{11}P^2,\qquad
Q^2-P^3=J(xy)^6W .
$$
其中 $J\ne0$，第零行是 $P_0=H^2,\ Q_0=H^3$。此外，对每个 $1\le n\le7$，同时保留 $P^{n/8}$ 的有限精度近似。其对数微分方程在 $6k<\lfloor(24n+29)/5\rfloor+m$ 的位置成立，且 $k>n$ 时相应的近似根系数为零。

这些 Gelfand–Dickey 条件决定了需要核验的范围。以混合重数为例，[加权约化](../J2/MixedRows/Projective.lean)使至少一个正行系数存活。若第一个非零行在第 12 行或以后，[高行引理](../J2/MixedRows/High.lean)分别由矩方程、括号和第 $(12,12)$ 格的平方立方关系排除所有可能的首项。因此第 1 至 11 行必须有非零项。

## 三个单轨道和单、双轨道的组合

三个单轨道时，取 [199 上方的赋值](../J2/FiveRows/Place.lean)。[九行消元](../J2/FiveRows/Eliminate.lean)再利用两个附加方程排除存活的系数，得到 [FiveRows.simple](../J2/FiveRows/End.lean)。

单、双轨道共存时，将 $H$ 写为 $(1-a y)(1-y)^2$。位置比满足六次式。[在 31 处检验不可约性](../J2/MixedRows/Place.lean)后可取 103 上方的赋值，使 $a$ 约化为 40。记 $u=[xy]P,\ v=[x^2y^2]P,\ w=[x^2y]P$。在特征 103 下，[第四行](../J2/MixedRows/Row4.lean)给出
$$
(w-12v-95u^2)(w-96v-87u^2)=0.
$$

若第一因子非零，[伸缩](../J2/MixedRows/Dichotomy.lean)可使 $v=5u^2+35,\ w=52u^2+64$。第六行给出 $J=24$ 和两组符号选择。代换 $x\mapsto-x$ 保持偶次项，反转奇次振幅。[变号引理](../J2/MixedRows/Reflection.lean)把四种组合归并为两个代表，两者都由[第七、八行的方程](../J2/MixedRows/RightEnd.lean)排除。

若第一因子为零，约化后的 $J$ 也可能为零。[逐行消元](../J2/MixedRows/LeftEnd.lean)到第 11 行只留下一个平移参数 $h$。令 $R=H+38h(xy)^4$，则[第八行为止的比较](../J2/MixedRows/Deviation.lean)给出
$$
P\equiv R^2+33h^2(xy)^8,\qquad Q\equiv R^3-2h^2(xy)^8R\pmod{x^9}.
$$

此处需要保留特征零原方程的约束。在 $H$ 的简单根处，沿 $B_8P=0$ 的[局部支](../J2/Critical/Branch.lean)考察 $(A_8P)(B_{12}Q)=Jx^6y^{17}$。各次近似系数都落在同一个有限生成的整数子代数中。[Noether 性](../J2/Critical/Minimum.lean)使第一因子可用同一标量归一化，故第二因子约化后若不为零，[首阶不能超过 6](../J2/Critical/Product.lean)。而 $h\ne0$ 将使第二因子在第 8 阶首次非零。[第八阶障碍](../J2/Critical/Eighth.lean)遂迫使 $h=0$，与前 11 行存在非零项矛盾。这给出 [MixedRows.impossible](../J2/MixedRows/End.lean)。

## 复核

执行 `lake build`、`lake env lean Checks/Degree300.lean` 和 `lake env lean Checks/Axioms.lean` 可分别检查全工程、独立陈述和公理依赖。[单轨道证书](../tools/certificates/generate300_fiverows.py)和[混合轨道证书](../tools/certificates/generate300_mixedrows.py)在 Python 中生成。Lean 从原方程重建系数行，核验每次线性组合、因式分支和代换，构建时无需运行 Python。
