# 375 至 377 次证明导读

[主定理](../J2/Degree377.lean)从 [374 次](../J2/Degree374.lean)继续。
内核在[角的计算](../J2/ThreeSeventySeven/Cases.lean)之后核验[路径表](../J2/ThreeSeventySeven/Table.lean)。
表内 23 条记录的较大次数都是 375。逐项排除后，最小反例的较大次数至少为 378。

## 路径与排除依据

序号按路径表中的出现顺序，从 1 开始。同一组中的路径可有不同的水平重数分布。

| 序号 | 次数 | 排除依据 |
| --- | --- | --- |
| 1 | 275、375 | [三重根](../J2/ThreeSeventySeven/Triple.lean)用随局部平移调整的线性权，读取第 18 阶的首项。 |
| 2–4 | 225、375 | [七重根](../J2/ThreeSeventySeven/Seven.lean)交换分子和分母的角色，使用[反向矩](../J2/RatioMoment/Reverse.lean)。 |
| 5–7 | 300、375 | [十四重根](../J2/ThreeSeventySeven/Fourteen.lean)由水平重数界和单个重极点的矩条件排除。 |
| 8、10、17–20 | 250、375 | [六条十一重根路径](../J2/ThreeSeventySeven/Eleven.lean)分别降到斜率 4/3 的第 16 阶局部项。 |
| 9 | 300、375 | [九重根](../J2/ThreeSeventySeven/Nine.lean)在水平重数为 55 和 5 时复用 350 次的局部检验。 |
| 11 | 300、375 | [六重根](../J2/Six375/End.lean)的两种重数分布都与两个三次轨道的矩条件冲突。 |
| 12 | 300、375 | [九重根](../J2/Nine375/End.lean)有四种分裂。斜率 13/8 时先消去两个低阶项，再由第 8 阶源项得到矛盾。 |
| 13 | 225、375 | [十一重根](../J2/Eleven375/End.lean)比较轴上的检验和局部系数，在特征 29 核验消元。 |
| 14 | 225、375 | [十二重根](../J2/Twelve375/End.lean)逐权求解至第 16 层，再在特征 17 以有限维商代数核验不相容性。 |
| 15 | 300、375 | [五重根](../J2/Quint375/End.lean)用同时经过轴和中心切向的三次多项式作权。 |
| 16 | 250、375 | [水平重数筛选](../J2/ThreeSeventySeven/Rows.lean)证得该路径的可行列表为空。 |
| 21、22 | 250、375 | [十重根与十五重根](../J2/Ten375/End.lean)由同一个逐阶矩估计排除。 |
| 23 | 250、375 | [二十重根](../J2/Twenty375/End.lean)的母钟与两个九重子点的条件不相容。 |

## 十重根和十五重根为何能共用一个估计

在第 $i$ 阶，前面各阶的中心矩已消失，因而可以把局部坐标平移后再读这一阶。
[每个根所需的泰勒系数个数](../J2/Ten375/End.lean)取决于重数。把这些个数相加，
在前 33 阶最多需要 $\max(0,i-26)$ 次检验。
[插值引理](../J2/MomentOrder/Isolate.lean)于是能把全局的消失条件分给每个根。

十重根按斜率 11/5 分成五个二重根，[二次权](../J2/Ten375/Double.lean)在第 33 阶必须给出非零值。
十五重根按斜率 6/5 分成五个三重根，[三次权](../J2/Ten375/Triple.lean)在第 32 阶必须给出非零值。
两者都与逐阶得到的消失条件矛盾。

## 复核

[独立题面](../Checks/Degree377.lean)以偏导行列式和代数自同构表述结论。
[公理检查](../Checks/Axioms.lean)包括路径表、排除定理、次数下界和主定理。
[十二重根](../tools/certificates/generate375_twelve.py)、
[二十重根的角系数](../tools/certificates/generate375_twenty_angle.py)和
[时钟](../tools/certificates/generate375_twenty_clock.py)的证书可分别重新生成。
