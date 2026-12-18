# 360 次证明导读

[主定理](../J2/Degree360.lean)把 [359 次下界](../J2/Degree359.lean)提高一度。
若有较大次数不超过 360 的最小反例，其较大次数恰为 360。
[保留次数的筛选](../J2/Path/Survivor.lean)给出一条尚不能排除的路径。
[角点表](../J2/ThreeSixty/Cases.lean)和[路径表](../J2/ThreeSixty/Table.lean)
在 Lean 内核中归约得到 120 条记录。下文的序号从路径表第一条开始计。

## 怎样核对覆盖

每一步都证明 `Reduces K xs ys`，即 `xs` 中任何尚不能排除的路径仍在 `ys` 中。
`remove` 要求给出相应路径的排除定理，`keep` 把它保留给下一步。
因此两条有相同角点但横边分布不同的记录都要处理。末表为空，与最小反例产生的路径矛盾。

| 归并 | 输入条数 | 排除条数 | 剩余条数 |
| --- | ---: | ---: | ---: |
| [第一轮](../J2/ThreeSixty/First.lean) | 120 | 70 | 50 |
| [第二轮](../J2/ThreeSixty/Second.lean) | 50 | 24 | 26 |
| [第三轮](../J2/ThreeSixty/Third.lean) | 26 | 14 | 12 |
| [第四轮](../J2/ThreeSixty/Fourth.lean) | 12 | 8 | 4 |
| [最后四条](../J2/ThreeSixty/Last.lean) | 4 | 4 | 0 |

## 最后四条路径

- [第 9 条](../J2/Split360/End.lean)的横边有两处三十重根。
  [横边归一化](../J2/Split360/Nine/Board.lean)把两根写进同一个二次因子的三十次幂，
  再在[同一对多项式](../J2/Split360/Nine/End.lean)上比较两侧限制。
- [第 50 条](../J2/Seven360/Cubic/End.lean)的横边重数为 51 和 3。
  先交换两个多项式，在 $P^2/Q$ 的[前五个矩](../J2/Seven360/Cubic/Low.lean)
  读取同一阶的消失。再回到 $Q/P$，用[第六阶的极点界](../J2/Seven360/Cubic/Six.lean)
  限制两边的次数。
- [第 60 条](../J2/Orbit360/Five.lean)只有一个横边中心。
  先由轴上的次数界取公共行指数，再用非零五重根确定该指数，在同一组系数上应用两个方向的限制。
- [第 90 条](../J2/Seven360/Fourth/End.lean)经过一条四重分支。
  [内侧](../J2/Seven360/Fourth/Pairing.lean)留下两个不同的七重根。
  平移使两点互为相反数，再用[二阶矩](../J2/Seven360/Fourth/Joining.lean)
  约束外侧切线。[终角检验](../J2/Seven360/Fourth/Clock/End.lean)
  对两个各有五种取值的标记逐对核验，覆盖 25 种组合。

[生成程序](../tools/certificates/generate360_seven_fourth.py)可重建第 90 条的证书。
Lean 直接验证证书和从原假设到各个输入方程的推导。
[独立题面](../Checks/Degree360.lean)以两个偏导的行列式和代数自同构陈述结论。
[公理清单](../Checks/Axioms.lean)核对分支入口、五步归并及总定理。
