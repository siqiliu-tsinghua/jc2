# 404 次主定理

设 $K$ 是特征零代数闭域，$P,Q$ 是 $K[X,Y]$ 中总次数均不超过 404 的多项式。若 $P_X Q_Y-P_Y Q_X$ 是非零常数，则存在一个 $K$ 代数自同构把 $X,Y$ 分别送到 $P,Q$。

[总入口](../J2.lean)公开导出 [`J2.jc2_le_404`](../J2/Degree404.lean) 和[去掉代数闭假设后的推论](../J2/Field404.lean)。在本工程中新建检查文件可写成

```lean
module

import J2

example (K : Type*) [Field K] [CharZero K] [IsAlgClosed K] : J2.JC₂ 404 K :=
  J2.jc2_le_404 K

example (K : Type*) [Field K] [CharZero K] : J2.JC₂ 404 K :=
  J2.jc2_le_404_field K

example : J2.JC₂ 404 ℂ := J2.jc2_le_404_complex

#print axioms J2.jc2_le_404
#print axioms J2.jc2_le_404_field
#print axioms J2.jc2_le_404_complex
```

普通 Lean 文件也可直接从 `import J2` 开始。两种导入方式均已用三个域上的结论复核。

[`JC₂` 的定义](../J2/Basic.lean)以 $\max(\deg P,\deg Q)$ 为上界，结论是代入同态的双射性。`isAuto_iff_equiv` 把它改写成上述自同构的存在性，`isAuto_iff_inverse` 则给出双侧多项式逆。[独立检查](../Checks/Degree404.lean)直接陈述偏导行列式、两个总次数的最大值及两个变量的像。

## 如何合并次数

若某个次数界内有反例，[最小反例归约](../J2/Reduction.lean)先按较大次数、再按较小次数取极小，并把较大者放在 $Q$ 一侧。[路径见证](../J2/Path/Survivor.lean)说明，若 $Q$ 的次数落在指定区间，则区间表中必有一条无法排除的路径，而且原始次数对由该行给出。这一步把有限表与原假设联系起来。

从 [389 次定理](../J2/Degree389.lean)出发，最后六段如下。表中每一行的结论均可从 `J2` 导入。

| 区间 | 路径数 | 与上一段的衔接 | 结论 |
| --- | ---: | --- | --- |
| [390–391](lean-391.md) | 15 | [最后一条](../J2/ThreeNinetyOne/Eleven/Last.lean)排除后，最小反例的较大次数至少为 392 | [`jc2_le_391`](../J2/Degree395.lean) |
| [392–395](lean-395.md) | 12 | [`jc2_395_of_391`](../J2/ThreeNinetyFive/Last.lean) | [`jc2_le_395`](../J2/Degree395.lean) |
| [396–398](lean-398.md) | 52 | [`jc2_398_of_395`](../J2/ThreeNinetyEight/Last.lean) | [`jc2_le_398`](../J2/Degree404.lean) |
| [399](lean-399.md) | 5 | [`jc2_399_of_398`](../J2/ThreeNinetyNine/Last.lean) | [`jc2_le_399`](../J2/Degree404.lean) |
| [400](lean-400.md) | 35 | [`jc2_400_of_399`](../J2/FourHundred/Last.lean) | [`jc2_le_400`](../J2/Degree404.lean) |
| [401–404](../J2/FourOhFour/Table.lean) | 0 | [`jc2_404_of_400`](../J2/FourOhFour/Last.lean) | [`jc2_le_404`](../J2/Degree404.lean) |

390–400 次的 119 条路径均已排除。有些排除定理适用于多种水平质量或重数，合计使用 113 条不同的排除定理。最后完成的[396 次第 30 条](lean-twentyfour396.md)对应 $(297,396)$，用三层方程、共同中心的次数界及模 43 消元排除。[401–404 次角表](../J2/FourOhFour/Cases.lean)由内核证明为空，因此该段也没有幸存路径。

从反例方向读，可先用 [`MinBad.le_398_of_le_404`](../J2/FourOhFour/From398.lean)，再用 [`MinBad.le_three_hundred_ninety_five`](../J2/ThreeNinetyEight/Last.lean)，与 395 次定理给出的下界 396 矛盾。这给出 [`J2.MinBad.four_hundred_five_le`](../J2/Degree404.lean)，即假如最小反例存在，较大次数至少为 405。

## 从代数闭域到任意特征零域

设 $L/K$ 是域扩张。[系数映射与代入相容](../J2/Good/Substitution.lean)，所以在自然同构
$$
L\otimes_K K[X,Y]\simeq L[X,Y]
$$
下，代入同态 $\sigma_{P,Q}$ 扩张标量后，恰好是用 $P,Q$ 在 $L[X,Y]$ 中的像作代入。域扩张忠实平坦，所以这个线性映射在扩张前后双射性等价。这是 [`J2.isAuto_map_iff`](../J2/BaseChange.lean)。

系数嵌入保持支撑和总次数，并与偏导交换。非零常数也保持非零。由此得到 [`J2.JC₂.of_extension`](../J2/BaseChange.lean)。若次数界 $d$ 在 $L$ 上成立，它在 $K$ 上也成立。取 $L$ 为 $K$ 的代数闭包，代入已证的 `jc2_le_404`，即得 [`jc2_le_404_field`](../J2/Field404.lean)。取 $K=\mathbb C$ 就得到 `jc2_le_404_complex`。

[一般域的独立检查](../Checks/Field404.lean)从偏导行列式与总次数界直接得到 $U,V\in K[X,Y]$，使得
$$
(U(P,Q),V(P,Q))=(X,Y)=(P(U,V),Q(U,V)).
$$
该文件还用复数系数单独检查了代数自同构的表述。

## 验收

先构建分支和总入口，再检查[独立题面](../Checks/Degree404.lean)与[公理依赖](../Checks/Axioms.lean)。主定理及最小反例下界均只依赖 `propext`、`Classical.choice`、`Quot.sound`。完整命令与本次增量构建范围见[交接页](lean-handoff.md#复核范围和命令)。

## 逐模块复核

[清单工具](../Checks/ProjectModules.lean)从构建后的 `.olean` 文件读取直接导入，逐层列出工程内的 `J2` 模块，每个模块只列一次。清单包括指定的入口本身，第二个参数可扣除较早入口及其全部依赖。工具只用于复核，证明不依赖其输出。

```sh
python3 tools/lean_memory.py --wait lean --run Checks/ProjectModules.lean J2.Degree404
python3 tools/lean_memory.py --wait lean --run Checks/ProjectModules.lean J2.Degree404 J2.Degree395
```

第一条列出 7,831 个模块，第二条列出 395 次之后新增的 554 个。两份清单已逐项与源码导入核对。`J2.Field404` 在此基础上增加 `J2.BaseChange` 与 `J2.Field404` 两个模块。`J2` 总入口还包含 `J2.Trace.Fiber` 与 `J2` 本身，共 7,835 个。

**`J2.Degree404` 的 7,831 个仓库内模块分 262 批重放通过。** 成功日志逐项匹配清单，无遗漏或重复。`J2.BaseChange`、`J2.Field404` 和 `J2.Trace.Fiber` 另行重放通过。各段计数、内存保护线和检查范围见[交接页](lean-handoff.md#复核范围和命令)。

下列命令分别重放主定理所在模块和第 30 条路径所在目录的 61 个模块。单独重放主定理模块时，工具会读取它的已编译依赖。

```sh
python3 tools/lean_memory.py --wait lake env leanchecker --verbose J2.Degree404
python3 tools/lean_memory.py --wait lake env leanchecker --verbose J2.TwentyFour396
```

复核新增部分时，可将第二份清单按批次作为 `leanchecker --verbose` 的参数。下例在仓库根目录运行，每批最多 16 个模块。只计入成功退出的批次，若触发保护线，可将该批拆小。比较前保留重复行，这样同一模块重放两次也会显示差异。

```sh
mkdir -p .lake/tmp
python3 tools/lean_memory.py --wait lean --run Checks/ProjectModules.lean J2.Degree404 J2.Degree395 > .lake/tmp/added404.txt &&
  xargs -r -n 16 python3 tools/lean_memory.py --wait lake env leanchecker --verbose < .lake/tmp/added404.txt > .lake/tmp/added404.log &&
  sed -n 's/^replaying //p' .lake/tmp/added404.log | LC_ALL=C sort | diff -u .lake/tmp/added404.txt -
```

复核全部模块时，`leanchecker` 会展开同名目录。例如，指定 `J2.TwoTwentyFour.First` 会同时重放该入口和目录中的四个模块。可利用清单的字典序，若已列出某个入口，就不再传入以该入口加点为前缀的名字。下例把 7,831 个模块归并为 7,662 个参数。七处同名目录展开后，已与清单逐项核对。

```sh
mkdir -p .lake/tmp
python3 tools/lean_memory.py --wait lean --run Checks/ProjectModules.lean J2.Degree404 > .lake/tmp/modules404.txt &&
  awk -F. '{
    prefix = $1
    for (i=2; i<=NF; i++) {
      if (prefix in listed) next
      prefix = prefix "." $i
    }
    listed[$0] = 1
    print
  }' .lake/tmp/modules404.txt > .lake/tmp/roots404.txt
```

将上例中的 `xargs` 输入换成 `roots404.txt`，把输出另存到新日志，最后将实际的 `replaying` 清单排序并与 `modules404.txt` 比对。若构建目录中残留同名的旧模块，差异中会显示额外条目。
