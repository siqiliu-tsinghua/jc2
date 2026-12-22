[[中文](README-cn.md)|[English](README.md)]

# 二维雅可比猜想的 Lean 证明（总次数 ≤ 404）

## 项目简介

一个平面多项式映射的雅可比行列式是非零常数，能否用多项式把它反解出来？本项目用 Lean 4 和 mathlib 证明，在**任意特征零域**上，只要两个分量的总次数都不超过 **404**，答案就是肯定的。

[证明导读](docs/lean-404.md)介绍各次数区间如何合并，[Lean 总入口](J2.lean)导出主定理及其推论。项目采用 [MIT 许可证](LICENSE)。

本项目在 GPT-6.X-Astra 协助下完成。

## 主要数学定理

设 $`K`$ 是特征零域，取两个多项式 $`P,Q\in K[X,Y]`$ 并用 $`\deg`$ 表示总次数。若

```math
\begin{gathered}
\max\{\deg P,\deg Q\}\le 404,\\[4pt]
\frac{\partial P}{\partial X}\frac{\partial Q}{\partial Y}
-\frac{\partial P}{\partial Y}\frac{\partial Q}{\partial X}
=c,\quad c\in K^\times,
\end{gathered}
```

则映射 $`(X,Y)\mapsto(P,Q)`$ 有双侧多项式逆。也就是说，存在 $`U,V\in K[X,Y]`$ 满足

```math
(U(P,Q),V(P,Q))=(X,Y)=(P(U,V),Q(U,V)).
```

例如，映射 $`(X+Y^{404},Y)`$ 的两个分量总次数分别为 404 和 1，雅可比行列式为 1。它满足定理的次数界，逆映射为 $`(X-Y^{404},Y)`$。

在 Lean 中，[`J2.JC₂ 404 K`](J2/Basic.lean) 把结论表述为代入同态 $`F\mapsto F(P,Q)`$ 是双射。`J2.isAuto_iff_inverse` 给出它与上述双侧逆条件的等价性。

| 适用范围 | Lean 定理 |
| --- | --- |
| 任意特征零域 | [`J2.jc2_le_404_field`](J2/Field404.lean) |
| 复数域 $`\mathbb{C}`$ | [`J2.jc2_le_404_complex`](J2/Field404.lean) |
| 特征零代数闭域 | [`J2.jc2_le_404`](J2/Degree404.lean) |

## 数学证明方法简介

本项目从**局部微分代数**的观点研究雅可比方程，主要受 **Gelfand–Dickey 方程簇**（Gelfand–Dickey hierarchy）的启发。在这一方程簇中，微分算子分数幂的留数给出守恒密度。

我们在局部坐标下展开雅可比方程，对多项式的分数幂作有限截断，通过比较系数得到留数和矩恒等式。这些恒等式限制了可能出现的局部展开。证明不依赖代数曲线的整体几何，也不使用曲线在无穷远处的性质。

证明先在代数闭域上排除反例，再将结论推广到任意特征零域。

1. **选取最小反例。** 将两个总次数从大到小排列，取次数对按字典序最小的反例。如果一个次数整除另一个次数，就能通过[降次变换](J2/Reduction.lean)得到更小的反例，与最小性矛盾。
2. **从多项式得到有限条路径。** 沿牛顿多边形的边考察加权首式。除去常数因子后，两个首式是[同一多项式的幂](J2/CommonPower.lean)。逐层记录它的重根如何分裂，就得到一条路径。[路径完备性定理](J2/Path/Survivor.lean)保证相应区间内的最小反例必落在表中。
3. **排除每条路径。** 通过[分数幂截断、留数和矩恒等式](docs/lean-gd.md)约束系数，推出矛盾。以次数对 $`(297,396)`$ 的[一条路径](docs/lean-twentyfour396.md)为例，证明从七重根处导出三层方程，结合次数界和模 43 的消元证书排除该情形。
4. **合并次数并回到原域。** 390 至 400 次的 119 条路径全部排除，401 至 404 次的[候选表为空](J2/FourOhFour/Table.lean)。结合此前各区间的结果，[最小反例的较大次数至少为 405](J2/Degree404.lean)。最后，在 $`K`$ 的代数闭包上应用定理，再利用[域扩张的忠实平坦性](J2/BaseChange.lean)把代入同态的双射性降回 $`K`$。

Lean 内核核验了路径表的完备性、每条路径的排除证明以及其中用到的计算证书。编译时无需运行外部枚举或消元程序。

## Lean 编译指南

安装 Git 和 [Elan](https://lean-lang.org/install/)，在仓库根目录运行以下命令。第一条下载 mathlib 的预编译缓存，可节省首次构建时间。第二条编译项目。

```sh
lake exe cache get
lake build J2
```

[`lean-toolchain`](lean-toolchain) 和 [`lakefile.toml`](lakefile.toml) 将 Lean 和 mathlib 的版本都固定为 v4.35.0，依赖的具体版本见 [`lake-manifest.json`](lake-manifest.json)。在支持用户级 systemd 和 cgroup v2 的 Linux 上，可按[内存限制说明](docs/lean-memory.md)使用 `python3 tools/lean_memory.py --wait lake build J2` 进行串行构建。

构建完成后，可将下例保存为仓库根目录下的 `Example.lean`，运行 `lake env lean Example.lean`。

```lean
import J2

example {K : Type*} [Field K] [CharZero K] (P Q : J2.Plane K)
    (hdeg : max P.totalDegree Q.totalDegree ≤ 404) (hJ : J2.Keller P Q) :
    J2.IsAuto P Q :=
  J2.jc2_le_404_field K P Q hdeg hJ

example : J2.JC₂ 404 ℂ := J2.jc2_le_404_complex

#print axioms J2.jc2_le_404_field
```

## 本项目的 Lean 检查结果

在仓库根目录运行以下命令，可复核两份独立题面、公理依赖和两组回归测试。

```sh
lake env lean -DautoImplicit=false Checks/Degree404.lean
lake env lean -DautoImplicit=false Checks/Field404.lean
lake env lean -DautoImplicit=false Checks/Axioms.lean
lake env lean -DautoImplicit=false Checks/GD.lean
lake env lean -DautoImplicit=false Checks/Paths.lean
```

2026 年 12 月 22 日的[核验记录](docs/lean-handoff.md#复核范围和命令)使用已有 Lake 缓存。构建为增量构建，模块重放分批进行。

| 检查项 | 结果 |
| --- | --- |
| 构建 | `lake build J2` 通过。 |
| 独立题面 | [代数闭域](Checks/Degree404.lean)和[一般域与复数域](Checks/Field404.lean)均通过。题面从偏导数和总次数直接陈述结论，覆盖双侧多项式逆和代数自同构。 |
| [公理依赖](Checks/Axioms.lean) | 逐项核对 1,529 个声明，只用到 `propext`、`Classical.choice` 和 `Quot.sound` 这三条公理。 |
| 回归测试 | [Gelfand–Dickey 判据](Checks/GD.lean)和[路径筛选](Checks/Paths.lean)的测试均通过。 |
| [逐模块重放](docs/lean-404.md#逐模块复核) | `leanchecker` 分 262 批重放 `J2.Degree404` 及其仓库内依赖，7,831 个模块全部通过。`J2.BaseChange`、`J2.Field404` 和 `J2.Trace.Fiber` 另行重放通过。 |

## 参考资料

- [数学证明全文](docs/jc2d_1_404.md)（[PDF 版](docs/jc2d_1_404.pdf)）与[分次数证明导读](docs/lean-index.md)。
- [从最小反例到路径表](docs/lean-paths.md)与 [Gelfand–Dickey 判据](docs/lean-gd.md)。
- [Lean 语言参考手册](https://lean-lang.org/doc/reference/latest/)与 [mathlib 使用指南](https://github.com/leanprover-community/mathlib4/wiki/Using-mathlib4-as-a-dependency)。

以下文献介绍雅可比猜想和 Gelfand–Dickey 方程簇的背景。

- O. H. Keller, [*Ganze Cremona-Transformationen*](https://link.springer.com/article/10.1007/BF01695502), *Monatshefte für Mathematik und Physik* **47** (1939), 299–306.
- H. Bass, E. H. Connell, D. Wright, [*The Jacobian conjecture: Reduction of degree and formal expansion of the inverse*](https://doi.org/10.1090/S0273-0979-1982-15032-7), *Bulletin of the American Mathematical Society* **7** (1982), 287–330.
- I. M. Gel’fand, L. A. Dikii, [*Fractional powers of operators and Hamiltonian systems*](https://doi.org/10.1007/BF01076025), *Functional Analysis and Its Applications* **10** (1976), 259–273.
