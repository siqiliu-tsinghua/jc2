# 二维 Jacobian 猜想的局部微分代数形式化

以[正文](docs/jc2d_1_404.md)为准，目标是证明特征零代数闭域上的 `J2.JC₂ 404 K`。次数取两分量总次数的较大者。多项式自同构用代入同态的双射性表示，已证明其等价于存在双侧多项式逆。

## 检查

工程使用 Lean 和 mathlib v4.35.0。首次使用时可用 `lake exe cache get` 获取 mathlib 编译缓存。工程构建只依赖版本清单中的包和本仓库的 Lean 源码。

```sh
lake build
lake env lean Checks/Axioms.lean
lake env lean Checks/Degree249.lean
lake env lean Checks/GD.lean
lake env lean Checks/Paths.lean
```

第二条命令列出关键定理的公理依赖。预期仅含 Lean 的 `propext`、`Classical.choice` 和 `Quot.sound` 或其子集。[方案](docs/lean-formalization-plan.md)中的独立小样和探索性枚举不参与证明。

## 已核验的进度

[通用 GD 判据](docs/lean-gd.md)整理正负母钟、分数幂、轨道矩、两端候选筛选和任意阶有限迹，并区分已证明的通则和探索性的数量统计。

[全路径筛选](docs/lean-paths.md)从最小反例推出完整的正向分裂路径、水平行和反向首标。1 至 404 次试跑共得 1,242 个配置、6,983 个首标，列出与正文 7,040 个首标的差异和相应检查。加入反向横截距界后，保留 1,234 个配置、6,274 个首标。

**[J2.jc2_le_249](J2/Degree249.lean)** 已从原假设证明了 $d\le249$ 的主定理。[外部检查](Checks/Degree249.lean)直接用两个偏导的行列式和代数自同构陈述。[64 次证明导读](docs/lean-64.md)记录局部坐标、消元次序和两条末端恒等式。

- [定义](J2/Basic.lean)、[链式法则](J2/Calculus.lean)、[偏导与次数](J2/Degree.lean)、[三角变换](J2/Triangular.lean)给出多项式对的基本运算、显式逆和线性分量情形。
- [最小反例](J2/Reduction.lean)按较大、较小次数的字典序选取，证明整除时降次和任意特征零域上的 `jc2_le_2`。
- [整数权](J2/Weight.lean)、[齐次首式](J2/Proportional.lean)、[因子](J2/Factors.lean)、[共同幂](J2/CommonPower.lean)证明 §1.2 的共同幂断言，条件包括已知的权比和严格括号次数间隙。普通总次数下已从最小反例推出这些条件。
- [对数导数](J2/LogDerivative.lean)、[分母消去](J2/Clearing.lean)、[有限消元](J2/Auxiliary.lean)证明 `Keller.aux`。正首权、坐标权和非负时，首式 $A$ 有权为坐标权和的多项式 $L$ 满足 $[A,L]=A$。坐标权和非零时还得到 $A\mid L^{\deg A}$。消元只保持首式的括号为零，毋须选取原始幂根。
- [单项式](J2/Monomial.lean)、[代换](J2/Substitution.lean)、[辅助式](J2/Eigen.lean)、[二次式](J2/Quadratic.lean)、[标准形](J2/Normal.lean)给出共同最高单项式 $X^A Y^B$，$A>B$。
- [换权](J2/NextFace.lean)、[纯幂项](J2/Axes.lean)、[权比](J2/Ratio.lean)将普通次数比传到有正坐标的所有整数方向。`MinBad.common` 给出每个方向的共同幂分解。
- [正权边](J2/Positive.lean)和[源剪切](J2/ShearDrop.lean)排除 $B=0$，证明最高水平行的高度并得到 `jc2_le_8`。
- [水平行](J2/Horizontal.lean)、[重根](J2/HeavyRoot.lean)和[平移](J2/Center.lean)在一元多项式环内证明存在重数 $M>B$ 的根。
- [混合权](J2/Mixed.lean)、[上升边](J2/Rising.lean)在辅助式右端读出 $2\le j<B$ 与 $Mj=Bi$，由此得到 $9\le M+B\le A+B$。
- [穿越边](J2/Crossing/Branch.lean)和[一元方程](J2/Univariate/Clock.lean)将最小反例归到有限个整数参数，保留公共首式和重根的多项式见证。
- [局部换元](J2/Local/Change.lean)、[局部表](J2/Local/Chart.lean)用非负指数的二元多项式和两个外部次数表示 Laurent 多项式对。临界并列给出[整除条件](J2/Local/Critical.lean)，严格先于临界时[消元](J2/Local/Equation.lean)给出子层的母钟方程。
- [整数平移](J2/Local/Translate.lean)按剩余的整数斜率数终止，[真分裂](J2/Local/Child.lean)严格降低重数。[递归筛选](J2/Local/Tree.lean)和[边枚举](J2/Sieve/Search.lean)证明实际反例一定落入有限列表。用 `decide +kernel` 验算 `Sieve.search 64`，没有读入外部枚举结果。
- [63 次定理](J2/Degree63.lean)已排除 64 次以内除 $(48,64)$ 外的全部最小反例。对剩下的直接三重边，[辅助式](J2/Triple/Auxiliary.lean)、[上界传递](J2/Local/Outer.lean)、[交换指数](J2/Local/TurnJac.lean)和[反向平移](J2/Triple/Inside.lean)导出三次、四次表。[四条方程](J2/Triple/Rows.lean)从该表的括号直接算出，最终给出矛盾。

- [分母传递](J2/Transfer/Divisibility.lean)把局部消元中括号对各个后继权的界一并保留下来，推出[穿越边的整除限制](J2/Transfer/Branch.lean) $D\mid cg$，并约束最高水平行的每个根重数。与 64 次的排除合用，得到 [74 次定理](J2/Degree74.lean)。
- [局部水平消元](J2/Local/Transport.lean)和[斜率下降](J2/Local/Descent.lean)适用于首列超过一个根且外部次数满足互素条件的局部表。[75 次的两条输入](J2/Double/Input.lean)都已从实际分支化为平方、立方共用边界的多项式对。

- [65 至 87 次证明导读](docs/lean-87.md)说明四条分支的换元、[有限开方](J2/Coefficients/Division.lean)、[消元](J2/Double/Reduce.lean)及[水平行筛选](J2/Sieve/Heights.lean)。[75 次](J2/Degree79.lean)和 [84 次](J2/Degree87.lean)的两条边均已闭合。

- [88 至 100 次证明导读](docs/lean-100.md)记录零根分支的格点限制、[有限精度留数](J2/Residue/Weight.lean)、[外侧重数传递](J2/Local/Sector.lean)，以及 $(66,99)$ 的六重根和八重根两支的消元。

- [101 至 111 次证明导读](docs/lean-111.md)说明格点递归、108 次的五支排除及正文 §2.3 的转置矩消元。

- [112 至 124 次证明导读](docs/lean-124.md)说明直接三重边的系数消元、非恒定最高行的留数界和对角线禁边定理。

- [125 至 131 次证明导读](docs/lean-131.md)说明指定极点的留数、24 层整数消元的内核核验和共轭三重根。

- [132 至 134 次证明导读](docs/lean-134.md)说明两个三次轨道的留数不相消，以及 §2.4 如何通过精确换元和一次变分排除两根配置。

- [135 至 139 次证明导读](docs/lean-139.md)说明同时控制两条边的消元、四重根的变分和八重根的反向整数表。

- [140 至 143 次证明导读](docs/lean-143.md)说明轨道分配、二重覆盖和五次多项式的消元。

- [144 至 146 次证明导读](docs/lean-146.md)记录一般母钟根矩、三重根留数、四条路径和分数分裂的整数证书。

- [147 至 149 次证明导读](docs/lean-149.md)说明 GD 首变分、两个方向的次数界、整数证书和二三次表的刚性。

- [150 至 155 次证明导读](docs/lean-155.md)给出零面积指数的单根结论、轻中心的整数测试、三次幂留数和有限加权开方。

- [156 至 159 次证明导读](docs/lean-159.md)说明四重覆盖、GD 唯一性、奇偶性和四层整数恒等式。

- [160 至 164 次证明导读](docs/lean-164.md)给出直接三重终角的参数化证书和中间边的留数传递，也记录 208、256 次已核验的两条单独分支。

- [165 至 167 次证明导读](docs/lean-167.md)记录十次列的六个 GD 矩、七重角的混合行列式和三层整数恒等式。

- [168 至 170 次证明导读](docs/lean-170.md)说明循环覆盖的留数、三个连续矩和六重根的三种分裂。
- [171 至 174 次证明导读](docs/lean-174.md)说明八重根的精确平方恒等式和一般外侧斜率的处理。
- [175 至 179 次证明导读](docs/lean-179.md)给出任意幂次的近似根提升和 $s=2r-1$ 的双根留数恒等式。
- [180 至 188 次证明导读](docs/lean-188.md)列出 11 条路径，并给出十一重角的模 19 约化和两个分支共用的局部三次式估计。
- [189 至 191 次证明导读](docs/lean-191.md)用有限精度的迹共振和反向次数界，合并最高行两个重中心的信息。
- [192 至 195 次证明导读](docs/lean-195.md)说明两个七重中心的共同换元、指定剩余域及八层系数消元。
- [196 至 199 次证明导读](docs/lean-199.md)说明二重覆盖、四七次反向表的好约化和九层消元。
- [200 至 206 次证明导读](docs/lean-206.md)说明三对单根的留数、共轭七重根的多项式交换，以及在模 29 约化中保持次数的一般引理。
- [207 至 209 次证明导读](docs/lean-209.md)说明八重角的两种标记、母钟排除相消、通用轴界和多个八重根的共同平方恒等式。
- [210 至 215 次证明导读](docs/lean-215.md)说明九重根的二次测试、十重根的有限换元和模 37 的分层消元证书。
- [216 至 219 次证明导读](docs/lean-219.md)说明有理原函数的极点计数、临界衰减时的共同平移和两种留数的联合检验。
- [220 至 223 次证明导读](docs/lean-223.md)说明九重母的标量方程、特征 31 的约化、一阶变分和四组消元证书。
- [224 次证明导读](docs/lean-224.md)列出六个次数对的八条路径，说明加权留数、七重角和整列不相消定理的用途。
- [225 至 227 次证明导读](docs/lean-227.md)列出十条路径，说明两点近似开方、30 次纯角多项式和六层消元。
- [228 至 230 次证明导读](docs/lean-230.md)说明十一重根的三阶矩和两个七重根的十七次根代数检验。
- [231 至 233 次证明导读](docs/lean-233.md)说明外边界的有理留数、双四重根的符号和母钟相容条件。

- [234 至 239 次证明导读](docs/lean-239.md)说明跨边八重根、十七重根的混合项判据和两阶变分。
- [240 至 242 次证明导读](docs/lean-242.md)列出十六条路径，说明高阶矩、十五重根的判别式和模 101 的幂次证书。
- [243 至 244 次证明导读](docs/lean-244.md)说明双八重根的径向母钟、六种端点比值和五轻平方条件。
- [245 至 249 次证明导读](docs/lean-249.md)说明交换三次留数、两个二重根的比值四次式和三个二重根的模 97 检验。

**404 次主定理尚未完成。** 完整覆盖和逐分支排除都需要独立证明。原文若只给结论或数目，不能直接作为 Lean 假设使用。
