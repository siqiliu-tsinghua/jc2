# 315 至 319 次的核验

[主定理](../J2/Degree319.lean)将最小反例的次数下界提高到 320。[独立检查](../Checks/Degree319.lean)用常数偏导行列式和代数自同构陈述结论。

[分段枚举](../J2/ThreeNineteen/Cases.lean)和[路径表](../J2/ThreeNineteen/Table.lean)留下 36 条路径，全部出现在 315 次。下表中编号按路径表从 1 开始。有些路径只在水平分组上有差别，因而共用排除定理。

| 编号 | 证明入口 |
|---|---|
| 1、3、17 | [向下一条边传递](../J2/ThreeNineteen/Transfer.lean) |
| 2 | [四次幂与十五次幂](../J2/ThreeNineteen/Quartic.lean) |
| 4、5 | [三处七重](../J2/ThreeSevens/Delay.lean)、[七重根的反向约束](../J2/ThreeNineteen/Seven.lean) |
| 6、15 | [水平分支的联结](../J2/ThreeNineteen/Links.lean) |
| 7、8 | [九份分组的首系数](../J2/NineSides/Amplitudes.lean)和[指标](../J2/NineSides/Index.lean) |
| 9、10 | [十二份上的有理幂](../J2/ThreeNineteen/Twelve.lean)、[两处五重](../J2/TwoQuintics/End.lean) |
| 11 | [五七比十重根](../J2/SevenTen/End.lean) |
| 12 | [五重终角](../J2/ThreeNineteen/Quint.lean) |
| 13、14、18 至 29 | [成对八重、十七重及八重的共同判据](../J2/ThreeNineteen/Direct.lean) |
| 16 | [三组二重根](../J2/TripleDoubles/Conflict.lean) |
| 30、34 | [九重与十五重的共同约束](../J2/WideNine/Paths.lean) |
| 31 至 33 | [十五份的轻根](../J2/LightRows/Fifteen.lean)、[二重分支](../J2/LightRows/Doubles.lean) |
| 35 | [两处或三处八重](../J2/Octuple/Finish.lean) |
| 36 | [两处六重](../J2/SixPair/End.lean) |

## 五七比十重根

[正文](jc2d_1_404.md) §5.2 至 §5.4 的关键是将两种根幂的系数放在同一坐标比较。形式化先取两个有限多项式 $A,B$，使它们分别与 $y^7Q^3/P^4$ 和 $y^8Q/P$ 相合到模 $x^6$ 和 $x^9$。用 $A_{ij}$ 表示 $[x^iy^j]A$。反向的[共同平移](../J2/SevenTen/Mixed.lean)和[共同二次坐标](../J2/SevenTen/Pair.lean)给出[三个可能条件](../J2/SevenTen/Input.lean)

$$
B_{67}=0,\qquad
A_{44}=A_{50}=0,\qquad
A_{44}=0,\quad A_{43}B_{81}=A_{50}B_{74}.
$$

[正向换元](../J2/SevenTen/Grid.lean)将原来的指数 $(i,j)$ 变为 $(t,n)$，满足 $i+31t=2n$ 和 $j+7n=m+109t$。四个多项式 $P,Q,A,B$ 分别取 $m=50,70,17,28$。因此各行在 $z=W^{-7}$ 下仍是普通多项式。首行的常源括号变为 $\theta_{7,5}(f,g)=c z^{17}$，其中 $f(0)=g(0)=1$，次数为 7 和 10。

取 $k=f^{1/5}$ 到模 $z^{36}$。[移位 Euler 方程](../J2/SevenTen/Flow.lean)恢复原变分的多项式生成元。[扣除首变分的迭代](../J2/SevenTen/Transport.lean)后，余下方程可再用同一方法处理。[整数共振](../J2/SevenTen/Resonance.lean)留下一个自由方向。为清掉分母，[首、次变分](../J2/SevenTen/Formal.lean)分别保存正文中 $11u$ 和 $22v$ 的系数。

从两个有理商读数时还要保留[常源修正](../J2/SevenTen/Correction.lean)。在混合行列式中，同一项的两个贡献[正好相消](../J2/SevenTen/Cancel.lean)。结合母钟给出的[非零斜率](../J2/SevenTen/Mother.lean)，三个条件分别与 $[z^3]k^2$、$u_{18}$、$L$ 的非零性冲突，消去自由方向时还使用 $[z^2]k\ne0$。

### 有限域证书

[一次良约化](../J2/SevenTen/Nonzero.lean)同时处理这四个条件。四者都用特征 73 的证书，因此低阶系数也无需另作模 17 的分类。零首项指 $f_1=0$，另一片取 $f_1=5$。两片的 $f_7$ 在良约化后都非零。

[分数幂表](../J2/Check/Lanes/BundleJet.lean)逐项检查 Euler 递推。[变分表](../J2/SevenTen/Recurrences.lean)检查加权卷积。最后验证 $f_7$ 的幂属于原方程生成的理想。零首项片使用第八幂，另一片使用第四幂。对权 37 的末式，最高检查到权 74。[分层消元程序](../tools/certificates/panel.cpp)只负责找出乘子，[Lean 证书](../J2/SevenTen/ThirtySeven.lean)把乘子直接代回原始多项式。核验无需安装搜索程序。

如需重新生成这批证书，在仓库根目录使用带 OpenBLAS 的 C++17 编译器及装有 python-flint 的 Python 环境。

```sh
c++ -O3 -march=native -std=c++17 tools/certificates/panel.cpp -lopenblas -o /tmp/panel73
OPENBLAS_NUM_THREADS=6 python3 tools/certificates/generate_seven_ten.py /tmp/panel73
```

## 另两种一般性约束

[任意阶矩阵子式](../J2/Minors/Bound.lean)的阶数下界与[反向次数上界](../J2/Minors/Reflect.lean)在取等时给出[质量分配的整除条件](../J2/Minors/Allocation.lean)。第 35 条中，三处八重根会迫使至少有六个单根，总次数只允许三个。

第 35 条的[两处八重根](../J2/Octuple/Eight.lean)给出两个可逆的四阶对角块。用 $X^3$ 代入后，八阶行列式的首项阶数为 $8\cdot9+2\cdot2(0+1+2+3)=96$。[换基与取首项](../J2/Minors/Weights.lean)的 `Minors.Table.order_of_entries` 把它还原成原主子式在第 32 阶的非零系数，与反向上界冲突。同一引理也用于 [360 次第 117 条](lean-360.md#第-117-条的主子式)。

第 36 条用[导数结式的局部阶数约束](../J2/Cusp/Terminal.lean)及[加权平方根的 GD 方程](../J2/GD/WeightedSqrt.lean)排除反向两种分裂。
