# 192 至 195 次

[次数定理](../J2/Degree195.lean)从 191 次的结论出发。[封闭路径表](../J2/OneNinetyTwo/Table.lean)只有六项，均在 192 次。较大次数为 193、194、195 的最小反例都不会进入表。

|次数对|穿越边 $(M,B)$|处理方法|
|---|---|---|
|$(144,192)$|$(12,4)$|在 $(40,8)$ 的中间边上同时比较两个[有限迹](../J2/OneNinetyTwo/Cancel.lean)。|
|$(144,192)$|$(33,12)$|在第三、第四次幂的列上使用[十一重角的反向表](../J2/OneNinetyTwo/Eleven.lean)。|
|$(128,192)$|$(48,16)$，十二重根|用[判别式递推](../J2/OneNinetyTwo/Twelve.lean)及八次情形的系数矛盾。|
|$(128,192)$|$(48,16)$，二重根|以 $(u,v)=(16,5)$ 和层数 23 应用[双根通则](../J2/Approx/DoubleTest.lean)。|
|$(128,192)$|$(56,8)$|以 $(u,v)=(8,1)$ 和层数 11 应用同一通则。|
|$(128,192)$|$(28,8)$|最高行有两个重数 28 的根。对两个七重中心共同换元，再用好约化排除。|

前五项合在 [OneNinetyTwo.reduce](../J2/OneNinetyTwo/Last.lean)。最后一项对应正文 §2.8 第 3 项。以下给出这一步的核验路径。

## 两个中心共用一张表

[水平根的约束](../J2/TwoSeven/Horizontal.lean)给出两个不同的中心 $0,t$。在有关的有理函数域中取
$$
 X=\frac{tu}{u-1},\qquad
 Y=\frac{B(u)+(u-1)^7 W}{u^4}.
$$
对指数 $e=2,3$ 的输出乘上 $u^{4e}$。[匹配](../J2/TwoSeven/Coordinates.lean)控制 $u=1$ 的展开，两个中心的边界控制 $0,\infty$。[联合输入定理](../J2/TwoSeven/Source.lean)同时传递支集约束和 Jacobian 方程。

作二次代换后，[系数窗口](../J2/TwoSeven/Window.lean)为
$$
 i\le 2e,\quad j\le 7e+i,\quad i+j\le 9e,\quad i+j\equiv e\pmod 2.
$$
记第一变量为 $x$、第二变量为 $y$。局部括号为 $(2P-xP_x)Q_y-P_y(3Q-xQ_x)$，右端为 $J(1-dx^2)^5$。最高斜边由 $h$ 决定，$x^i y^{7e+i}$ 的系数为 $\binom ei h^i$。

## 选取剩余域

用[有限商](../J2/TwoSeven/Quotient.lean)读出角方程，复用 168 次的七重角计算。[消元](../J2/TwoSeven/Quintic.lean)给出
$$
169z^5-5044z^4+3472z^3-39600z^2+59904z-110592=0.
$$
写成 $13z$ 的首一整系数方程后，[模 67](../J2/TwoSeven/Irreducible.lean)排除一次及二次因子。由不可约性及[指定根上的赋值环](../J2/Good/Root.lean)，可让 $z$ 约化为特征 1009 下的 609。[首行](../J2/TwoSeven/Residues.lean)的 19 个系数和括号常数 181 都在这个剩余域内确定。

[仿射输出变换](../J2/TwoSeven/Affine.lean)固定三个系数为零。把 $h,d$ 及所有 $i>0$ 的槽分别赋权 $1,2,i$，用[加权归一化](../J2/TwoSeven/Normalize.lean)让每项都在赋值环内，并使其中一项等于 1。这个步骤在原域里用到 $d=1$。约化后没有假设 $d$ 仍非零。

## 核验消元

[稀疏行](../J2/TwoSeven/Rows.lean)由局部括号逐项提取。第 1 到第 4 层的消元留下 $h,d$ 和 $Q$ 的六项，槽位为 $(1,20),(2,21),(3,20),(3,22),(4,19),(4,21)$。第 5 到第 8 层还分别给出 6、8、19、19 个必要方程。

[证书生成程序](../tools/certificates/generate192_layers.py)复算权 8 的系数矩阵，大小为 $157\times149$，秩为 149。[Lean 核验](../J2/TwoSeven/Powers.lean)只取所需的线性组合。先证 $Q_{1,20}^{\,8}=0$，代回后再证 $h^7=0$。两个权 3 参数用权 6 方程推出平方为零。其余四个参数依次由四次、三次、二次、二次幂消去。最后每个正层槽都为零，和归一化矛盾。

[检查器](../J2/Check/Modular.lean)在任意指定特征的域上证明这些步骤保真。构建时无需 Python。以下命令在装有 python-flint 的环境中重新生成数据并检查定理。

```sh
python3 tools/certificates/generate192_layers.py
lake build J2.Degree195
lake env lean Checks/Degree195.lean
```
