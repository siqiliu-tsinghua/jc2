# 387 次三八重根的二次余式消元

承接[中央分裂](lean-387-center.md)。标准形的三份证书均已通过 Lean 内核核验。搜索程序仅生成数据。

## 先去掉分母位置

记三根为 $u_i$，$f_i=F'(u_i)$，$g_i=F''(u_i)$，$d_i=N(u_i)$，$h_i=N'(u_i)$。
设 $D$ 为对 $d_i$ 的二次以下插值，$D_2=\sum d_i/f_i$，$Y_i=h_i-D'(u_i)$。
`Three.short_jet` 给出 $(X-b)N\equiv E\pmod {F^2}$，其中 $\deg E\le 2$。
故 $E=(X-b)D-D_2 F$，进而 $(u_i-b)Y_i=-D_2 f_i$。两式交叉相减并除以根差，得

$$Y_i Y_j=-D_2\big((u_j-u_k)Y_i+(u_i-u_k)Y_j\big).$$

这里 $i,j,k$ 是 0、1、2 的任一排列。没有除以 $u_i-b$ 或 $D_2$。
母方程和极点约束还给出

$$
(13F'L-FL')W-3FLW'=c\ne 0,\quad
L(u_i)d_i^3=L(u_0)d_0^3\ne0,\quad
5 f_i L(u_i) h_i=-(2 g_i L(u_i)+3 f_i L'(u_i))d_i.
$$

三个角中至少两个相同，重排使前两个相同。取 $\beta=(4-3\kappa_2)/(4-3\kappa_0)$，则
$d_1^2 f_0=d_0^2 f_1$，$d_2^2 f_0=\beta d_0^2 f_2$，$(\beta-1)(7\beta^2+13\beta+7)=0$。

## 良约化与参数

[Layout.impossible](../J2/ThreeEightyNine/Jet/Layout.lean) 在 1789 处对 `Three.positive` 给出的带符号配置作良约化。剩余域中的矛盾见 [Source.impossible](../J2/ThreeEightyNine/Jet/Impossible.lean)。[Three.no_two_three](../J2/ThreeEightyNine/TwoThree.lean) 将这一步接回特征零的中央分裂。
取新坐标使所有点相异，$u_i=s\tilde u_i+e$。此时 $d_i/d_0$ 的立方为单位，
$s h_i/d_0$ 可由导数关系给出，因而可将上述标量关系传到剩余域。
母方程可直接从约化的带符号配置重建。

特征 1789 下 $\beta=-m^2$，$m=193,241,724$，最后一个对应同角。
记 $q=d_1/d_0$，$h=d_2/d_0$，$\lambda=(u_2-u_0)/(u_1-u_0)$。
则 $q^2=(1-\lambda)/\lambda$，$h^2=m^2(1-\lambda)$。
取 $P=h/(mq)$，$R=h/m$，得 $P^2+R^2=1$，$R\ne0$。
令 $t=R/(1+P)$，$l=1-t^2,r=2t,v=1+t^2,\Delta=lrv$，则 $P=l/v,R=r/v,\Delta\ne0$。
仿射变换根并缩放 $d,L,W$，使

$$u=(0,v^2,l^2),\quad d=(vl,vr,mrl),\quad
L(u_i)d_i^3=\Delta^9,\quad c=13\Delta^{15}.$$

写 $\bar D=\Delta D=\sum (r,l,-mv)_i F/(X-u_i)$，$y_i=\Delta Y_i$。
上面的三条乘法关系仍成立，其中 $Y$ 和 $D_2$ 换为 $y$ 和 $l+r-mv$。

## 如何验证计算

[Python 生成器](../tools/certificates/generate387_jet.py) 中 `syst` 先构造 $L_0,W_0$ 的 Hermite 插值，次数至多 5。
由 $L_0$ 在三处的值与一阶导数可写 $L=L_0+F^2 A$，$\deg A\le3$。
再构造 $V=\Delta^{15}W_0+F^2 B$，$\deg V\le11$，并输出

$$ (13F'L-FL')V-3FLV'=13\Delta^{30}+F^4 C. $$

核验时只需要 $L_0$ 的六个读数和这条恒等式。
实际上对 $V-\Delta^{15}W$ 逐次剥去四个 $F$，每次在根处有非零因子 $(13-3j) f_i L(u_i)$，$0\le j<4$。
次数比较迫使 $V=\Delta^{15}W$，故 $[X^{11}]V=[X^5]B=0$ 及 $C=0$。

取 $[X^5]B,[X^0]C,\ldots,[X^8]C$ 十式。三个 $y$ 的权为 1，$A$ 的四个系数权为 2。
用上述三条乘法关系消去不同 $y$ 的混合项，以单项式乘到权 8，再归约。
共有 355 行 371 列，元素为 $\mathbf F_{1789}[t]$ 中多项式。
[C++ 搜索器](../tools/certificates/jet_kernel.cpp) 在一系列参数点求消去非常数列的插值基。
Python 在原矩阵上回代，得到 340 个非零乘子，其加权和为

$$ t^{17}(1-t^2)^{14}(1+t^2)^{14}
\begin{cases}1&m=193,241,\\ (t+6)(t+717)&m=724.\end{cases} $$

同角的两个例外恰好使 $l+r-mv=0$。分别代值，改用权 10 的 1195 行 831 列矩阵。
两处均有 697 个非零乘子，组合结果为 1。两份解在参数上做一次插值，组合结果为 $1+(t+6)(t+717)H$。Lean 分六段核验这条等式，每段检查上一段余式加上新增的行组合等于新余式。每一步只需要验等式，无需验证求解算法或矩阵秩。

在仓库根目录运行 `python3 tools/certificates/generate387_jet.py`，需 python-flint 0.9 及支持 C++17 的 g++。
中间文件位于 `.lake/tmp/jet387_search/`。生成的 [Case193](../J2/ThreeEightyNine/Jet/Case193.lean)、[Case241](../J2/ThreeEightyNine/Jet/Case241.lean)、[Case724](../J2/ThreeEightyNine/Jet/Case724.lean) 使用 [Block](../J2/ThreeEightyNine/Jet/Block.lean) 分别验证六个读数、母方程和组合。三份 `impossible` 的公理检查均通过。
