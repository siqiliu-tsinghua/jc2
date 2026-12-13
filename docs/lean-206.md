# 200 至 206 次

[次数定理](../J2/Degree206.lean)调用后段筛选器。200 至 206 次恰好留下 $(150,200)$ 的两条路径，对应正文 §2.8 的第 5、7 项。两条路径都从原多项式对出发。[独立题面](../Checks/Degree206.lean)使用两个偏导组成的行列式和多项式代数的自同构。

## 六重根，$(M,B)=(40,10)$

[正向分裂](../J2/TwoHundred/Split.lean)从重数 $(2,6,2)$ 出发，在宽 $3/2$ 处把六重根分成四重根加两个单根，或者三对单根。

- [留数分离](../J2/Residue/Isolate.lean)把第 12 阶与交换后第 21 阶的读数集中到六重根。若不能得到所需的三对单根，第 21 阶读数必须非零。它给出更强的支撑界。再次分类时，四重根和两个单根的[三次幂近似](../J2/TwoHundred/Cube.lean)与该界冲突。这一步的合并定理是 [to_pairs](../J2/TwoHundred/Reduction.lean)。
- 对三对单根，[钟方程](../J2/TwoHundred/Sextic.lean)给出 $f(Z)=Z^6+8d Z^4+40d^2 Z^2+48d^3$，其中 $d\ne0$。每一对的两个留数相等，三位代表的留数之和为零。
- 取 $x=Z^2/d$。三个不同的 $x$ 恰是 $x^3+8x^2+40x+48$ 的根。[局部读数](../J2/TwoHundred/Contribution.lean)和[统一缩放](../J2/TwoHundred/Normalized.lean)给出 $v^3=t(15x^2+96x+448)$，其中 $t$ 为同一个非零常数。右侧除去 $t$ 后，三个值的和为 $336$，积为 $1792$。[三次恒等式](../J2/TwoHundred/Trace.lean)给出矛盾，因为 $336^3\ne27\cdot1792$。

## 共轭七重根，$(M,B)=(35,15)$

[原列](../J2/TwoHundred/Seven/Column.lean)的边界为 $Y(Y^2-a^2)^7$ 的三次、四次幂。经过[外侧降次](../J2/TwoHundred/Seven/Lower.lean)与[反向整除](../J2/TwoHundred/Seven/Reverse.lean)，得到常数项非零的首一三次式 $G$。保留重数做整除，因此 $G$ 的三个根可以重合。令 $L=G/a^2$，对 $e=3,4$ 两列作同一次[多项式交换](../J2/TwoHundred/Seven/Exchange.lean)
$$
T(X^2 L(Y),Y)=L(Y)^{2e}X^{-e}P(X,XY).
$$
[反代定理](../J2/Exchange/Scale.lean)从格点和逐行整除构造 $T$。

[角方程](../J2/TwoHundred/Seven/Model.lean)把两列送到一元多项式。归一化后 $\deg f=7,\deg g=9,f(0)=g(0)=1$，且
$$
3fg'-4f'g=\kappa X^{15},\qquad \kappa\ne0.
$$
因此 $g$ 表示 $f^{4/3}\bmod X^{16}$，第 10 到 15 次系数全为零。再取 $H=f^{5/3}\bmod X^{12}$，约定 $f_i=[X^i]f$。[消去前两层变分](../J2/TwoHundred/Seven/Compatibility.lean)得到四行、四列的行列式为零。行指标为 $i=0,1,2,3$，各列为
$$
A_i=(i+1)f_{i+1},\quad B_i=(6-i)f_i,\quad
D=(0,3f_1,2f_1^2,-9f_3+8f_1 f_2-2f_1^3),\quad
T_i=[X^{12+i}](5Xf'H-3XfH').
$$

### 为什么可以在 29 处检查

[一般约化引理](../J2/Good/Specialize.lean)处理单项式欧拉方程与另一个分数幂截断。记 $\theta_{m,n}(f,g)=mXf'g-nXfg'$，$q=\deg f+\deg g$。从 $\theta_{m,n}(f,g)=cX^q$ 构造[辅助多项式](../J2/Good/Balance.lean) $l$，满足
$$
q(f^m-g^n)=c X^q l,\qquad qgl-\theta_{n,1}(g,l)=q f^{m-1}.
$$
同时缩放四个多项式，使所有系数整且至少一个正次系数为单位。这里 $\max(4\cdot7,3\cdot9)=28<29$。若 $f,g$ 降次，第一式约化后给出 $f^4=g^3$，第二式的[次数与重数比较](../J2/Good/Survival.lean)迫使 $f=g=l=1$。截断方程随即给出 $H=1$，违反单位条件。行列式在 $X\mapsto aX$ 下乘以 $a^{19}$，故约化后依然为零。

[两张系数表](../J2/TwoHundred/Seven/Series.lean)由内核按[欧拉递推](../J2/Check/Jet.lean)逐行核对。另有[行列式展开检查](../J2/TwoHundred/Seven/Determinant.lean)。这七条方程在 $f_7\ne0$ 时经 [44 步消元](../J2/TwoHundred/Seven/Unit.lean)得到 $1=0$。每一步均验证整数多项式恒等式模 29 成立，再消去一个 $f_7$。可用 [Python 脚本](../tools/certificates/generate200.py)重生成数据，构建及验收只依赖 Lean。
