# 336 次第 32 条路径的核验记录

本页记录 336-224-306 的证明进度。对应 [路径表](../J2/ThreeThirtyNine/Table.lean)的第 32 项，次数为 $(224,336)$。本页中的计算路线尚待 Lean 完整核验。

## 已通过 Lean 核验的部分

- [原表](../J2/Mother26/Frame.lean)和[分裂](../J2/Mother26/Split.lean)把非零的 26 重根分成两个 11 重根和四个单根。原点的重数是 6。
- [十一重角的第六系数](../J2/Mother26/Sixth.lean)非零。[两个共轭中心](../J2/Mother26/Positive.lean)的有向贡献相同。这给出[第 17 阶的非零一阶矩](../J2/Mother26/Seventeen.lean)。
- [二阶行列式](../J2/Mother26/Moments.lean)的第 34 阶非零。[反向分配](../J2/Mother26/Reverse.lean)和[两方向的次数界](../J2/Mother26/Window.lean)同时覆盖两中心重合与分离的情形。
- 另有一组独立的余项约束。[公共指数 72](../J2/Mother26/Normal.lean)和[平方近似的精确指数 17](../J2/Mother26/Square.lean)给出[两次除法](../J2/Mother26/Reduction.lean)。再取[两项消元式](../J2/Mother26/Minors.lean)后，余项宽度为 12 和 11，且两项首列都非零。

## 五个权重的计算路线

取原非零中心和指定的十一重中心均为 1 的单位。设 $t=x^{-1}$，$Z=t(y-1)$，反向中心为 $b,b+d$。记

$$
B=2b+d,\quad C=b(b+d),\quad V=(Z^2-BZ+C)/t,\quad u=V-1,
$$
$$
L=u^2(Z+V-B)-Cu,\qquad G(X)=(X-C)^2+B(X-C)+C,\qquad M=G(L)/V .
$$

在 $V=0$ 代入 $L=Z-B+C$ 给出 $G(L)=Z^2-BZ+C=tV$，因此 $M$ 可写成 $t,Z,V$ 的多项式。考虑五个权重

$$
u,\qquad uL,\qquad uM,\qquad uLM,\qquad uM^2 .
$$

将任一权重 $F$ 乘 $x^{11}$ 清除负次幂，目标是在 $[x^{28}][y^{-1}]x^{11}FQ/P$ 上比较两端。反向两方向次数界给零。正向原点处代入 $y=x^{5/2}W$ 时，$L$ 至多增长为 $t^{1/2}$，$M$ 有界。四个单根处 $L$ 至多增长为 $t^{1/2}$，$M$ 至多为 $t$。两组都可用留数阶数界检验。余下两个十一重中心的贡献相同。

在 $x=\epsilon^4$，$y=1+\epsilon^2(1+\epsilon W)$ 下，所需系数为

$$
u=2\epsilon W+\epsilon^2(W^2-B)+O(\epsilon^3),\qquad
L=4W^2+\epsilon(8W^3-(4B+2C)W)+O(\epsilon^2).
$$

设十一重角的小多项式首式为 $h^2 W^{22} f(W^{-2})$，$k_i=[X^i]\sqrt f$，$f(0)=1$。在母多项式上用 $w=Y^2-1$ 写出常数倍的 $w^{11}(1+(x_0-1)w+(y_0-x_0+1)w^2)$。一次变分向量场的二次项系数为 $(7+4x_0)/21$，常数项记为 $v$。令 $T=B+2v$，并定义两个线性泛函

$$
A_i=4^i k_{7+i},\quad -1\le i\le4,\qquad
H_i=\left(-\frac{1+x_0}{3}+i\frac{14-4x_0}{21}\right)A_i
-\big((1+2i)T+iC\big)A_{i-1},\quad 0\le i\le4 .
$$

以 $H(X^i)=H_i$ 和 $A(X^i)=A_i$ 表示。五个权重预期依次给出

$$
 H_0=H_1=0,\quad (H-A)(G)=0,\quad (H-A)(XG)=0,\quad (H-2A)(G^2)=0 .
$$

前两式去掉 $T,C$，接下来两式把首一二次式 $G$ 的两个低次系数消掉，最后一式只涉及母参数和角系数。计算时可直接把 $G$ 当作任意首一二次式。

## 有限计算的核验目标

母钟的两个方程见正文 §5.21。消去 $y_0$ 可得一个十次方程。角上的 Euler 方程可配一个次数至多为 6、常数项为 1 的辅助多项式 $l$。写 $\theta=X\,d/dX$，则

$$
27g=27fl-3l\theta f+f\theta l,\qquad
27 f^2=27gl-2l\theta g+g\theta l .
$$

在模 37 的探索中，先读第 1 至 11 项，逐项解出 $f$ 和 $g$。再读第 12 至 22 项，对 $l$ 的六个系数生成齐次方程。消去非零的首系数因子后，计算给出 42 维的商空间。五个权重导出的条件与母参数方程在这个空间中没有公共解。还须在 Lean 中核验约化不丢失非零项、各次消元和最后的互素性。

有限计算中的两个通用引理已核验。[编码](../J2/Mother26/Angle/Encoding.lean)证明，在权重相同且至多为 28 时，指数向量 $(a,b,c,d,e,f)$ 由 $207b+5c+46d+1179e+f$ 唯一确定。把这个整数作为一元指数即可直接做乘法。[整除检验](../J2/Mother26/Angle/Digits.lean)用基数 $2^{32}$，先验算系数和严格小于基数，再验商的每一位都小于 $2^{26}$。由于 $37\cdot 2^{26}<2^{32}$，乘回时不进位，所以一次检验即可证明所有系数模 37 都为零。

### 已核验的模 37 参数化

[角的系数识别](../J2/Mother26/Angle/Identify.lean)用两个 Euler 方程逐阶比较前 11 项，行列式为 $27^2+135n-6n^2$，随后得到 11 个剩余方程。[消元证书](../J2/Mother26/Angle/Saturation.lean)一共 84 步。每一步给出的等式形如

$$
l_6^j R+\sum_i A_i R_i=0,
$$

其中 $R_i$ 是已有方程。由于 $\deg l=6$，可以约去 $l_6^j$。额外一条等式证明若 $l_1=0$ 则 $l_6^4=0$，因此 $l_1\ne0$。

令 $t=l_2/l_1^2$。[连续乘法](../J2/Mother26/Angle/Chain.lean)从 $R_0=l_1^{20}$ 开始，在权重 22 验证 $l_2R_j=l_1^2R_{j+1}$，所以 $R_j=l_1^{20}t^j$。第 42 步给出一个首一方程 $p(t)=0$，并可把第 6 至 11 个平方根系数写成 $k_i=l_1^i v_i(t)$。[汇总结论](../J2/Mother26/Angle/Parameter.lean)不要求 $p$ 不可约，也不依赖商空间维数的外部计算。

安装 python-flint 后可以运行 `python3 tools/certificates/generate336_angle.py` 再生三份数据文件。正常构建只读取 Lean 源文件。
