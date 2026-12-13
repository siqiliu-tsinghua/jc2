# 168 至 170 次验收

[主定理](../J2/Degree170.lean)与[独立题面](../Checks/Degree170.lean)覆盖任意代数闭特征零域。[闭合路径表](../J2/OneSixtyEight/Table.lean)给出四条可能路径，都属于次数对 $(112,168)$，约分后为 $(2,3)$。下表给出实际用到的必要条件。

| $(M,B)$ | $(u,v)$ | 排除方法 |
|---|---|---|
| $(35,21)$ | $(7,4)$ | [反向横截距](../J2/Path/Axis.lean)要求 $p d\le w$。唯一候选有 $p=2,d=7,w=7$。 |
| $(40,16)$ | $(8,3)$ | [三重覆盖](../J2/OneSixtyEight/Triple.lean)上三个共轭三重根的第十阶留数相等。其余根的贡献为零，留数总和为零与三重终角矛盾。 |
| $(42,14)$ | $(7,2)$ | [六重根](../J2/Sixfold/End.lean)只有三种分裂斜率，对应正文 §2.8 第一项。 |
| $(44,12)$ | $(4,1)$ | [七重角](../J2/OneSixtyEight/Seven.lean)的三个连续矩给出二阶行列式。 |

## 七重角的三个矩

记 $Z_{ij}=[X^iY^j]Z$。七重根移到零点后，$Y^7Q=PZ\pmod{X^8}$，商 $Z$ 满足 $2i+j\ge14$。[首层方程](../J2/OneSixtyEight/Rows.lean)来自局部括号和这条同余。在 $Z_{4,6}=0$ 的假设下它们推出 $P_{7,0}^3=0$，与括号的非零源矛盾。这个非零系数给出反端的次数界。剪切后重新取商，同样计算还推出 $Z_{5,4}\ne0$。

[转向后](../J2/Moment/Three.lean)三个矩 $a,b,c$ 在公共平移 $G$ 下变为 $a,b+Ga,c+2Gb+G^2a$，分别被 $X^{15},X^{18},X^{21}$ 整除。[行列式](../J2/OneSixtyEight/Det.lean) $ac-b^2$ 不随这次平移改变。读出 $36$ 阶之前的指定系数，得到
$$
Z_{5,4} Z_{7,0}-Z_{6,2}^2=0.
$$
把这个方程加入首层，[整数线性组合](../J2/OneSixtyEight/Nonzero.lean)推出 $Z_{4,6}^6=0$，矛盾。

## 六重根的三种分裂

[分裂树](../J2/Sixfold/Split.lean)记录零子、非零轨道和可能的整阶平移。[二重覆盖的二次换元](../J2/Sixfold/Frame.lean)产生源项 $\kappa(T+\beta+A z^2)$，$\kappa A\ne0$。斜率 1、2 的分支共用[分数幂正部的消元](../J2/Twisted/Small.lean)，在余式行中保留源项及共振项。

- [斜率 1](../J2/Sixfold/Linear/End.lean)给出三次近似平方根。因式分解和最高行迫使一个系数恒定。低行给出的判别式次数必须是 5，结合两分量的公共零点排除余下的两种情形。
- [斜率 2](../J2/Sixfold/Quad/End.lean)给出二次近似平方根。三次因子与四次因子的乘积正比于 $16T^7-56T^5+70T^3-35T$。比较五个高次系数，用整数恒等式得到三次因子是奇多项式，另外两个相关多项式是偶多项式。在零点求导，源项的一次系数无法满足最低行。
- [斜率 $11/5$](../J2/Sixfold/Last/Source.lean)直接取 $X=T, Y=T^5z$，两分量乘以 $T^8,T^{12}$。保留 $Y$ 的三、四、五阶平移。[正则性证明](../J2/Sixfold/Last/Regular.lean)通过一次多项式代入追踪原来的两个平移系数。所得四次式 $P$ 与六次式 $Q$ 分别满足 $3e\le i+3j, i+2j\le4e$，其中 $e=2,3$。

最后一支令 $R=\operatorname{localJac}_{8,12}(P,Q)$。[归一化](../J2/Sixfold/Last/Normalize.lean)给出 $P(0,Y)=Y^2(Y+2)^2, Q(0,Y)=Y^3(Y+2)^3$。只用 $[Y^{>2}]R=0$、$[Y^2]R$ 是非零的 $X^6$ 倍数、$R_{14,1}=0$ 和 $R_{17,0}\ne0$。第 2、4 层各给出一个平方等于零。第 6 层给出
$$
R_{6,2}=-15(P_{3,1}-2P_{3,2}+P_{1,3}P_{2,3})^2.
$$
于是第 7、8 层可以约去该非零因子，得到 $P_{1,3}=P_{2,3}=P_{5,1}=0$ 和 $P_{4,1}=2P_{4,2}$。再由第 11、14 层得到 $4Q_{8,2}=4Q_{4,4}P_{4,2}-3P_{4,2}^2$ 和 $2P_{7,0}=P_{3,2}P_{4,2}$。此时 $R_{17,0}=0$，矛盾。全部[消元](../J2/Sixfold/Last/Elimination.lean)由 Lean 内核重新计算并检查。

## 复核

```sh
lake build
lake env lean Checks/Degree170.lean
lake env lean Checks/Axioms.lean
```

三个生成器 [generate168.py](../tools/certificates/generate168.py)、[generate168_factor.py](../tools/certificates/generate168_factor.py)、[generate168_last.py](../tools/certificates/generate168_last.py) 只生成整数证书。构建和复核均无需运行 Python。
