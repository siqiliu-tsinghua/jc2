# 165 至 167 次验收

[主定理](../J2/Degree167.lean)和[独立题面](../Checks/Degree167.lean)覆盖任意代数闭特征零域。按[路径表](../J2/OneSixtyFive/Table.lean)，这一区间只需排除两个次数对，均在 165 次。证明从实际的多项式对出发，不需要指定反向首标。

## $(110,165)$ 的十次列

[原列](../J2/OneSixtyFive/Column.lean)有零点一重。由 $4Sf'-5fS'=f$ 及 GD 正向矩得到七个两两不同的非零点 $z_i$。这些点包括 $S$ 在 $f$ 之外的根。令 $k_i$ 为 $f$ 在该点的阶，则
$$
0\le k_i\le 3,\qquad \sum k_i=9,\qquad
\sum (4k_i-5)z_i^j=0\quad(1\le j\le6).
$$
[根与矩](../J2/GD/Jet/Nodes.lean)和[重数分布](../J2/GD/Jet/Profiles.lean)的定理只依赖钟方程和次数等通用条件。此处排序后共十种分布。

在最高重数 $k$ 的点，只取首个可能非零的留数 $v$。设 $u$ 是 $f(z+Y)$ 在 $Y^k$ 的系数，$J$ 是局部括号中的非零常数。[终角计算](../J2/OneSixtyFive/Ten.lean)给出

| $k$ | 留数指标 | 方程 |
|---|---|---|
| 2 | 7 | $v^3 u^2=-J/3$ |
| 3 | 6 | $v^7 u^3=3J^2/49$ |

[留数分解](../J2/OneSixtyFive/Collect.lean)把总和为零的条件限制到最高重数的点。只有一个三重点的四种分布立即矛盾。其余六种由六个矩、不同点之间差非零和上表的幂律排除，详见[各分布的精确证书](../J2/OneSixtyFive/Moments)。

## $(99,165)$ 的七重角

正文 §2.7 用 $t=W^3/y^3$ 得到 $M_1=0$。单从当前反向界尚不能省去 $1/y,1/y^2$ 的平移项。本证明沿用正文后文处理七重角的两行矩方法，避免预设平移为零。所证的是 §2.7 的配置排除结论，没有单独断言其中每个中间式。

将七重根移至零点后，$f=Y^7(Y^2+pY+q)$。由于 $q\ne0$，若 $p=0$，钟方程在奇数次 $1,3,5,7$ 的系数相互矛盾，见 [SevenClock](../J2/OneSixtyFive/SevenClock.lean)。余下的两个根均为单根，且局部括号为 $J X^{22}$。以下记 $A_{ij}=[X^iY^j]A$。

1. [有限端清分母](../J2/OneSixtyFive/Quotients.lean)给出 $Y^6P^2=QA\pmod {X^6}$ 和 $Y^6Q=PB\pmod {X^9}$。两商的支集分别满足 $5i+2j\ge26,40$。$B_{6,5}$ 等于 $Q$ 除以 $P$ 的余式在 $X^6Y^{26}$ 的系数。
2. [首层](../J2/OneSixtyFive/Corner/Basis.lean)将 $P_{0,21},Q_{0,35}$ 归一为 1。若 $P_{2,16}=0$，由首层方程得 $P_{8,1}^5=0$，与非零括号矛盾。将 $P_{2,16}$ 归一为 1 后，消去 $Q$ 和两个商的首层。利用 $P_{8,1}\ne0$ 约去其三次幂，得到八个多项式关系。由[乘回恒等式](../J2/OneSixtyFive/Corner/Residue.lean)知 $A_{4,3},B_{6,5}$ 均非零。
3. 第六阶留数非零给出[外侧重数下界](../J2/OneSixtyFive/SevenOuter.lean)。结合外侧各根重数被 9 整除的限制，经过有限次剪切可使 [横向次数](../J2/OneSixtyFive/SevenCap.lean) 至多为 9 和 15。对剪切后的数据重新取两商。
4. [交换两坐标并取倒数](../J2/Moment/Turn.lean)，得到 $U,V$，其括号含因子 $X^{71}Y$。[留数估计](../J2/Moment/Estimate.lean)只要求源项被相应的 $X$ 幂整除。分别取 $U^2/V$ 和 $V/U$ 的前两项负幂系数 $(b,a)$ 和 $(d,e)$。第一行在阶 12 取等，故存在[共同平移](../J2/Moment/Shear.lean) $G$，使 $X^{12}\mid b, X^{15}\mid a+Gb, X^{21}\mid d, X^{24}\mid e+Gd$。支集界又给出 $\deg b\le12,\deg d\le21$。[消去平移](../J2/OneSixtyFive/Mixed.lean)得到
   $$
   A_{4,4}=0,\qquad A_{4,3} B_{8,1}=A_{5,1} B_{7,3}.
   $$
5. [原括号的三层卷积](../J2/OneSixtyFive/SevenRows.lean)在各自的最低权、加 1 和加 2 处取系数。[第一修正](../J2/OneSixtyFive/Corner/Linear.lean)把本层各系数写成一个参数的倍数。[第二修正](../J2/OneSixtyFive/Corner/Final.lean)加入两条矩方程，得到 $P_{0,22}=0$，与归一化前的 $P_{0,22}=3q^2p\ne0$ 矛盾。[总入口](../J2/OneSixtyFive/End.lean)将两次取商与全部支集变换接回原假设。

## 复核

```sh
lake build
lake env lean Checks/Degree167.lean
lake env lean Checks/Axioms.lean
```

如需重新生成整数恒等式，可用 Python 3.11、SymPy 1.14 和 python-flint 0.9 运行 `python3 tools/certificates/generate165.py`、`python3 tools/certificates/generate_seven.py`。Lean 验证不依赖 Python、浮点运算或模素数秩的提升。
