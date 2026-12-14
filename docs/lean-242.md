# 240 至 242 次证明导读

[筛表](../J2/TwoForty/Table.lean)的 16 条路径全落在 240 次。按小输出次数分组，160 次有 7 条，144 次有 4 条，180 次有 5 条。[前十五条](../J2/TwoForty/Reduction.lean)和[第十六条](../J2/TwoForty/Sixteenth.lean)在[总定理](../J2/Degree242.lean)中汇合。[独立检查](../Checks/Degree242.lean)用两个偏导的行列式和代数自同构重述结论。

## 留数的选择

下表的序号沿用 Lean 筛表中的顺序。分裂路径保留中间边，同一对输出次数有时需要不同的矩。

| 序号 | 局部判据 |
| --- | --- |
| [1](../J2/TwoForty/First.lean) | 两个三重簇的投影，四个单根上经校正的高阶矩 |
| [2、3](../J2/TwoForty/Twins) | 两个中心的平移与插值，分开处理整数分裂和四个共轭根 |
| [4、11](../J2/TwoForty/Nine.lean) | 嵌套分裂的外层列界及内部七重角 |
| [5](../J2/TwoForty/Fifth.lean) | 在有覆盖的边上控制侧向极点 |
| [6](../J2/TwoForty/Sixth.lean)、[9](../J2/TwoForty/Ninth.lean) | 反向权与分歧换元，检验共轭根上的贡献 |
| [7](../J2/TwoForty/Seventh.lean)、[12](../J2/TwoForty/Twelfth.lean) | 非首一多项式的主部及矩的整除条件 |
| [8](../J2/TwoForty/Eighth.lean)、[14](../J2/TwoForty/Fourteenth.lean) | 十一重根的角方程和局部系数 |
| [10](../J2/TwoForty/Tenth.lean) | 九重根的侧向级数 |
| [13](../J2/TwoForty/Thirteenth.lean) | 单中心展开与三重角不相消 |
| [15](../J2/TwoForty/Fifteenth.lean) | 平均值的共振条件与两个七重根的相容性 |
| [16](../J2/TwoForty/Sixteenth.lean) | 十五重根的判别式与两组谱恒等式 |

## 第一条路径的高阶矩

[终角幂差定理](../J2/GD/TerminalGap.lean)利用 GD 括号确定幂差的次数。[留数检测](../J2/Residue/Detection.lean)把余式次数严格小于分母次数减一的条件转成系数消失。两者使前三个高阶矩在不同中心的贡献可逐项比较。

[合并分式](../J2/TwoForty/Triple/Combine.lean)后，分子中的关键组合为
$$Q^3-P^4-cX^{12}PQ^2-dX^{24}P^2Q-eX^{36}P^3.$$
[逐阶相减](../J2/TwoForty/Triple/Subtract.lean)消去第 4、8、12 行。[第 15 行](../J2/TwoForty/Triple/Top.lean)由雅可比源项决定，乘入测试因子后恰好达到分母次数减一，给出非零贡献。

## 第十六条路径的三种方向

[局部分裂树](../J2/TwoForty/Fifteen/Directions.lean)留下 $1,5/4,13/10$ 三种方向。换元后的两个输出关于 $k$ 分别写成
$$ A k^2+B k+T,\qquad D k^3+E k^2+F k+G.$$
[谱恒等式](../J2/TwoForty/Fifteen/Spectra.lean)与 [GD 次数比较](../J2/TwoForty/Fifteen/Degree.lean)把 $4AT-B^2$ 的次数分别限制为至多 $10,9,10$。[整数方向](../J2/TwoForty/Fifteen/Integer.lean)直接由十次判别式的系数递推排除。

另外两个方向有 $\deg A=2q,\deg D=3q$，其中 $q=4,2$。首一化后，[幂差恒等式](../J2/Discriminant/Companion.lean)给出 $A^3-D^2$ 的次数恰为 $q+2$，除去 $X^2$ 并归一得到一个 $q$ 次多项式。其两个微分恒等式大幅减少了自由系数。[读出 25 行](../J2/TwoForty/Fifteen/Table.lean)后分两种情况。

- [方向 5/4](../J2/TwoForty/Fifteen/Eleven/End.lean)在特征零中逐步消元，迫使必要的首项消失。
- [方向 13/10](../J2/TwoForty/Fifteen/Tenfold/End.lean)有五个权一和五个权二的变量。[赋值约化](../J2/Check/Projective.lean)保证若有非零解，就有特征 101 的非零解。十个幂次证书却逐个迫使所有变量为零。[生成器](../tools/certificates/tenfold.py)只负责寻找组合，Lean 内核逐块检查等式。
