# 144 至 146 次证明导读

[主定理](../J2/Degree146.lean)用 [MinBad.skip](../J2/Path/Apply.lean) 把已证明的下界 144 和[完整路径表](../J2/OneFortyFour/Table.lean)合用。表由内核计算，四行都在 144 次。每行保留原多项式、水平行规范形、穿越边和所有中间边的见证。见[四行的排除](../J2/OneFortyFour/End.lean)与[独立检查](../Checks/Degree146.lean)。

## (108,144) 的两个三重中心

[一般母钟](../J2/GD/Jet/Clock.lean)中，若 $m f' S-n f S'=c f$，$f,S$ 首一，$d=\deg S>1$，源非零，则 $S^n-f^m$ 的次数为 $(n-1)d+1$。逆序后可用前 $d-1$ 项，取对数导数得到各阶 $0<j<d-1$ 的根矩。

[局部留数](../J2/Poles/Triple.lean)在 $(3,4)$ 的三重终角给出 $3J^2+60JT+100T^2=0$，其中 $T=u^2v^5$，$u$ 为剥去三重因子的首系数，$v$ 为该点的留数。这保证选中中心的贡献非零。[第二中心](../J2/OneFortyFour/Triple.lean)由总留数为零及其他重数的限制推出。两个留数必须互为相反数。

此时 $f=(X-a)^3(X-b)^3X(X-x)$，$S$ 有根 $0,x,a,b$，余下两根记作 $y,z$。[前四个矩](../J2/OneFortyFour/Moments.lean)给出 $5(a^j+b^j)-x^j=4(y^j+z^j)$。由[对称式](../J2/OneFortyFour/Symmetric.lean)得 $a(a-x)$ 和 $b(b-x)$ 的和为 $-6x^2$、积为 $3x^4$。两条留数等式因此不可能同时成立。

## (96,144) 的三条路径

- $(33,12)$ 的[八重根](../J2/OneFortyFour/Eight.lean)使用非常数最高行的多项式留数。第三项非零，反向支撑界达到等号，得到步长 11 的四次母式，沿用 135 次的排除。
- $(24,9)$ 先走过 $(36,12)$ 的中间边。[两表连接](../J2/OneFortyFour/Column.lean)在这条边上确定十八重块。去掉已知的 $X$ 幂后有八重根和一个单根。[留数等号](../J2/Residue/Equality.lean)把上界收紧到步长 6 的一次母式，应用 99 次证明中的整除与平方关系。
- $(36,12)$ 的九重根是正文 §2.5 的 $q=3$ 情形。[分裂表](../J2/OneFortyFour/Divide.lean)给出三种整数分裂和一个 $5/4$ 分裂。整数情形都归到上一条十八重块的同一个排除定理。分数情形用[五重块](../J2/OneFortyFour/Five.lean)证明余式第十三项非零，结合两个[下界](../J2/OneFortyFour/Band.lean)，再利用 132 次的可逆换元得到[窄表](../J2/OneFortyFour/Transfer.lean)。

在窄表中 $e=2,3$ 的两个分量满足 $i\le e,\ j\le 2e+i$。局部括号的右端为 $JY+W(X)$，$J\ne0$。[规范化](../J2/OneFortyFour/Start.lean)和[另一条边](../J2/OneFortyFour/Highest.lean)固定边界，用 $Q-aXP$ 消去一个自由项，然后将四层方程[逐项写到整数系数表](../J2/OneFortyFour/TableRows.lean)。两个输出的常数平移项保留在表内。

[生成程序](../tools/certificates/generate144.py)只搜索多项式等式的线性组合。Lean 对每个组合进行整数稀疏多项式运算，允许从平方为零推出原式为零。最后一张[单位理想证书](../J2/OneFortyFour/Proof/End.lean)证明方程组生成 1。构建不运行生成程序，无需假设外部计算的秩或约化正确。
