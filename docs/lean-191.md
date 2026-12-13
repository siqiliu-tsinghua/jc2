# 189 至 191 次验收

[主定理](../J2/Degree191.lean)和[独立题面](../Checks/Degree191.lean)覆盖 $d\le191$。[内核枚举](../J2/OneEightyNine/Table.lean)留下 $(126,189)$ 的一条路径。其最高行有两个重中心，不能在某一处把所有其他根都视为轻根。这里直接比较 $M_2$ 的导数，避免在局部形式 Laurent 级数中作积分。

## 迹与有限精度

若 $P_Y$ 表示偏导，令 $S=[Y^{-1}]Q/P$。对于常 Jacobian $J$，迹恒等式给出 $M_2'=-2JS$。在任意有限精度的局部表中，[单因子的共振定理](../J2/Trace/Piece.lean)也成立。具体地，设
$$
P=BV+X^N Z,\qquad Q=RV+HB+X^N T,\qquad
\mathcal J_{E,F}(P,Q)=JX^n,
$$
其中 $B$ 关于 $Y$ 首一，次数 $m$，$\deg_Y R<m$。模 $(B,X^N)$ 有 $Q\mathcal J_{E,F}(B,Q)=R\mathcal J_{E,F}(P,Q)$。在 $B$ 的有限首一代数内取二阶迹的 Euler 导数，得到
$$
2F=i+n<N\quad\Longrightarrow\quad [X^iY^{m-1}]R=0 .
$$
该式只用到多项式除法。$P$ 的最高行可以非常数。

## 合并两个重中心

设 $S=r/d$，其中 $d$ 是伪除法的分母乘 $P$ 的最高行。这里不要求约分。[换图比较](../J2/Residue/Compare.lean)在每个选定中心把 $X^6 S$ 化成列内留数的非零常数倍，连同共同因子保留等式。[八重角](../J2/Eightfold/Pole.lean)给出列留数的 0、1、2 阶项均为零，3 阶项非零。取 $E=6,F=9,n=13$，共振式又给出 5 阶项为零。

[逐点闭合](../J2/OneEightyNine/Rows.lean)把每个重中心都送入同一八重角。水平母多项式的次数是 54，每个重根的重数是 24，故除原点外至多还有一个重中心 $t\ne0$。它们都是至多三阶极点，轻根无极点。[反向次数界](../J2/Residue/Infinity.lean)给出 $\deg r+6\le\deg d$。[比较根的重数](../J2/Residue/Denominator.lean)即得
$$
r X^3(X-t)^3=C d.
$$
最后在原点写列留数为 $W$。由 $X^3(X-t)^3 W$ 的 7、8 次系数为零和 $W_5=0$，得到 $6t^2 W_3=0$，与 $W_3\ne0$ [矛盾](../J2/OneEightyNine/Local.lean)。
