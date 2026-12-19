# 101 至 111 次证明导读

[主定理](../J2/Degree111.lean)为 `J2.jc2_le_111`。域为任意特征零代数闭域，两个变量的多项式总次数都至多 111。[独立陈述](../Checks/Degree111.lean)展开了偏导行列式与代入同构。以下对应正文 §1、§2.3 及后面的矩计算。

## 区间筛选

[格点](../J2/Local/Grid.lean)记录支撑上 $i-Aj\equiv t\pmod B$。移到零子时传递格点，移到非零子时先用根轨道的总质量限制重数。[递归](../J2/Local/GridEnd.lean)给出保留实际反例的证明。[区间计算](../J2/Degree107.lean)用 Lean 内核算出 101 至 119 次共六个候选，较大次数只能为 108 或 112。对 108 次有如下五项。

| $(M,B)$ | 重数 | 核验入口 |
| --- | --- | --- |
| $(24,9)$ | 6、8 | [有理留数成为多项式](../J2/Residue/Polynomial.lean)，再由[外角](../J2/HundredEight/Corner.lean)及扩展到本支的 99 次比较排除 |
| $(30,6)$ | 3 | [三重分支](../J2/HundredEight/Three.lean)的平方提升和首个非齐次行 |
| $(28,8)$ | 4 | [两个对称极点](../J2/Residue/Mirror.lean)和 [5/3 临界式](../J2/HundredEight/FourTerminal.lean) |
| $(28,8)$ | 7 | [转置矩](../J2/Seven/End.lean)，详见下文 |

[MinBad.only112](../J2/Degree111.lean)还保留了 $(80,112)$ 的具体多项式分支，其排除见 [112 至 124 次导读](lean-124.md)。

## 七重根与有限矩

1. [临界余式](../J2/Seven/Entry.lean)的非零系数来自次数对 $(14,21)$ 的首式。对 $B=AS+R$，若 $\deg R\le11$，则令 $T=A-S^2$、$D=2R-ST$，适当调整常数后必有 $4SD=3T^2$、$8(B^2-A^3)=T^3+2D^2$。次数界给出矛盾。这一段和 99 次共用[同一个证明](../J2/NinetyNine/EightTerminal.lean)。
2. 由非零系数在外侧反向表上找到真正的极点，[有限次剪切](../J2/Seven/Cap.lean)后得到横向次数界 8 和 12。[转置](../J2/Seven/Transpose.lean)以 $XY^2$ 代 $X$，分别除以 $Y^{14}$ 和 $Y^{21}$。记 $H=Y-\alpha$，$\alpha\ne0$，则新表 $P,Q$ 在 $X=0$ 处分别是 $H^2,H^3$。
3. [首个非零行](../J2/Seven/Rows.lean)的齐次方程是 $4YHf'-((24-i)Y+iH)f=0$。在零点比较阶数得 $4\mid i$。[消去](../J2/Seven/Normalize.lean)第 4、8、12 阶共振后，有
   $Q^2-P^3=cX^{16}Y^4P+X^{17}D$，
   $D(0,Y)=H^2q$ 且 $4YHq'+(Y-17H)q=J\ne0$。
4. [有限开方](../J2/Double/Square.lean)得到 $P$ 模 $X^8$ 的平方根。取前五项为 $S$，其余为 $X^5W$。[次数界](../J2/Seven/Shape.lean)强制
   $P=S^2+2X^5T$ 与 $2Q=2S^3+6X^5ST+3X^{10}L$，
   $T\equiv SW$、$L\equiv SW^2\pmod{X^3}$，$\deg_X(S,T,L)\le(4,3,2)$。于是得到[五个矩条件](../J2/Seven/Moments.lean)
   $$3(T^2-SL)\equiv X^5(SW^3-cXY^4-X^2q)\pmod{X^8}.$$

## 平移消元与最后一步

这里保留正文 §2.3 的矩方法，采用以下直接的多项式恒等式收尾，省去对无穷远纤维的单独分类。

设 $W=a+bX+lX^2+O(X^3)$，$k=al-b^2$。将三个有限截断反序，以 $(t+b)/a$ 代入后清分母。[平移消元](../J2/Seven/Eliminate.lean)作为交换环上的等式证明，得到多项式 $G,U$ 满足
$$
q=aG,\quad a\mid G+3Hk,\quad k\mid a^6,\quad
3U^2=3k^2 H(G-Hk)-cY^4 a^4 .
$$
若 $k$ 有零点，则 $a,G$ 有公共零点，和 $q$ 的非齐次微分方程冲突。因此 $k$ 是非零常数。

[平方分解](../J2/Seven/Factor.lean)令 $M=H(G-Hk)$，得到 $V^2=M+(\nu Y^2a^2)^2$。由 $M$ 在 $\alpha$ 的单零点知 $\nu\ne0$。若 $a$ 为常数，右侧次数为 5。否则 $\deg M\le4$，两因子之差次数至少为 4，由此 $\deg a=1$，且有一个因子为常数。在 $a$ 的零点 $\gamma$ 有 $M'(\gamma)=0$，进而 $3(\gamma-\alpha)q''(\gamma)+10q'(\gamma)=0$。对 $q$ 的微分方程求导得 $64\gamma=39\alpha$，与[显式四次式](../J2/Seven/Quartic.lean)的非零值矛盾。
