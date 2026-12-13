# 从 88 到 100 次的形式化证明

主入口为 [Degree100.lean](../J2/Degree100.lean)。[独立检查](../Checks/Degree100.lean)直接从
$P_XQ_Y-P_YQ_X=c\ne0$ 和 $\max(\deg P,\deg Q)\le100$ 构造存在于结论中的代数自同构。
系数域可以是任意特征零代数闭域。证明只涉及整数权、有限精度多项式和一元整除。

## 筛选和共同输入

在局部换元 $X=t^b,\ Y=t^a w$ 后，零根分支仍保留指数同余。
[Grid.lean](../J2/Local/Grid.lean) 记录 $i-Aj\equiv t_0\pmod B$，
[GridTree.lean](../J2/Local/GridTree.lean) 在同一次分裂检查零根与一个非零根的条件。
[Degree98.lean](../J2/Degree98.lean) 用 `decide +kernel` 验证 88 至 100 的候选，得到
$(66,99)$ 在 $(24,9)$ 处的两个可能重数 6、8。

[NinetyNine/Input.lean](../J2/NinetyNine/Input.lean) 归一化至
$$
 P(0,Y)=f^2,\quad Q(0,Y)=f^3,\quad
 (6P-XP_X)Q_Y-(9Q-XQ_X)P_Y=JX^{13},\quad J\ne0.
$$
其中 $f$ 首一且次数为 9，选中根移到 0。两分量的每个指数对满足
$i+4j\le72,108$。令 $R$ 为 $Q$ 对 $P$ 关于 $Y$ 的余式，考察 $[X^iY^{17}]R$。
这是 $Q/P$ 在 $Y$ 无穷远展开的 $Y^{-1}$ 系数中 $X^i$ 的系数。

## 有限精度的局部留数

[Piece.lean](../J2/Residue/Piece.lean) 用
$P=BV+O(X^N)$，$Q=R_B V+HB+O(X^N)$ 表示一个局部贡献，
$B$ 关于 $Y$ 首一，$\deg_Y R_B<\deg_Y B$，且 $B,V$ 在 $X=0$ 的特化互素。
[Lift.lean](../J2/Residue/Lift.lean) 逐阶用 Bézout 等式提升因子和分子。
若总留数某个系数非零，则至少一处局部贡献非零。

在外部次数 $E,F$、源指数 $E+F-c$ 下，重数 $k$ 的中心贡献满足
$$
 i+2E<N,\quad ck\le E,\quad [X^iY^{k-1}]R_B\ne0
 \quad\Longrightarrow\quad E\le(E+i-F)k.
$$
[Weight.lean](../J2/Residue/Weight.lean) 对 $(k,E)$ 字典序归纳。
换元把 $E,F,c,i$ 分别变成 $bE-ak,bF,bc-a,bi+a(k-1)$。
若重数未下降且还没到达 $E=0$，比较次高项可知 $b=1$，此时 $E$ 严格下降。
[Sharp.lean](../J2/Residue/Sharp.lean) 证明等号时在下一整数阶前不能丢失重数。
反转 $X$ 后 $E=66,F=99,c=2$，原指标 $i$ 对应 $40-i$，于是 $i>3$ 的系数为零。

## 六重根

[SixEnd.lean](../J2/NinetyNine/SixEnd.lean) 从四阶系数为零开始。在斜率 $1/3$ 处，
首列为 $g^2,g^3$，$g$ 是次数 6 的无重根多项式。消去 $Q^2-P^3$ 在阶 3、6、9
可能的共振，再用互素性做有限开方。得到
$3gW'-2g'W=4J$，其中 $\deg W=4$。四阶留数的消失给出
$W\equiv-12D^2\pmod g$ 和 $\deg D\le2$，所以必有等号。
微分方程的左边因而有非常数因子 $D$，与 $J\ne0$ 矛盾。

## 八重根

1. [EightEntry.lean](../J2/NinetyNine/EightEntry.lean) 在斜率 $1/3$ 的终端取得
   $2AB'-3A'B=J$。若三阶留数为零，同余迫使 $B$ 除以 $A$ 的余式次数至多 12。
   展开 $B^2-A^3$ 并比较次数得到矛盾。
2. [Sector.lean](../J2/Local/Sector.lean) 用两个 Euler 恒等式在同一首式上比较不同整数权。
   在 $w_1>0,\ d_wP>6w_0$ 的方向有 $2d_wQ=3d_wP$。当 $w_0\ne0$ 时，
   首式投影的每一根重数 $k$ 满足 $6\mid9k$、$6\mid2k$，故 $6\mid k$。
3. [EightOuter.lean](../J2/NinetyNine/EightOuter.lean) 将非零三阶留数反转。
   在经过 $(0,18)$ 的相关外边，某个根满足 $18w_1-6w_0\le k w_1$。
   整数平移消去斜率大于 1 的纯幂边。斜率等于 1 的十二重根用等号结论；
   若只余单项式，继续到 $2i+j\le18$。
   [EightCap.lean](../J2/NinetyNine/EightCap.lean) 利用投影指数间隔和权比排除继续向右的边。
   [EightSupport.lean](../J2/NinetyNine/EightSupport.lean) 合并为
   $i+j\le9e,\ i\le3e,\ 3i+j\ge8e$，其中 $e=2,3$。
4. 记 $f=X^8(X-\alpha)$，$H=X-\alpha$。反转并交换变量后，
   [EightScale.lean](../J2/NinetyNine/EightScale.lean) 取 $r=X^3H^2,\ s=XH^5$，
   通过 $P_{\rm new}(X,rY)=s^2P_{\rm old}(X,Y)$ 等式定义首一多项式。
   第二分量的八次项额外需要一个 $H$ 因子，由雅可比方程的十三次项推出。
   [EightBracket.lean](../J2/NinetyNine/EightBracket.lean) 用
   $M=6X-\alpha,\ D=XH$ 写出缩放后的微分算子 $eM-D\partial_X$。
5. [EightRows.lean](../J2/NinetyNine/EightRows.lean) 复用 [三次余式](../J2/Double/Cubic.lean)。
   压去二次项后得 $t^3+At+B=0$，$\deg A\le8,\deg B\le12$，故 $\deg t\le4$。
   另一行要求 $W=U^3t$ 满足 $-3(13MW-3DW')=JH^{22}$。
   [EightOrder.lean](../J2/NinetyNine/EightOrder.lean) 在 $\alpha$ 处比较最低次得到
   $\operatorname{ord}_{\alpha} W=22$，比较最高次得到 $\deg W=26$。
   $U$ 的每个根都必须是 $\alpha$，从而 $\deg U\le7$，$\deg W\le25$，矛盾。

本段的局部化和消元见 [SixEnd.lean](../J2/NinetyNine/SixEnd.lean)、
[EightEnd.lean](../J2/NinetyNine/EightEnd.lean)。中间研究稿的低次数推导用来定位证明目标，
Lean 没有假设已有的 99 次定理、外部支撑归约或数值枚举证书。
