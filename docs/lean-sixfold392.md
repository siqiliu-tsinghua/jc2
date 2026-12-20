# 392 次的六重根与 6 比 7 两行

[第 7 条](../J2/Sixfold392/End.lean)的入口是 `J2.ThreeNinetyFive.track7`。这里记录如何直接从两行雅可比等式消元。记号沿用 [第 5.83 节](jc2d_1_404.md) 的二次式，在局部坐标中保留非零常数。

## 两端的界

[分裂](../J2/Sixfold392/Fork.lean)发生于相对斜率 $11/5$。固定单根的下一面为 $19/6$，另五个单根共轭。二次换元并倒序后，[两行](../J2/Sixfold392/Table.lean)的权分别是 $4e$，其中 $e=6,7$。任何单项 $x^i y^j$ 满足 $i+2j\le 4e$。

- 在 $y\mapsto y-dx^3$ 后有 $5i+19j\ge19e$。
- 首行的另一根为 $a\ne0$。雅可比源被 $x^{38}$ 整除，故 [Perturbed.reach](../J2/Local/Perturbed.lean) 给出平移 $y\mapsto y+a+bx+cx^2+wx^3$ 后的界 $6i+19j\ge19e$。

由 [Wedge.layers](../J2/Sixfold392/Layer.lean)，若首个非零层是第 $i$ 层，则该层被 $y^l(y-a)^r$ 整除，其中 $l=\max(0,e-\lfloor 5i/19\rfloor)$，$r=\max(0,e-\lfloor 6i/19\rfloor)$。在 $i=1,2,3$ 两个下界都等于 $e$。首一化后与通过两端的二次式的幂比较，在 $x^3y^{11}$ 得 $w=d$。再用第 4 层定出 $t$，令

$$V=y^2-(a+bx+cx^2)y-adx^3+tx^4.$$

## 两行余项

记 $R=P-V^6$，选 $z$ 使 $S=6(Q-V^7-zx^4P)-7VR$。两者都被 $x^5$ 整除，仍满足对应的两端界。以 $[F,G]_{m,n}$ 表示 `localJac m n F G`，则 [System](../J2/Sixfold392/System.lean) 的等式是

$$[V^6+R,S]_{24,28}+7R[R,V]_{24,4}
=L\bigl(x^{49}+Bx^{48}+Ax^{38}(y-mx^5+nx^4+dx^3)^2\bigr),\qquad LA\ne0.$$

[候选表](../J2/Sixfold392/Cells.lean)用 $(i,j,0)$ 表示 $x^iV^j$，用 $(i,j,1)$ 表示 $x^iyV^j$，仅在 $i=19,23$ 的后一类把 $y$ 换为 $y+dx^3$。每次按首层抽取一项或两项，余式仍满足所有界。[Band.built](../J2/Sixfold392/Strip.lean) 据此将 $R,S$ 写成 17、23 项的线性组合，系数分别为 $p,q$。

## 直接比较系数

将等式乘 2，第二项写为 $7[R^2,V]_{48,4}$。[Pair](../J2/Sixfold392/Pair.lean) 用 $y\mapsto a+bx+cx^2-y$ 证明按 $1,y$ 分列的唯一性。[Mark](../J2/Sixfold392/Mark.lean) 计算单项对的贡献，[Ink](../J2/Sixfold392/Ink.lean) 将 $y^2$ 换回 $V+(a+bx+cx^2)y+adx^3-tx^4$。[Filter](../J2/Sixfold392/Filter.lean) 只忽略位置不合或已经证明系数为零的项。每个保留列表用 `decide +kernel` 核验，标量等式用 `ring` 核验。

1. [前 8 次比较](../J2/Sixfold392/Lead.lean)从 $x^{10}yV^9$ 开始，消去 $S$ 的 7 项。
2. [第 9–16 次](../J2/Sixfold392/Odd.lean)在 $x^{38}y$ 得到 $70a^2D^2=2LAa$，故 $D=p(19,0,1)\ne0$。借此消去 $R$ 中带 $y$ 且 $V$ 次数为正的 6 项，另消去 $S$ 的一项。
3. [最后一组](../J2/Sixfold392/Final.lean)再消去 8 项。令 $s=p(19,1,0)$，$U=7p(16,2,0)+3q(16,3,0)$。最后三次分别读 $x^{35}yV^2$、$x^{38}yV$、$x^{38}V^2$，给出

$$10aDU=0,\qquad 84D(as+D)=0,\qquad 10adDU-14s(as-8D)=0.$$

于是 $U=0$，$as=-D\ne0$，末式成为 $126sD=0$，矛盾。
