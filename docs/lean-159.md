# 156 至 159 次验收

[主定理](../J2/Degree159.lean)给出 `J2.jc2_le_159`，域为任意代数闭、特征零的域。[独立检查](../Checks/Degree159.lean)直接采用偏导行列式和代数自同构。承接 [155 次](lean-155.md)，内核枚举的唯一路径为 $(104,156)$，母角 $(39,13)$，重数 3。对应正文 §2.2 的 `156-104-001`。

## 覆盖、首式与缺项

[Shift](../J2/OneFiftySix/Shift.lean) 在四重覆盖上记录第四斜率前的一、二、三次共移。[Quartic](../J2/OneFiftySix/Quartic.lean) 用一次平移吸收第一项，以无三次项的四次多项式吸收其余两项。复合恒等式与严格变换在边界处为一次保证可以回到原坐标读次数。[Frame](../J2/OneFiftySix/Frame.lean) 得到
$$
\deg_X P\le2,\quad\deg_Y P\le6,\quad\deg_X Q\le3,\quad\deg_Y Q\le9,\qquad
[P,Q]=JX^4+AX^2+BX+kY+d,\qquad Jk\ne0.
$$
令 $U=[X^2]P,V=[X^3]Q$，则 $2UV'-3U'V=J$。首一化并平移消去 $U$ 的五次项后，[Positive](../J2/OneFiftySix/Positive.lean) 用 GD 唯一性 `theta_unique` 确定 $V$。[Parity](../J2/OneFiftySix/Parity.lean) 比较余下五项得到偶、奇性。复用 [150 次的系数定理](../J2/OneFifty/Parameters.lean)，[Scale](../J2/OneFiftySix/Scale.lean) 将二式化为
$$
4Y^6+8Y^4+10Y^2+3,\qquad 32Y^9+96Y^7+168Y^5+140Y^3+63Y.
$$

## 四层整数恒等式

[System](../J2/OneFiftySix/System.lean) 读取 $-XY[P,Q]$ 的 $X^4,X^3,X^2,X^1$ 四层。第一层保留所有方程，后面三层各略去 $Y^1$，允许自由的 $A,B,d$。在 $X^1Y^2$ 加回变量 $k$。前三层依次确定 14、13、9 个系数，第三层再给出 4 个三次约束。最后 14 条方程含一条带 $k$ 的方程。由它们与三次约束的单项式倍数得到非零整数乘 $k$ 等于零。

`python3 tools/certificates/generate156.py` 可重建[证书](../J2/OneFiftySix/Proof.lean)。Lean 从二元多项式重新提取行，逐层检查代入和线性组合，最后由 `Fixed.impossible` 与非零条件矛盾。查看 [End](../J2/OneFiftySix/End.lean) 可追到原分支。

## 复核

```sh
lake build
lake env lean Checks/Degree159.lean
lake env lean Checks/Axioms.lean
```
