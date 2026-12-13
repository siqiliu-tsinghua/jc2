# 196 至 199 次

[次数定理](../J2/Degree199.lean)从 195 次的结论出发，用 [Sieve.remaining_complete](../J2/Path/Later.lean) 合并已知的排除定理。$(112,196)$ 的二重根属于[二重覆盖的一族](../J2/OneNinetySix/Double.lean)，其中 $g=28$、$s+1=2r$。筛后只剩同一次数对的三重根，对应正文 §2.8 第 4 项。

## 从二重覆盖到四次、七次表

[局部换元](../J2/OneNinetySix/Input.lean)保留两端正则性，在 $9/4$ 的临界斜率读出低权界。对两个输出作同一平移、倒数变换及剪切，得到[反向表](../J2/OneNinetySix/Reverse.lean) $P,Q$，其总次数分别至多 $4,7$。记 $F_4=P,F_7=Q$，则
$$
 [x^iy^j]F_e(x,y-cx^3-dx^2)=0\qquad (i+4j<e).
$$
[括号方程](../J2/OneNinetySix/Source.lean)为
$$
 (4P-xP_x)Q_y-P_y(7Q-xQ_x)
 =J\left((y-tx^4+cx^3+dx^2)^2+Dx^8+Ex^9\right),\qquad JE\ne0 .
$$

## 固定首行并作好约化

取首一归一化，写 $P(0,y)=y^4+y^3+by^2+zy$。[首行方程](../J2/OneNinetySix/Head.lean)和[消元](../J2/OneNinetySix/Septic.lean)给出 $b$ 的七次方程以及关于 $z$ 的线性式。把方程改写成 $168b$ 的首一整系数多项式，在模 61 下检查它与 $X^{61^i}-X$ 对 $i=1,2,3$ 都互素。这排除了次数不超过 3 的不可约因子，故[七次式不可约](../J2/OneNinetySix/Irreducible.lean)。

选取 $b$ 约化到 $342$ 的特征 $1009$ 赋值，得到[两个首行](../J2/OneNinetySix/Residues.lean)及 $J=129$。按 $y$ 的升幂排列，两个首行为
$$
 (0,407,342,1,1),\qquad(0,0,216,432,964,946,254,1).
$$
取[仿射规范](../J2/OneNinetySix/Affine.lean) $P_{4,0}=Q_{7,0}=Q_{3,4}=0$。按 $x$ 次数赋权，参数 $(d,c,-t,D,E)$ 的权分别为 $(2,3,4,8,9)$。由于 $E\ne0$，[加权整化](../J2/OneNinetySix/Normalize.lean)能使所有坐标可约化，并让某个正权坐标等于 $1$。

## 消去正权坐标

[方程](../J2/OneNinetySix/Rows.lean)由括号及[逆剪切的二项展开](../J2/Check/Shear.lean)给出。[生成器](../tools/certificates/generate196_layers.py)复算权 9 的 $44\times20$ 矩阵，秩为 20。Lean 核验的是更短的[逐层证书](../J2/OneNinetySix/Layers.lean)。消去线性主元后，除五个参数外只需保留 $v=Q_{1,6}$。先由权 5 的关系推出 $v^5=0$，再依次推出
$$
 c=0,\qquad d^2=0,\qquad -t=0,\qquad D=0,\qquad E=0.
$$
每一步只代入已经证明为零的坐标。最后核对所有正权系数均随之消失，这和保留的坐标为 $1$ 矛盾。
