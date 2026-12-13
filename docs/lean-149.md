# 147 至 149 次的形式化

[主定理](../J2/Degree149.lean)使用 [完整路径表](../J2/OneFortySeven/Table.lean)。这三次有且只有 $(42,147),(63,147),(98,147)$ 三条待排除路径。这里的“路径”含中间边与水平终点，反向根分配还会有多种选择。

## 两个七次分支共用的通则

[母钟矩](../J2/OneFortySeven/Moments.lean)和[母层缩放](../J2/OneFortySeven/Mother.lean)用前两个对数导数系数确定四重根分支的参数。四重中心记作 $w$，另一非零根为 $t$，钟多项式的剩余根为 $b$。两矩为
$$5w^j-t^j=3b^j,\qquad j=1,2.$$
消去 $b$ 得 $g=w/(w-t)$ 满足 $2g^2+g+2=0$。五重中心一支取 $g=0$。母层一并写成 $f=Y^{r+2}(1+Y)(1+gY)$，其中 $r=2,3$。

[首变分](../J2/GD/Flux/Apply.lean)适用于缺陷为 2 的局部括号。在首列为 $f^r,f^s$，外次数为 $rD,sD$ 的情形，若各根处满足
$$\mathrm{ord}_z P_1\ \ge\ r\,\mathrm{ord}_z f-1,$$
则存在一元多项式 $U$ 使
$$P_1=f^{r-1}(D f U'-f'U).$$
[有限阶提升](../J2/GD/Flux/Lift.lean)和[散度系数](../J2/GD/Flux/Extract.lean)给出原函数方程，[逐根消去分母](../J2/GD/Flux/Cancel.lean)保证 $U$ 是多项式。若只有一个重根，其他简单根的消失阶可由[首个斜率](../J2/GD/Flux/Simple.lean)自动得到。这里 $D=3$，$\deg f=6$，次数比较给出 $\deg U\le 2$。

[对角线定理](../J2/Local/Diagonal.lean)从所有上侧首式的重数整除推出同一对多项式在两个方向上的横向次数界。取某一根为零，另一根为 $d$。重合时得到更强的不等式 $2i+j\le 2m$。两种情形都满足[整除关系](../J2/Local/Rim.lean)
$$ (Z-d)^l\mid \sum_{i=0}^m [X^{m-i}Y^{i+l}]P\ Z^i,\qquad l>0.$$

## 从实际多项式到整数恒等式

[输入](../J2/OneFortySeven/Input.lean)使用实际反向边及正向重根的强制临界斜率。设 $e=r,7$ 分别对应 $P,Q$，$m=3e$。支撑满足
$$i\le 3e,\quad i+j\le6e,\quad 7i+(7-r)j\ge20e.$$
[消去自由项](../J2/OneFortySeven/Trim.lean)时按 $X$ 次数递增减去 $a X^{21-3rj}P^j$，每一步保留源项和两侧次数界。角式次项为零时会推出雅可比源项为零，非零时按 $X$ 缩放到 1。[方程组](../J2/OneFortySeven/System.lean)包含边界二项式、逐项局部括号、首变分和对角线整除的全部必要方程。五重分支角式 $W^{15}+W^8+hW$ 满足 $162h^3-162h^2+45h-4=0$，该关系也从方程组验证。

[生成器](../tools/certificates/generate147.py)逐层解线性方程，把消元结果恢复成整数多项式等式。它以模素数的主元选择一个候选子矩阵，再在有理数上求解。[关系检查器](../J2/Check/Relation.lean)从待验等式中逐次减去已证明关系的整数单项式倍数。两分支分别只需保留到第 17、15 层，最后[二次参数](../J2/OneFortySeven/Square/End.lean)的 176 项和[三次参数](../J2/OneFortySeven/Cube/End.lean)的 578 项组合都给出非零整数。证明对参数多项式的每个根同时成立。重新生成需要 Python 和 python-flint，已使用 0.9.0。编译仓库只需 Lean 与锁定的依赖。

## 二三次表

$(98,147)$ 对应正文 §2.2。[五条系数式](../J2/QuadraticCubic/Rows.lean)来自 $P=A t^2+b t+c$、$Q=B t^3+e t^2+f t+j$ 和 $[P,Q]=Jt^4$。移至二次式的临界点后，
$$H=4A^2c'-2Abb'+b^2A',\quad V=4A^2f-4Abe+3b^2B,\qquad HV=-Jb^4.$$
[逐根阶数](../J2/QuadraticCubic/Orders.lean)和[公共根](../J2/QuadraticCubic/Common.lean)先给 $b\mid c'$，再由[切向等式](../J2/QuadraticCubic/Tangent.lean)得到同一非零常数 $u$ 满足 $c'=ub,\ b'=2uA$。[首项比较](../J2/QuadraticCubic/Leading.lean)与母层平方矛盾。这条证明无需对辅助表中的参数逐一求秩。

[独立题面检查](../Checks/Degree149.lean)和[公理审计](../Checks/Axioms.lean)覆盖以上三支及主定理。
