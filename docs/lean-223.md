# 220 至 223 次

[区间定理](../J2/Degree223.lean)使用 [路径表](../J2/TwoTwenty/Table.lean)。上一区间建立的水平留数筛选之后，剩下的唯一路径是 $(165,220)$ 的九重母，即正文 §3.15 的 220-165-004。

## 从两个方向取同一组方程

[局部输入](../J2/TwoTwenty/Input.lean)同时容许 $(r,s)=(3,4)$ 和 $(2,5)$。在 $(45,10)$ 端固定非零九重根，按反向轴的实际宽度处理整块与两份五重。[中心化](../J2/TwoTwenty/Center.lean)和[物理轴的第四项](../J2/TwoTwenty/Quartic.lean)都允许两中心差为零。由[首修正](../J2/TwoTwenty/First.lean)与[第二修正的齐次余项](../J2/TwoTwenty/Remainder.lean)得到[单个标量同余式](../J2/TwoTwenty/Scalar.lean)。

取 $k^r\equiv f\pmod{X^{31}}$，$k(0)=1$。由纯角和 GD 系数唯一性也有 $k^s\equiv g$。把前缀条件写成齐次式后，[有限系统](../J2/TwoTwenty/System.lean)有七个坐标 $(m,u,y,c,l,A,w)$，两条二次式和十条线性式，其中 $my=u^2$。只读取 $k$ 的第 0 至 9 项和 $k^5$ 的第 23 至 30 项。[另一组次数](../J2/TwoTwenty/Corner.lean)在这八项上共振列全零，此处得到的只是 275 次相应分支的必要条件。

## 在 31 上约化

对 $(3,4)$，[整模型](../J2/TwoTwenty/Model.lean)保留 $f,g,k$ 的同余式，[射影伸缩](../J2/TwoTwenty/Projective.lean)保证约化后坐标不全为零。用[根的重数](../J2/TwoTwenty/Shapes.lean)及[系数收缩](../J2/TwoTwenty/Constant.lean)排除常比情形。令 $L_t=1+tX$，缩放后剩下三族 $L_1^{10}L_t^3$、$L_1^2L_t^3$、$L_1^{10}L_t^2$。[第三族](../J2/TwoTwenty/Mixed.lean)还满足 $2+21t+30t^2+10t^3=0$。

[常规消元](../J2/TwoTwenty/Verify/Regular.lean)后只有第一族的 $t=1$ 留下。固定 $f$ 的一次项后取[一阶变分](../J2/TwoTwenty/Variation.lean)，由第 25 项排除常数误差，再由[次数和整除性](../J2/TwoTwenty/Tangent.lean)得到 $q\ne0$、$X^2\mid q$、$\deg q\le 7$。[高次列](../J2/TwoTwenty/Tail.lean)换成 $L_1^{25}q$。将 $lq_2,\ldots,lq_7$ 当作六个独立坐标，[最后一次消元](../J2/TwoTwenty/Verify/Exceptional.lean)迫使它们全为零，且 $l\ne0$，矛盾。

## 证书与复核

[生成器](../tools/certificates/generate220.py)使用 python-flint 搜索线性组合。Lean 从方程重新计算各行，在 $\mathbf F_{31}[t]$ 中[检验四组恒等式](../J2/TwoTwenty/Verify/Data.lean)。先消掉 $m$ 的幂，再用 $my=u^2$ 消掉 $u$，最后逐一消掉其余坐标。第一族的最后一步带公因子 $(t-1)^2$，混合族按三次式的整倍数回填。特征 31 的域可以任意扩大。

运行 `lake build`、`lake env lean Checks/Degree223.lean` 和 `lake env lean Checks/Axioms.lean` 可复核总入口、标准表述和公理依赖。
