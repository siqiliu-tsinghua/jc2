# 285 至 287 次证明导读

[主定理](../J2/Degree287.lean)把最小反例的较大次数下界提高到 288。[独立检查](../Checks/Degree287.lean)从两个输出的总次数和非零常数 Jacobian 直接推出代数自同构。[候选角](../J2/TwoEightyFive/Cases.lean)共 12 个，经过[全路径筛选](../J2/TwoEightyFive/Table.lean)剩下三条路径，都在 285 次。

|次数对|首重数|排除定理|
|---|---:|---|
|171，285|7|[SevenPair.full](../J2/SevenPair/Columns.lean)|
|228，285|14|[Fourteen.second](../J2/Fourteen/End.lean)|
|190，285|8|[TwoEightyFive.third](../J2/TwoEightyFive/Third.lean)|

## 七重与八重

七重根以外只可能还有单根或另一个七重根。前者沿用单个七重根的宽度判据。后者在两个实际位置同时展开，比较[共同的奇次变分](../J2/SevenPair/Compare.lean)，得到极点和三次项两种必要条件。互补一次因子给出八次约束，经过[素数 2 处的 Eisenstein 判据](../J2/SevenPair/Place.lean)可在同一个 71 上方的赋值环中约化两个角。[两份 Bézout 恒等式](../J2/SevenPair/Finite.lean)排除了两种条件，允许两个角的参数分别取根。

八重路径只有一个高重根轨道。在反向表应用整体次数界，在正向表比较其余各点的局部极点阶，由[留数选择](../J2/Residue/Select.lean)得到目标系数为零。斜率 $7/3$ 的终端角由[分数幂判据](../J2/Eightfold/AngleLaw.lean)给出同一项非零。

## 十四重根与共同五行

[终端角](../J2/Fourteen/Column.lean)的两个多项式 $f,g$ 次数至多 11、14，常数项均为 1，满足 $\theta_{5,4}(f,g)=JX^{25}$，其中 $J\ne0$。[四个轻根的估计](../J2/Fourteen/Width.lean)把二阶组合的次数压到 18。[正反变分](../J2/Fourteen/Back.lean)与 [GD 算子](../J2/Fourteen/Tail.lean)给出[五条系数等式](../J2/Fourteen/Rows.lean)。记 $w=f^{1/4}$，记 $k_i=[X^i]w$。消去同一个前移参数后，[四行](../J2/Fourteen/Band.lean)还保留齐次关系 $xN=h^2$。

在 5 上方选取赋值环，把 $f,g$ 倒序为首一多项式 $F,G$。[剩余角](../J2/Fourteen/Mark.lean)分三类。下表在剩余域中写出 $f$。

|形式|处理|
|---|---|
|$1+X^5+tX^{10}$|[非零参数](../J2/FourteenA/Root.lean)在十次因子上保留特征 25 的修正，读到权 19。零参数见下节。|
|$(1+X)^4(1+tX^5)$|[参数 3 和 1](../J2/FourteenB/End.lean)分别对应四根单独成组、九根合并。四次块居中后，若写作 $X^4+uX^2+vX+c$，则[二次余式](../J2/FourteenB/Quartic.lean)给出 $6cu-2u^3+3v^2=0$。九根若一直同宽，[九次余式](../J2/FourteenB/Terminal.lean)直接给出重根。|
|$(1+X)^3(1+tX^5)$|[参数 0 和 3](../J2/FourteenC/End.lean)分别在原点留下八根和三根。利用负行的主元和齐次平方关系，分别与第四系数的阶及居中三次块的单性矛盾。|

## 原点六根

第一类的零参数给出 $\bar F=X^6(X+1)^5$ 和 $\bar G=X^{14}$。若原点附近的根提前分开，[局部对数留数](../J2/LogBlock/Rigid.lean)要求每个非零剩余点的重数满足 $25\mid 5r-4s$。在 $r\le6,s\le14$ 下有三种可能。

- [$(5,0)$](../J2/SixOrigin/Five.lean) 使 $k_3$ 的阶过低。
- [$(4,5)$](../J2/SixOrigin/Four.lean) 和 [$(3,10)$](../J2/SixOrigin/Three.lean) 使 $k_4$ 的阶过高。取内层剩余源项的四分之一阶作截断，两种情形共用[乘积四次项消失](../J2/SixOrigin/Vanish.lean)。

留下的等宽情形直接使用[缩放后的六次多项式及其十四次伴随式](../J2/SixMark/Second.lean)。记六次式为 $P$，伴随式为 $Q$。对 $XP'Q$ 除以 $P$，余式必须是常数。[首项表](../J2/SixMark/Read.lean)和[四行消元](../J2/SixMark/Rows.lean)另给两条权为 11、18 的关系。

计算采用五个变量，权为 $1,2,4,5,6$，分别取自缩放后四次根的第一、二、四个系数和六次式的一次、常数系数。权 4 变量 $k$ 非零。由[余式](../J2/SixMark/Eliminate.lean)先解出权 5 变量，再由权 44 的线性组合得到 $k^{11}=0$。这样保留了全部齐次坐标，也覆盖第一系数消失的情形。

## 复核

[有限证书脚本](../tools/certificates/)中以 `generate285_` 开头的文件可重建相应数据。正常构建只读取 Lean 源码。多项式除法、权截断、线性组合和模素数的幂恒等式均由 Lean 内核检查。
