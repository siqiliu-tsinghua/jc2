# 400 次第 16 条的两个九重角

[路径表](../J2/FourHundred/Table.lean)第 16 条对应 400-300-049。两处水平质量都是 45，次数比 $3:4$。220 次的[单水平证明](lean-223.md)可提供纯角、首修正与模 31 约化。[FourHundred.track16](../J2/Pair400/End.lean) 已把两个角放到同一参数下比较并排除该路径。

## 已通过的引理

- [Contract](../J2/Pair400/Contract.lean) 从 220 次的收缩恒等式得到两族额外的六次约束。
- [Mark](../J2/Pair400/Mark.lean) 设 $L_a=1+a q$。每个非退化约化的三次根 $k$ 到 $q^{31}$ 为 $L_a^m L_b^n$，其中 $a\ne0$。$(m,n)=(24,1),(11,1),(24,11)$。前两族的 $b/a$ 等于 0、1 或分别满足 $\mathrm{tenTest}$、$\mathrm{twoTest}$。第三族 $b\ne0,a\ne b$ 且满足原三次式。
- [Cut](../J2/Pair400/Cut.lean)、[Mass](../J2/Pair400/Mass.lean)、[Signal](../J2/Pair400/Signal.lean)、[Secant](../J2/Pair400/Secant.lean) 在特征 31 下完成两侧首修正的比较。把首修正射影化为 $w(1-5D)k+u q(20-D)k$。先消去两侧的高重因子，再用余下的三次多项式比较。即使 $w=0$，只要坐标非零，同一 $w$ 的两侧前十项相等也推出两个标记的二项式积相同。常数角与任一非退化角也已分开。
- [Tangent](../J2/Pair400/Tangent.lean) 已排除各族的非零一阶差。设 $\ell=\delta k$，则 $p=k^2\ell,\;q_1=k^3\ell$ 在模 $q^{31}$ 下分别有 13、18 次代表。第一和第三族直接有 $L_1^7 q_1=L_t^n p$，第二族有 $q_1=L_1^{11}L_t p$。由此抽出 6 或 7 次的多项式代表。[Difference](../J2/Pair400/Difference.lean) 从首修正之差逐阶恢复 $\ell$，把次数界代入[检验](../J2/Pair400/Test.lean)。[五组证书](../J2/Pair400/Data.lean)使用[生成器](../tools/certificates/generate400_pair.py)求线性组合，逐项由内核核验。
- [Unique](../J2/Pair400/Unique.lean) 的 `J2.Pair400.same` 在特征零下完成第 3 步。[Model](../J2/Pair400/Model.lean) 选择公共尺度，[Ray](../J2/Pair400/Ray.lean) 将原式和差式射影化，[Lift](../J2/Pair400/Lift.lean) 归一化两根之差，用模 31 的相等性和一阶差消元得到特征零的相等性。该定理仍需两端首修正前十项相等的输入。
- [Obstruction](../J2/Pair400/Obstruction.lean) 的 `Root.obstruction` 已排除第二修正中常数共振列为零时的非零解。使用 [ShortRows](../J2/Pair400/ShortRows.lean) 的六行和一个二次关系。$c$ 列取 $qk$，权重为 1。[三份证书](../J2/Pair400/SixData.lean)由[生成器](../tools/certificates/generate400_six.py)构造，[Six](../J2/Pair400/Six.lean) 逐项还原。前两族适用于任意参数，第三族只用三次式。
- [Response](../J2/Pair400/Response.lean) 已证明 `Balanced.unique`。设 $T$ 次数至多 22 且 $kDT-5(Dk)T+q^{21}(h\cdot\mathrm{correction}+c qk)$ 被 $q^{31}$ 整除。当 $T(0)=0$ 时，$T=q^{21}(A+wq)$，上述六行消元推出 $h=c=0,T=0$。任取两个 $h=1$ 的解，交叉消去常数项，因此 $c,T$ 唯一。
- [Resolution](../J2/Pair400/Resolution.lean) 已从归一化的 `Angle` 导出首修正、第二修正和方差恒等式。平移为 $H_0=H+3(7a^2/5)qf$，$I_0=I+4(7a^2/5)qg$。220 次的 `LocalFrame` 抽出不需要 `Physical` 的公共部分，原有 `Frame` 保留物理条件。`TwoTwenty.End` 的 2771 项构建及 `TwoTwenty.exclude` 独立公理检查已通过。
- [Compare](../J2/Pair400/Compare.lean) 的 `J2.Pair400.compare` 已证明第 3、4 步。在两端 `Angle` 和 `Prefix` 成立、$a^7J=b^7J'$ 的条件下得到 $a=b,f=f',F=F',H=H'$。第二修正系数是 $-50(ab+7a^2/5)$。现在缺第 1、2 步的几何输入与第 5 步的回代。
- 无穷远处的公共平移已由 [Distant](../J2/Pair400/Distant.lean)、[Unsplit](../J2/Pair400/Unsplit.lean) 和 [Far](../J2/Pair400/Far.lean) 核验。保留两端距离 $d\ne0$，在第一端取 $U=x^{15}P(x,Y/x^5)$、$V=x^{20}Q(x,Y/x^5)$，源为 $Jx^{31}$。`Outward.obtain_outer` 先取零常数平移 $b$ 把 $(1,6)$ 的上界降至 $(1,4)$ 的 $255,340$，再在反转后以同一 $p$ 得到 `Deep 8 240` 和 `Deep 8 320`。若在斜率 $0<a/b<8$ 提前分裂，两种整除条件先迫使每个正重数均为 15，再得 $2(8b-a)\mid a$。此时 $b\nmid 2a$，稀疏性强迫有根重数至多 10，矛盾。
- [Clear](../J2/Pair400/Clear.lean) 已用两个互素因子合成 `Raised (X*(X-C d)) n P R`，也即 $R(x,T^5Y)=T^n P(x,Y)$。在 [Reverse](../J2/Pair400/Reverse.lean) 中，乘上第二端因子后，外权从 $(1,4)$ 变到 $(1,9)$，反转后第二端因子变为 $1-dX$。其常数项为 1，故可以传递八阶界。[Shear](../J2/Pair400/Shear.lean) 的 `Outward.small` 用一次公共平移把总次数降到 $30,40$，再加线性多项式匹配两端中心。
- [Site](../J2/Pair400/Site.lean) 与 [Twin](../J2/Pair400/Twin.lean) 已由第 16 条推出 $0,d$ 两处重数 45、两个非零九重中心以及各自的 $(2,1)$ 下界。[Center](../J2/Pair400/Center.lean) 与 [Bridge](../J2/Pair400/Bridge.lean) 的 `bridge` 已得到 $R,S,\Phi$，满足 $R(u,T^5Y-\Phi)=T^{15}P$ 及另一式，$\Phi(0),\Phi(d)\ne0$，总次数分别至多 30、40，两端下界为 27、36，并保留精确的边多项式。`Bridge.other` 交换两端。取 $Z=(x-1)/d,\ u=x/Z,\ W=y/Z$，用 $Z^{30}R(u,W)$ 和 $Z^{40}S(u,W)$。此处纵坐标比下方 $d=1$ 方案多除以 $d$，两端常数为 $-\Phi(0)/d,\Phi(d)/d$。在分式域中用 `TwoRoots.Differential.bracket` 得到源 $-Jd^{-8}x^{31}(1-x)^7$。
- [Swing](../J2/Pair400/Swing.lean)、[Flip](../J2/Pair400/Flip.lean)、[Value](../J2/Pair400/Value.lean) 和 [Jacobian](../J2/Pair400/Jacobian.lean) 已核验换元。令 $Z=(x-1)/d$，`faceSide d r R` 是 $Z^{10r}R(x/Z,y/Z)$，$9r\le 2i+j\le 11r$。交换中心精确对应 `reindex (dir 1 1) (10*r) 1`。`Bridge.value` 给出 $x^{5r}P(x/Z,(y+Z\Phi(x/Z))Z^9/x^5)$。`rotated` 的源为 $-J d^{-8} x^{31}(1-x)^7$，故换端不改标量源。将单项式 $(i,j)$ 换为 $(i,2i+j-9r)$，读出 `Angle` 和物理前缀。
- [Band](../J2/Pair400/Band.lean)、[Mirrored](../J2/Pair400/Mirrored.lean)、[Polar](../J2/Pair400/Polar.lean)、[Read](../J2/Pair400/Read.lean) 和 [Normalize](../J2/Pair400/Normalize.lean) 已将支集按 $q=x/y^2$ 重排。`Band.angle` 给出前三行的标准方程，`Band.eq_of_rows` 把第一个多项式的对称性归约到前三行相等。由 `Bridge.value` 推出沿两端曲线平移后的第 0、1、2 行依次被 $q^{15},q^{10},q^5$ 整除，再提升共同的 `Prefix`。
- [Curve](../J2/Pair400/Curve.lean)、[Pencil](../J2/Pair400/Pencil.lean)、[Regular](../J2/Pair400/Regular.lean) 和 [Depth](../J2/Pair400/Depth.lean) 已核验这三层整除。取 $E\equiv qD^2(E-d),\ D\equiv(1-qD^2)\Phi(E)/d\pmod{q^5}$，代入 $y=D+q^5Y,\ x=qy^2$。`Bridge.depth` 只用三项标准公理。下一步取 $W=ak+By+q b k'y^2$，用中间行确定 $B$。若两端均相等至 $q^n$，二阶导数条件推出 $W(q,D)$ 至少含 $q^{\min(n,5)}$。其平方在 $1\le n<10$ 时至少含 $q^{n+1}$，故误差的第 $n$ 阶及其一阶导数在 $y=-a$ 都为零。由反向行公式该阶只余一次、二次两项，必全为零。
- [Short](../J2/Pair400/Short.lean)、[Improve](../J2/Pair400/Improve.lean)、[Middle](../J2/Pair400/Middle.lean)、[Cube](../J2/Pair400/Cube.lean)、[Flank](../J2/Pair400/Flank.lean) 和 [Supply](../J2/Pair400/Supply.lean) 完成上述提升。`Flank.both` 从共同中间行求 $B$，同步推出两张模 $q^{10}$ 的三次幂表。`Side.symmetry` 用 `compare` 得到第一个多项式在反转下不变，已单独检查仅依赖三项标准公理。
- [Fixed](../J2/Pair400/Fixed.lean) 和 [End](../J2/Pair400/End.lean) 在 $(-1,0)$ 计算反转作用。$15P-xP_x$ 和 $P_y$ 在该点都等于自身的相反数，与雅可比源非零矛盾。分支构建 2889 项通过，`J2.FourHundred.track16` 的公理检查仅有 `propext`、`Classical.choice`、`Quot.sound`。

## 证明概览

为简明起见，下面用 $d=1$ 记坐标。形式化证明保留任意 $d\ne 0$。

1. 把物理横坐标归一到两处 $U=0,1$。取 $T=U(U-1)$，$V=T^5Y-\Phi(U)$，其中 $\Phi$ 使两处的九重子都居中。再令 $x=U/(U-1),\,y=(x-1)V,\,q=x/y^2$。$F=x^{15}y^{-27}P$ 和 $G=x^{20}y^{-36}Q$ 在 $q,y$ 上是多项式，$y$ 次数至多 6、8。两行的对数括号分别用 $D-15,E-3$ 和 $D-20,E-4$，$D=q\partial_q,E=y\partial_y$，源为 $Jq^{31}(1-qy^2)^7$。反向取 $y'=1/(qy)$。
2. 由物理多项式性，在 $q^{10}$ 以前，$F$ 等于 $(A k+y B+q y^2 C k')^3$。两端都由首修正确定同一个 $B$。中间首系数归一到 1 后，$B=(1-\frac3{13}D)k+u q(\frac92-D)k$，另一端同式用 $k',u'$。
3. 现已证明这两张首修正的前十项相等迫使 $k=k'$ 至 $q^{31}$。先用模 31 约化比较两张式子的对数导数。若约化相同，用归一化的差 $(\delta f,\delta g)$。此时 $4g\delta f=3f\delta g$，两首行有公根，故模 $q^{31}$ 的等式是多项式等式。把 $\delta k$ 的前十项从首修正递推后代入次数界。实际证书直接并入两条六次约束。
4. 第二修正的源在两端分别有 $-7A^2 q,-7C^2 q$。交叉消去常数共振参数后，六行齐次系统的消元足以推出 $A^2=C^2$ 和第二修正余项相等。由首行的 $A^7=C^7$ 得 $A=C$，代回得到前三行相同。
5. 首三行与反向首三行一致给出 $P$ 在 $x\mapsto1/x,y\mapsto y/x$ 下不变，固定点 $(-1,0)$ 处归一化多项式 $x^{-15}P$ 的一阶导数全零，与非零雅可比矛盾。
