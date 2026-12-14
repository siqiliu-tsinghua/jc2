# 250 至 251 次证明导读

[余表](../J2/TwoFifty/Table.lean)给出 250 次的六条路径。251 次没有新增路径。[公开定理](../J2/Degree251.lean)在特征零代数闭域上证明 $d\le251$ 的结论，[独立检查](../Checks/Degree251.lean)直接使用雅可比行列式和代数自同构。

## 六条路径

| 序号 | 次数对 | 母列与重数 | 排除方法 |
| --- | --- | --- | --- |
| [1](../J2/TwoFifty/First.lean) | $(100,250)$ | 二重覆盖，两个三重轨道 | 局部留数满足 $20uv^2=-9J$。总和消失迫使两处的 $u$ 相等，与[母钟的偶数行](../J2/TwoFifty/Clock.lean)矛盾。 |
| [2](../J2/TwoFifty/Second.lean) | $(200,250)$ | 二重覆盖，四重轨道 | [四重角的 GD 首项](../J2/GD/Four45.lean)非零。 |
| [3](../J2/TwoFifty/Third.lean) | $(100,250)$ | 十次列，六重 | 交换输出，取 $P^3$ 对 $Q$ 的余式。[成对分裂](../J2/TwoFifty/Pairs.lean)后用 $15v^3f'(z)^4=J$ 和 200 次的三次式排除相消。 |
| [4](../J2/TwoFifty/Fourth.lean) | $(200,250)$ | 十次列，六重 | [早分](../J2/TwoFifty/Early.lean)由中心四重根排除。[晚分](../J2/TwoFifty/Late.lean)在两个三重根处检验根式首项，和四次幂逼近矛盾。 |
| [5](../J2/TwoFifty/Fifth.lean) | $(100,250)$ | 十次列，八重 | 两端有限逼近给出三个缺项，分层消元见下文。 |
| [6](../J2/TwoFifty/Sixth.lean) | $(200,250)$ | 十次列，八重 | [四次幂和平方的逼近](../J2/TwoFifty/Powers.lean)在斜率 $17/4$ 的五重角上给出不相容的 GD 系数。 |

## 第 5 条的双端比较

文档 §3.45 的两端传标可用有限多项式除法实现。[原边](../J2/TwoFifty/Fifth/Frame.lean)的非零八重根终止于 $6/5$。以 $x$ 为局部参数，平移后的首列为 $Y^{16}(Y+z)^4$ 与 $Y^{40}(Y+z)^{10}$，其中 $z\ne0$。[反向斜率](../J2/TwoFifty/Fifth/Exterior.lean)可降到 1，或在斜率 2 分成两个 25 重根。[反演](../J2/Poles/ReverseFace.lean)保持面多项式并将平移阶数 $i$ 换成 $2-i$，因此母列的整除性在反向两块上给出[宽度二](../J2/TwoFifty/Fifth/Width.lean)。

在分裂情形，置 $V=x^{100}Q(1/x,Y/x^2)$。对 $n=2,4$，[两次提升](../J2/TwoFifty/Fifth/Lift.lean)给出首一多项式 $S_n,T_n$，满足
$$
 S_n^{10}\equiv Y^{40}Q^n \pmod{x^{\lceil24(n+1)/5\rceil}},
 \qquad T_n^{10}\equiv V^n \pmod{x^{5n+2}}.
$$
[公共范围定理](../J2/Approx/Overlap.lean)比较 $S_n$ 和 $Y^4T_n$ 的系数，配对指标满足 $i+u+2j=2(5n+4)$。消去十次幂差的余因子时，除首项之外的每一项都严格降低 $i+u$，首项系数 10 可逆。由 $j=3<4$ 得到[三个缺项](../J2/TwoFifty/Fifth/Moment.lean)
$$
 [x^{11}Y^3]S_2=[x^{21}Y^3]S_4=[x^{12}Y^3]S_2=0.
$$
未分裂时第三项直接由总次数界给出。

## 从角标到有限证书

[角方程](../J2/TwoFifty/Fifth/Angle.lean)归一为 $f=1+t+bt^2+ct^3$，其中
$$
 34992b^3-46824b^2+20751b-3058=0,\qquad
 208c=432b^2-336b+77.
$$
对 $2916b$ 的首一三次式用模 7 的 Frobenius 检验证明不可约。由此能对每个实际角选取模 103 的位，使 $(b,c)$ 约化为 $(86,68)$。[按层加权缩放](../J2/TwoFifty/Fifth/Initial.lean)使至少一个正层系数约化为 1。

[分裂系统](../J2/TwoFifty/Fifth/SplitRows.lean)的前三层各有 16 个主元。[未分裂系统](../J2/TwoFifty/Fifth/PlainRows.lean)用 $Q^{1/10},Q^{1/5}$ 的带因子提升，第四层方程消去第一层自由量的四次幂。两支都可[投影到第六层](../J2/TwoFifty/Fifth/Last.lean)，因为 $1+5,2+4,3+3$ 的交乘全零。[最后 14 个主元](../J2/TwoFifty/Fifth/LastRows.lean)迫使该层全零，与 $[Y^{17}]P(0,Y)=4z^3\ne0$ 矛盾。

[生成脚本](../tools/certificates/generate250_layers.py)提供线性组合，Lean 从[卷积定义](../J2/TwoFifty/Fifth/System.lean)重建方程并逐项验证。
