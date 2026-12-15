# 279 次证明导读

[主定理](../J2/Degree279.lean)与[外部检查](../Checks/Degree279.lean)把最小反例的较大次数下界提高到 280。[七个候选角](../J2/TwoSeventyNine/Cases.lean)经[全路径筛选](../J2/TwoSeventyNine/Table.lean)后，只剩 $(186,279)$ 的高度 24 图。母多项式有两个八重根和八个单根，原点是其中一个单根。

## 两端不能相消

[双根坐标](../J2/Eightfold/Radial.lean)把两个八重根送到零和无穷。按照正文 §3.42，令 $M,G$ 的常数项为 1，次数分别至多为 8 和 6。逐行得到

$$
\sum_{i+j=k}(13-i-3j)M_iG_j=13(-1)^k\binom{14}k .
$$

记 $z=M_8$，$u=-G_6$。末行给出 $zu=1$。若两端留数相消，[角关系](../J2/Eightfold/Cancellation.lean)给出
$(z^2+1)(343(z^2-1)^2+400z^2)=0$。

[中间十三行](../J2/EightLight/Rows.lean)把每个系数到较近端点的距离作为权。第七行中 $M_4G_3$ 的乘子为零，实际只需权 5。[按权缩放](../J2/EightLight/Lift.lean)使得在特征 37 的剩余域中至少有一个非零坐标。这里包括齐次化变量，允许它约化为零。

六个相位按[交换端点](../J2/EightLight/Reflect.lean)配成三对。对代表 [6](../J2/EightLight/Phase6.lean)、[10](../J2/EightLight/Phase10.lean)、[11](../J2/EightLight/Phase11.lean)，分别从两端消掉 $M_1,\dots,M_7$。六条余式的组合迫使齐次化变量的 22 次幂为零，余下变量也依次为零，得到矛盾。由此[第三个留数非零](../J2/EightLight/Noncancel.lean)。

## 反向宽度和平方关系

第三个留数把[水平次数](../J2/Poles/ResidueCap.lean)压到 6 和 9。[共同平方关系](../J2/Eightfold/Paired.lean)与[因子变换](../J2/Eightfold/Factored.lean)进而要求 $M=L(L+dX^2)$，其中 $\deg L\le4$。

以两个因子的平均值 $L+dX^2/2$ 及乘积中间项 $M_4$ 为参数，得到[十四条齐次式](../J2/EightLight/SquareInput.lean)。消去 $G_1,\dots,G_6$ 后，[权 26 的证书](../J2/EightLight/SquareCert.lean)排除非零解。[最后的证明](../J2/EightLight/End.lean)将此结论应用到同一个母钟上。

两组证书都由[脚本](../tools/certificates/generate279.py)重新生成。见证由 [Lean 检查器](../J2/Check/Lanes/Power.lean)用整数乘法和无进位的系数编码核验。检查只依赖仓库中的 Lean 文件，无需运行生成器。
