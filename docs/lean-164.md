# 160 至 164 次验收

[主定理](../J2/Degree164.lean)给出任意代数闭特征零域上的 `J2.jc2_le_164`。[路径表](../J2/OneSixtyTwo/Table.lean)由内核算得两项，分别在 160 次和 162 次。[独立题面](../Checks/Degree164.lean)只用两个多项式、雅可比常数和次数界。

## §2.1、§3.5 的直接三重终角

[局部换元](../J2/Direct/Input.lean)与 [112 次](lean-124.md) 共用。四条系数方程见 [Convolution](../J2/Direct/Convolution.lean)，最高权缺项与两个非零因子见 [Scale](../J2/Direct/Scale.lean)。首一化后 $g=b_{2k+1}$ 满足
$$
12(2k+1)^2g^2-12(2k+1)(k+1)g+(k+1)(3k+2)=0.
$$
[Series](../J2/Direct/Series.lean) 和 [Slots](../J2/Direct/Slots.lean) 将这些条件变为按 $k$ 编号的有限方程。每层依次确定 $c,d,E,b$ 的相关系数。主元反演以乘回原方程和检验整倍数实现，不必选定 $g$ 的一个根。

| 次数对 | $k$ | 验过的消元 |
|---|---|---|
| $(112,160)$ | 3 | [权 15](../J2/Direct/Three/End.lean)给出 $a_3^{15}=0$，于是 $d_0=0$。 |
| $(144,208)$ | 4 | [权 22](../J2/Direct/Four/First.lean)消去 $a_4$，再在[权 16](../J2/Direct/Four/End.lean)消去 $a_3$ 与 $a_2a_0$，得到 $b_1-a_0a_2=0$。 |
| $(176,256)$ | 5 | [权 31](../J2/Direct/Five/First.lean)和[权 27](../J2/Direct/Five/End.lean)分别消去 $a_5,a_3$，得到 $d_0=0$。 |

后两项是[单独的分支定理](../J2/Direct/Later.lean)。涵盖 208、256 次的完整区间证明分别见 [209 次定理](lean-209.md)和 [259 次定理](lean-259.md)。256 次用权 31 的直接恒等式避开 §3.6 在权 30 的一维余核。[验证器](../J2/Check/Target.lean)检查完整整数恒等式。`python3 tools/certificates/generate_direct.py 3 4 5` 可用 Python 3.11 以上及 python-flint 0.9.0 重建，构建 Lean 本身无需运行 Python。权 31 证书约 11 MB，首次编译需要数分钟。

## 中间边的严格留数界

[Passage](../J2/Residue/Passage.lean) 和 [Gap](../J2/Residue/Gap.lean) 证明一般的严格不等式与整组移交。[两条列的连接](../J2/Path/Column.lean)用单项式重排的精确等式处理相隔多个斜率的情形。[分支接口](../J2/Path/Passage.lean)保持分母、指定根和精度。

$(108,162)$ 的正中间边 $(42,12)$ 给出外部次数 $60,90$，中心阶 18。反向读数为 $108,162$ 和指标 58，$24(108+58-162)=96<108$，故正向指标 33 的总留数为零。其余六份满足 $6(60+33-90)<60$。中央十八份跨过斜率差 3 后，指标变为 $33+3\cdot17-81=3$。[此时](../J2/OneSixtyTwo/Between.lean) 单根贡献为零，八重中心贡献由 [144 次的终角定理](../J2/OneFortyFour/Eight.lean) 确定为非零。

## 复核

```sh
lake build
lake env lean Checks/Degree164.lean
lake env lean Checks/Axioms.lean
```
