# Lean 证明交接

**下个任务是排除 380 次第 1 条路径。** 已将三个子式降到特征 7 并排除纯幂。从 [`J2.Octuple380.Special.factor`](../J2/Octuple380/Factors.lean) 继续消元。[三行方程笔记](lean-octuple380.md)列出了已证引理、符号对照和下一步待证的等式。按单代理、串行构建继续，最终目标是 `J2.JC₂ 404 K`。

## 进度以次数定理为准

截至代码提交 `932b1fd`，[总入口](../J2.lean)导出 [`J2.jc2_le_379`](../J2/Degree379.lean)。对特征零代数闭域，`J2.MinBad.three_hundred_eighty_le` 已给出 `380 ≤ Q.totalDegree`。下面的序号从各自路径表的第 1 条算起。角数取自 `cornerCases`，路径数取自 `afterNine`，同一角可以产生多条路径。

| 较大次数区间 | 候选角 | 已排除路径 / 表内路径 | 合并状态 |
| --- | ---: | ---: | --- |
| 378–379 | [38](../J2/ThreeSeventyNine/Cases.lean) | [32 / 32](../J2/ThreeSeventyNine/Table.lean) | 均在 378 次，已并入 [379 次定理](lean-379.md) |
| 380–383 | [12](../J2/ThreeEightyThree/Cases.lean) | [3 / 4](../J2/ThreeEightyThree/Table.lean) | 均在 380 次，待排除第 1 条并合并 |
| 384 | [44](../J2/ThreeEightyFour/Cases.lean) | [3 / 30](../J2/ThreeEightyFour/Table.lean) | 已排除第 21–23 条，余 27 条 |

**383、384、404 次主定理均未完成。** 385–404 次仍需接入覆盖和排除证明。[筛选统计](lean-paths.md)中的 401–404 空表是试算结果，最后要在 Lean 中证明相应区间没有最小反例。

## 380 至 383 次的四条路径

[`Sieve.to383`](../J2/ThreeEightyThree/Table.lean) 已核验 `afterNine 380 383`。[`MinBad.survivor`](../J2/Path/Survivor.lean) 给出 `hn : ¬ t.excluded K`。逐项写 `exact hn fun g => …` 时，下表中的 `g` 是该项的 `Routed` 见证。调用写法位于 `namespace J2` 内。

| 序号 | 次数对 | 重数 | 当前入口 |
| --- | --- | ---: | --- |
| 1 | $(228,380)$ | 8 | `g.toBranch` 给出 [`Octuple380.Input`](../J2/Octuple380/Central.lean)。已证明 7 处的四因子分解和纯幂排除，尚缺其余情形的矛盾 |
| 2 | $(152,380)$ | 3 | [`Nineteen380.second g.toBranch`](../J2/Nineteen380/Second.lean)，六旋三重根的[共振证书生成器](../tools/certificates/generate380_resonance.py)只用于重建证书 |
| 3 | $(304,380)$ | 5 | [`Sixteen380.third g`](../J2/Sixteen380/Third.lean) |
| 4 | $(228,380)$ | 11 | [`Sixteen380.fourth g`](../J2/Sixteen380/Fourth.lean) |

第 1、4 条共享次数对，穿越边和重数不同。第 3、4 条可统一导入 [`J2.Sixteen380.End`](../J2/Sixteen380/End.lean)。

1. 先在 `J2/Octuple380/` 完成第 1 条。从 `Input` 经 `model`、`system` 和待证的消元定理推出 `False`。建议将分支入口命名为 `Octuple380.exclude`。
2. 参照 [`Degree379.lean`](../J2/Degree379.lean) 新建 `J2/Degree383.lean`。用 `h.survivor h.three_hundred_eighty_le` 和上界 383 取得路径，按 `Sieve.to383` 分成四项。全部排除后得到 `384 ≤ Q.totalDegree`，再用 `jc2_of_no_minBad` 推出 `jc2_le_383`。
3. 更新 [`J2.lean`](../J2.lean)、[公理检查](../Checks/Axioms.lean)，仿照 [独立题面](../Checks/Degree379.lean) 新建 `Checks/Degree383.lean`。核验通过后更新首页、区间导读和交接页。

## 384 次的独立成果

[`Sieve.to384`](../J2/ThreeEightyFour/Table.lean) 核验的是 `afterNine 384 384`。导入 [`J2.High384.End`](../J2/High384/End.lean) 后可用 [`High384.track21 g`](../J2/High384/TwentySix.lean) 和 [`High384.track22 g`、`High384.track23 g`](../J2/High384/TwentyThree.lean)。这三条的次数对均为 $(256,384)$。第 22、23 条的水平重数列分别为 `[88,4,4]` 和 `[88,8]`，对应的 `Routed` 参数相同，故可共用排除证明。

第 1–20、24–30 条仍待处理。第 19、27 条也有重数 23，但参数不同，现有的第 22、23 条定理不能直接套用。

## 复核范围和命令

- `a7f0f89` 已通过 `J2.Degree379`、`J2` 构建、379 次独立题面和 1,318 条 `#print axioms` 检查，公理依赖限于 `propext`、`Classical.choice`、`Quot.sound` 或其子集。
- `886a197` 抽出了 [`IntegralAxis.chart_at_power`](../J2/IntegralAxis/Power.lean)，已单独复核 `J2.Axis378.End` 和 `Axis378.exclude` 的公理。后续增量构建已到 `J2.Octuple380.Low`，并检查了 `Octuple380.system`、`Octuple380.System.low` 的公理。抽取共用引理后尚未重跑上面整组验收。
- 新会话在仓库根目录使用[受限构建命令](lean-memory.md)。先编译正在修改的模块。新增文件按库内惯例使用 `module`，导入需要的上游模块。尚未合并的路径需要显式指定构建目标。

```sh
python3 tools/lean_memory.py --wait lake build J2.Octuple380.Factors
```

如需复核已完成的其余分支和现有 379 次主线，依次运行以下命令。将来合并到 383 次后，再把独立题面换成新文件。

```sh
python3 tools/lean_memory.py --wait lake build J2.ThreeEightyThree.Table J2.Nineteen380.Second J2.Sixteen380.End
python3 tools/lean_memory.py --wait lake build J2.ThreeEightyFour.Table J2.High384.End
python3 tools/lean_memory.py --wait lake build J2.Degree379 J2
python3 tools/lean_memory.py --wait lean -DautoImplicit=false Checks/Degree379.lean
python3 tools/lean_memory.py --wait lean -DautoImplicit=false Checks/Axioms.lean
```
