# Lean 构建内存与有限枚举

## 在 Linux 上限制一次构建

```sh
python3 tools/lean_memory.py --wait lake build J2.Octuple380.Low
python3 tools/lean_memory.py --wait --top 10 lake build J2
python3 tools/lean_memory.py --wait lean -DautoImplicit=false Checks/Axioms.lean
```

从仓库根目录运行。[启动器](../tools/lean_memory.py)和[隔离服务](../tools/lean_cgroup.py)采用 Serval 项目中检查整组资源限制的做法，使用 Python 标准库、Linux cgroup v2 和用户级 systemd。普通的 `lake build`、编辑器语言服务器及其他项目保持原设置。

- 每次调用启动一个临时用户服务。先读取内核实际生效的限制，确认整组内存上限为 6 GiB、交换上限为 0、CPU 配额为一个核、进程和线程总数上限为 512，并核实组内 OOM 会终止全组。验证成功才启动构建。无需关闭系统的 zram。
- 默认设置 `LEAN_NUM_THREADS=1`，单文件检查还向 `lean` 传递 `-j1`。`--threads` 同时调整线程数和 CPU 配额。同一仓库同时启动的第二个受保护构建会退出。
- 当进程树的匿名内存与交换用量之和达到 5 GiB 时，监控程序主动停止本次构建，打印当时最大的进程，返回 1。默认停止线取 `--limit-mib` 的六分之五，向下取整到 MiB，也可单独指定 `--stop-mib`。预留空间用于页表、文件页等开销和两次采样之间的增长。短时突增仍可能触发内核硬上限。
- 启动前和构建期间检测整机 `MemAvailable`。低于 6 GiB 时跳过或停止本次构建。按 Ctrl+C 会停止本次服务及其子进程。
- 退出时报告整组 `memory.peak` 和 `memory.events` 中的 `oom_kill`，内核支持时还报告 `memory.swap.peak` 和 `oom_group_kill`。一次组内 OOM 可能杀掉多个进程，前者计入 `oom_group_kill`，后者计入 `oom_kill`。组内 OOM 返回 137。外部发出的 SIGKILL 也可能产生 137，请结合计数和服务结果判断。无法核验隔离、无法取得统计时返回 125。普通编译错误保留原退出码。

```sh
python3 tools/lean_memory.py --limit-mib 4096 --reserve-mib 8192 lake build J2.Seven345.Angles
python3 tools/lean_memory.py lean -DautoImplicit=false --profile J2/ThreeSixty/Table.lean
```

第二条适用于上游依赖已经构建好的单文件。Lean 自己的 `-M` 限制单进程，`maxHeartbeats` 限制计算量。中断后先查日志，再核对相应模块的 `.trace` 和 `.olean`，优先重建出错的目标，保留已完成的缓存。

### 如何读数

`memory.peak` 是内核对本次 cgroup 的记账峰值，包括计入该组的文件页。启动器还每约 0.1 秒读取一次 `/proc`，把本次命令及其子进程同时刻的 `RssAnon + VmSwap` 相加，帮助定位占用最大的源文件。这个数值排除了文件映射页，并按压缩前的大小计算换出到 zram 的匿名页。它与物理内存占用、进程 RSS 以及 cgroup 峰值的口径各不相同。

用 `python3 tools/lean_memory.py --wait lake build J2` 时，启动器会等当前项目的编译锁释放，重新检查系统可用内存，再启动 Lake。省略 `--wait` 时，已有构建会让新请求立即退出。这两种方式都只允许一个受保护的构建占用编译资源。

`--top 10` 在构建结束时列出采样中占用最高的十个 Lean 文件。每次采样只记录当时最大的进程，过短的峰值或并行作业可能漏记。成功的单文件检查还报告 Linux 的 `ru_maxrss`，即最大子进程的峰值 RSS，包括映射的库文件，适合比较不同的导入方案。如果 Lake 在回收 Lean 进程之前被中止，`ru_maxrss` 可能只反映 Lake 本身，因此检查失败时省略这一项。

无法使用用户级 systemd 时，可以显式指定 `--sample-only` 只做采样，达到预算或整机余量不足时终止本次进程组。此时停止线默认为 `--limit-mib` 的全额。这种模式有采样延迟，无法施加硬上限或禁用交换。默认模式不会自动降级。

### 构建突然中断时

保存启动时打印的 `j2-lean-….service` 名称。用下面的命令对齐内核和用户服务日志，按实际时间调整范围。

```sh
journalctl -k -b --since '2 hours ago' -g 'oom-kill:constraint=|Killed process|memory.oom.group' -o short-iso-precise
journalctl --user -b --since '2 hours ago' -u 'j2-lean-*.service' -o short-iso-precise
```

用内核的 `oom-kill:constraint=` 行统计事件。`CONSTRAINT_MEMCG` 后的 `oom_memcg` 指明触发限制的组。同一组的多条 `Killed process` 可能属于同一次事件。整机内存耗尽时可见 `global_oom`。若构建服务先收到 `Stopping`、内核没有相应事件，也要查发起构建的终端或会话服务是否退出或重启。

### 保留现有缓存，复现从头构建

一次很快的增量构建可能跳过最费内存的模块。可以把本工程的产物写入独立目录，沿用已安装的工具链和 mathlib 缓存。以下命令在仓库根目录执行。

```sh
mkdir -p .lake/tmp
trial=$(mktemp -d .lake/tmp/checked-j2-XXXXXXXX)
printf 'buildDir = "%s/build"\n' "$trial" > "$trial/lakefile.toml"
cat lakefile.toml >> "$trial/lakefile.toml"
python3 tools/lean_memory.py --top 10 lake -f "$trial/lakefile.toml" build J2.ThreeSeventyNine.Table
```

复测时保留同一个 `trial` 值和配置文件。可将最后的模块名替换为 `J2` 或多个目标。总入口尚未导入的探索分支需要单独列出。运行中断后可以重用本次试验已成功构建的模块。试验目录与原先的 `.lake/build` 彼此独立。

### 历史全库检查（`357efb2`）

以下模块清单和测量数据只适用于该版本。现有 379 次主线和 380、384 次分支的复核命令见[交接页](lean-handoff.md)。

在内存优化完成时的版本 `357efb2` 上扫描库内的导入关系，默认目标 `J2` 覆盖 4,343 个模块，另有 70 个模块需要从其他入口构建。以下 22 个入口合起来覆盖全部 4,413 个模块，使用工作目录的缓存。若要用上面的试验目录，把 `lake build` 换成 `lake -f "$trial/lakefile.toml" build`。

```sh
python3 tools/lean_memory.py --top 10 lake build \
  J2 J2.AxisEight.Differential J2.Fourteen345.End J2.Mother26.Minors \
  J2.QuarticSeven.Gap J2.Seven345.Encode J2.Seven345.Opposite \
  J2.Seven345.Variation J2.Simple34.FourOrbits J2.ThreeFiftyNine.Table \
  J2.ThreeFortyNine.Eleven J2.ThreeFortyNine.Fifteen J2.ThreeFortyNine.Table \
  J2.ThreeSeventyFour.Table J2.ThreeSeventyNine.Table J2.ThreeSeventySeven.Table \
  J2.ThreeSixty.Table J2.ThreeSixtyNine.Table J2.TripleSeven.End \
  J2.Twenty345.Input J2.WideTriple.EightEnd J2.WideTriple.SevenEnd
```

独立目录从空的 J2 缓存开始，复用 mathlib。沿途遇到超过内存预算的模块后，逐个改写证明并续编。最后一轮重编 761 个模块，整组峰值 4,502 MiB。工作目录用同一组入口复查，重编 228 个模块，用时 79 分 20 秒，整组峰值 4,168 MiB。这两轮的交换峰值和 OOM 计数均为零。上述峰值只对应各自的重编范围。

两套目录中所有模块的 Lake 依赖哈希一致。`.olean`、`.olean.private` 和 `.olean.server` 共 13,239 对文件逐字节相同。另逐一运行了 `Checks` 下的 77 个独立文件和 15 个启动器单元测试。

## 分开检查导入和证明

在本仓库的 Lean v4.35.0 下，用相同参数分别检查仅含文件头的临时文件和完整证明。只保留 `ThreeSeventyNine/Table.lean` 原来的两条公开导入时，交换顺序前后单进程峰值 RSS 分别为 935.8 和 935.9 MiB。改为只导入汇总模块 `J2` 时为 1,200 MiB。原证明在整表的 `decide +kernel` 处触发了 `-M4096`。开发时可先测文件头，再用 `--profile` 定位具体声明。

- 本次扫描的库文件（含 `J2.lean`）都使用了 `module`，没有一个直接导入整个 `Mathlib` 或 `J2`。在编写分支时直接导入所需模块，最后在次数定理里汇总。只在证明中需要的工具可用普通 `import`，公有声明的类型和需要对下游开放的定义保留 `public import`。删除已被其他依赖传递导入的行，未必能缩小实际加载范围。
- 先构建正在修改的叶子模块，稳定后再跑全库。通用引理的改动可能使大量下游缓存失效。例如 `J2.Degree344` 的依赖中有 1,575 个文件会受到 `J2.Moment.Orders` 改动的影响，含这两个文件本身。次数特有的引理可以放在使用处附近的小模块里。
- [角度特化](../J2/SevenPair/ReduceAngle.lean)被两个分支共用。把它从 285 次的收尾证明提出来后，345 次的 [Angles](../J2/Seven345/Angles.lean) 沿本地导入可到达的库文件从 546 个降到 209 个，含自身。单文件峰值 RSS 从 998 MiB 降到 973 MiB。导入图缩小的比例不能直接当作内存降幅。
- 大型枚举沿用 `set_option Elab.async false` 与私有分段定理。一个定理里若有多轮归约，可以用 `as_aux_lemma` 隔开，让前一轮的临时数据及时释放。例子见 [360 次路径表](../J2/ThreeSixty/Table.lean)。

### 独立检查文件也要考虑模块边界

Lean v4.35.0 的 `Lean/Elab/Import.lean` 在命令行下为带 `module` 文件头的检查选择 `.exported`，省略时使用 `.private`。`Lean/Environment.lean` 中的 `importModulesCore` 说明，关闭模块系统的入口会沿所有传递依赖读取私有信息。`Lean/Util/CollectAxioms.lean` 可以使用导入声明预先计算的公理依赖。

保持原来的所有导入和检查内容，只在第一行加 `module`，以修改前的文件在同一套库缓存下对照单文件检查的峰值 RSS。各行单位均为 MiB。

| 检查 | 原文件 | 加入 `module` |
| --- | ---: | ---: |
| `Degree63` | 1,460 | 955 |
| `Degree344` | 2,168 | 1,313 |
| `Axioms` | 2,227 | 1,314 |
| `GD` | 1,490 | 984 |
| `Paths` | 2,134 | 1,624 |

两种文件头下，`Axioms` 的 1,086 项输出逐项相同。与改写证明前的历史记录相比，14 条原先用一次 `decide +kernel` 完成的筛选等式改用通用分段引理，依赖由 `propext` 扩大到 `propext`、`Classical.choice`、`Quot.sound`。`J2.jc2_le_344` 的公理依赖没有变化。

另外六个统计脚本需要解释器执行导入的代码。只加 `module` 会导致 `#eval` 缺少实现，或者 `--run` 找不到 `main`。纯统计用的 [Census](../Checks/Census.lean) 等四个脚本采用 `meta import` 和 `meta def`。[Remaining](../Checks/Remaining.lean) 和 [ExportPaths](../Checks/ExportPaths.lean) 保留普通导入，另加 `meta import` 并使用 `public def main`。六个脚本实际运行的输出逐字一致，单进程峰值 RSS 分别降低约 480 至 601 MiB。其中路径导出的 1,369 行也保持一致。

## 角点和路径

1. [角点](../J2/Sieve/CornerOrder.lean)先检查整除性和刚性。在分拆长度或剩余权重较小时，再把角点检查提前。阈值只改变执行顺序。`CornerOrder.block_eq` 证明每段与原列表相等。
2. [分段核验](../J2/Sieve/CornerCheck.lean)只需在结论中写一遍预期列表。`verify_corners` 按第一坐标分段，各段用 `decide +kernel` 核验对应的前缀，再由 `block_add` 和列表拼接定理合并。切点只决定单次计算量。以 [174 次](../J2/Degree174.lean)和 [378–379 次](../J2/ThreeSeventyNine/Cases.lean)为例，前者将角点计算分离到私有定理，后者保留了公开的角点等式。
3. [路径](../J2/Sieve/Endpoints.lean)先收集可能的高度和端点。闭合行中的每个重分量都必须在相同高度有一个对应端点，轻分量还要通过原来的单点检查。因此可以在递归分拆时跳过不可能的分量。最后仍检查完整行、形状和真实路径。`Endpoints.closedTracks_eq` 证明列表和顺序都保持不变。

378–379 次有 38 个候选角点。原程序生成 1,011 条路径，提前筛选后只需对 37 条做闭合检查，得到 33 条，最后保留 32 条。数值试算只用于定位开销。证明仍由 Lean 内核逐项核验。

| 路径表 | 原写法 | 提前筛选后 |
| --- | ---: | ---: |
| 270–272 | 1,138 MiB | 464 MiB |
| 295–299 | 1,696 MiB | 286 MiB |
| 324–329 | 达到保护阈值时已约 3,306 MiB | 1,254 MiB |
| 336–339 | 1,546 MiB | 943 MiB |
| 350–359 | 达到保护阈值时已约 3,309 MiB | 844 MiB |
| 360 | 未记录原版内存 | 拆为两轮后 2,659 MiB |
| 378–379 | 触发 Lean 内存限制 | 1,630 MiB |

表中记录了单线程、上游依赖已构建时的单文件对照试验，使用 Lean 进程的 `RssAnon + VmSwap` 同一时刻的采样峰值。原版遇到限制的测试在完成前停止。360 次提前筛选后，若仍在一次内核归约中完成所有步骤，会触发 `-M4096`。最终版本的七个文件均在禁用交换并传入 `-M4096` 时通过。复测单个文件可用以下命令。

```sh
python3 tools/lean_memory.py --top 1 lean -M4096 -DautoImplicit=false --profile J2/ThreeSeventyNine/Table.lean
```

## 整数证书

分批时先估算每次检查要展开多少项。相同的行数可能对应完全不同的开销。Serval 可以在内核里为新结点计数。这个仓库使用上游 Lean，因此在生成器里用输入项数估计开销，再按实际测量调整。这个估计值只用于选择切点，硬上限由 cgroup 施加。

[192 次的生成器](../tools/certificates/generate192_layers.py)在第 5 至 8 层保留未取模的中间行。Lean 先用原方程和已证关系逐批重算这些行，再核验取模后的线性组合。[分段引理](../J2/Check/ModularBlocks.lean)把两步合回原来的 `modStage` 命题。中间行是私有定义，生成器算出的任何一个系数都必须通过内核核验。

第 7 层若只拆最终组合，仍会在展开阶段用尽 6 GiB。将两步都拆开后，连续构建第 5 至 8 层的匿名内存采样峰值为 2,181 MiB。

同一生成器的不同阶段可能适合不同的分批方法。

- 一个结果只用一行时，可以直接分开核验输出。例如 [336 次的四次约束](../J2/Single21/Eight/At33/Fourth.lean)有 31 行。原版在 6 GiB、零交换服务内触发了组内 OOM。每批 3 行后，该文件的 Lean 进程匿名内存采样峰值为 1,251 MiB。
- 多个组合要反复用到同一行时，可先保存未化简的整数结果，再分批核验组合。[252 次的生成器](../tools/certificates/generate252_nine.py)在稠密的第 3 至 4 层使用这种方法，最后两层使用单行证书。
- [147 次的三次分支](../tools/certificates/generate147.py)在第 12 至 15 层把展开和组合都按每批两行核验。原第 14 层在进程树达到 5,126 MiB 时被监控程序主动停止，当时整个服务已占用过 5,909 MiB，内核没有执行 OOM 终止。改写后四层中 Lean 进程的匿名内存采样峰值分别为 710、866、1,219、1,656 MiB。四个文件的私有缓存合计增加约 16.5 MiB，公开缓存合计增加 448 字节。
- [240 次的十五重根分支](../tools/certificates/fifteen.py)中，`Eleven/First` 和 `Second` 原先各自在 6 GiB 内触发组内 OOM。现在每批验证 3 行代入结果，再分别按每批 2 条和 1 条核验同余关系。两个进程的匿名内存采样峰值分别为 1,313 和 1,707 MiB。
- 后一行依赖前一行的串行消元中，[分段引理](../J2/Check/CascadeBlocks.lean)把前段结果按原顺序放入后段的输入表。[生成器](../tools/certificates/modular.py)根据各步引用的输入项数选择切点。210 次的 456 步保持原来的 21 个公开定理，每次内核检查最多引用的输入项数从 60,566 降至 12,955。
- 在 [300 次的混合分支](../tools/certificates/generate300_mixedrows.py)中，先让 Lean 核验查表代入得到的整数行，再验证模 103 的组合。代入和组合分别按 20 行、14 个结果分批。`Left6` 的单文件对照中，这个大小耗时 129 秒，进程匿名内存峰值约 1.49 GiB。把每批大小再翻一倍后，耗时 133 秒，峰值约 2.51 GiB。

300 次的 `FiveRows/Row6` 也曾在 6 GiB 的独立服务中触发组内 OOM。分批后该进程的匿名内存采样峰值为 1,330 MiB。重编混合分支时，`MixedRows` 中占用最高的文件为 `Row3`，采样到 2,102 MiB。

分批有时会重复计算输入。210 次的 [Layers](../J2/TwoTen/Ten/Layers.lean) 分别检查三层。直接将各层拆成每批 6 行后，耗时从 87 秒增至 218 秒，匿名内存仍达 4,172 MiB。开销主要来自生成方程的 [shearRow](../J2/Check/Shear.lean)。给定 `k, l, b` 后，只有 `a = l-b-j` 可能贡献到目标系数，且必须有 `k + s*b ≤ i`。现在直接计算这个下标，再检查原条件。`shearRow_eq` 证明得到的行与原四重循环完全相同。这样只需拆开第三层的 23 行，前两层各核验一次。最终重编用时 43 秒，进程匿名内存采样峰值为 2,007 MiB。

另一个例子是 [288 次的两条三次方程](../J2/MixedOrbit/Forms.lean)。两条方程共用 45 条输入。把两个结论分开验证，匿名内存峰值只从 4,551 MiB 降到 4,327 MiB，耗时从 33 秒增至 64 秒。[生成器](../tools/certificates/generate288_mixed.py)现在把前 30 条方程按次数分为 18 条和 12 条，各自算出两个加权和，再合并剩余的 15 条。Lean 检查所有加权和及原来的两个结论。单文件复测为 2,786 MiB 和 42 秒。

### 单条证书也可以分段

[直接三重分支](../J2/Direct/Five/First.lean)的一条 31 次幂证书有 21 组乘子，累计引用了 193,868 个输入项。原先在 6 GiB 限额内触发组内 OOM。[生成器](../tools/certificates/generate_direct.py)按引用项数划成 13 批，每批最多 19,416 项。重编这个文件时，Lean 进程的匿名内存采样峰值为 2,834 MiB。保存中间和也有成本，私有的 `.olean.private` 增加约 92 MiB，公开的 `.olean` 只增加约 2 KiB。

[分段引理](../J2/Check/GroupedBlocks.lean)从最后一批开始，按照原有顺序将前一批加到已经核验的后缀上。`eval%` 只提供候选的整数列表。各批相加的等式和最后的证书判定都由 `decide +kernel` 验证。[消元证书](../tools/certificates/saturate.py)复用同一引理，通过 [`verify_grouped`](../J2/Check/GroupedCheck.lean) 在较长的步骤中插入分段，短的步骤照旧一次验证。

下列单步试验中，临时文件包含该步依赖的定义。表中成功运行的数字是 Lean 进程匿名内存采样峰值。

| 单独核验的步骤 | 原写法 | 分段后 |
| --- | ---: | ---: |
| [200 次](../J2/TwoHundred/Seven/Unit.lean) 第 27 步 | 3,795 MiB | 1,732 MiB |
| [224 次](../J2/ThreeFives/Cert/Unit.lean) 第 47 步 | 6 GiB 组内 OOM | 1,607 MiB |
| [343 次](../J2/ThreeFortyFour/Sixth.lean) 第 5 步 | 3,638 MiB | 2,081 MiB |

完整重编这三个文件时，各进程的匿名内存采样峰值依次为 1,957、2,390、2,281 MiB。三者的私有缓存合计增加约 22 MiB，公开的 `.olean` 各增加 144 字节。

[147 次的常数项证书](../J2/OneFortySeven/Cube/End.lean)和 [255 次的两条线性相位证书](../tools/certificates/generate255_triple.py)也使用 `verify_grouped`。后者中，`P4023Linear` 有 12 组乘子，引用 39,550 个输入项，最后两组分别引用 11,286、15,230 项。生成器先核验最后一组，再加上倒数第二组，最后核验前十组。原版在触发 5 GiB 主动停止线时，Lean 进程已用 4,979 MiB。拆分后为 2,816 MiB。`P4104Linear` 从 2,423 MiB 降到 1,717 MiB。

[判别式的角方程](../tools/certificates/discriminant.py)只含一行时，行内仍有多个稠密多项式乘积。[分段引理](../J2/Check/WeightedBlocks.lean)先检查各个乘积，再按原顺序求和并核对因式分解。生成器根据乘数的项数估计需要相乘的项对数。`Twelve.zero6` 的单步试验中，匿名内存峰值从 3,421 MiB 降至 916 MiB，耗时从 35 秒降至 23 秒。`Fourteen/Residual` 原先触发 6 GiB 组内 OOM。分段后完整重编 `Twelve/Residual` 和 `Fourteen/Residual`，分别采样到 1,316 和 2,075 MiB。

### 打包多项式的合并顺序

[WideTriple](../tools/certificates/generate_wide_triple.py) 把两个变量的指数编码到整数中。去掉这两个变量后，稀疏项的标签可能不再有序。原来的 `gather` 逐项插入，每次可能要重新扫描很长的前缀。[合并引理](../J2/Check/Lanes/Gather.lean)证明了 `merge` 的结合律，对输入次序没有要求。因此可以先把长列表对半分开，分别收集后再合并。`gatherBalanced_eq` 对任意分割深度都给出与原函数相等的列表。

在 [EightLow](../J2/WideTriple/EightLow.lean) 的第一行，输出有 3,030 项。只分开验证三个乘积时，后面的收集仍会用尽 6 GiB。只改合并顺序时，该行的匿名内存峰值为 3,539 MiB。同时[分批核验乘积](../J2/Check/Lanes/RowBlocks.lean)后为 1,732 MiB。再将齐次性检查按行分开，完整重编 `EightLow` 为 2,678 MiB，私有缓存增加约 47 MiB。`SevenLow` 的整文件峰值从 3,698 MiB 降至 1,527 MiB。

类似地，`SixLow` 拆开 11 个取模检查，`SevenPower` 分开核验 [13 个乘积](../J2/Check/Lanes/ProductBlocks.lean)。这两个文件各自从触发 6 GiB 组内 OOM 降至 1,228 和 1,645 MiB。

`EightBands` 原来已经按权重分成 17 段，但单个区间内仍有许多项要合并，重编时同样遇到 6 GiB 组内 OOM。[区间引理](../J2/Check/Lanes/BandBlocks.lean)保留所有区间的端点，只把每个区间内的乘积分开核验，最后再合并结果。整文件复测为 1,958 MiB，私有缓存增加约 74 MiB。多个证明文件都要用到的 `ToExpr` 和 `DecidableEq` 实例集中在同一个辅助模块中，避免汇总导入时发生重名。

### 小文件里的大计算

[336 次的投影](../J2/Single21/Eight/Project.lean)只有约 4 KiB。它既检查 116 行方程的权重，又验证变量标签的素性。用默认的 `Nat.decidablePrime` 验证标签时，即使分批检查权重，编译该文件仍采样到 4,788 MiB 匿名内存。根据 `Nat.prime_def_le_sqrt`，[引理](../J2/Check/ProjectBlocks.lean)将试除范围缩到小于 32 的整数，并要求内核逐个核实标签小于 32²。在只改素数检查的单文件试验中，采样峰值为 2,679 MiB。保留权重分批后，正式构建中该进程的峰值为 869 MiB。

[余式平方](../J2/TripleSixteen/LinearRows.lean)也可以直接沿用原判定中的循环边界。将 `Series.division` 中的 `List.all` 改写为对下标的全称量词，Lean 核实上界后，用 `interval_cases` 逐个取值，再用 `as_aux_lemma` 隔开每个系数的内核计算。`LinearRows` 原先在触发主动停止时已采样到 4,985 MiB，分开验证十个系数后为 1,837 MiB。相同写法在 `FourRows` 中验证八个系数，峰值为 904 MiB。两者均保留原来的数据和定理陈述。

[285 次的幂表](../tools/certificates/fourteen.py)已有逐次平方的中间结果。展开 `Sheet.valid` 和 `Form.chain` 后，每轮都可以用独立的内核归约来检查，无需增加中间表。`SixMark/Jet`、`FourteenA/Table` 和 `FourteenC/Table` 的进程峰值分别从 4,514、3,347 和 2,777 MiB 降到 2,426、1,981 和 2,227 MiB。`FourteenB/Table` 本来只用 607 MiB，保留原有写法。

[330 次的四个余式](../J2/TwinQuint/Low.lean)原来只有 24 KiB。将一个单项式中的多个因子代入时，展开的项数可以很大。[分段引理](../J2/Check/SubstituteBlocks.lean)证明，先逐项代入再按原顺序求和，与原来的 `substitute` 完全相同。四行分别按每批 32、24、16 和 12 项核验。最后一行单独试验时，每批 24 项耗时 56 秒，匿名内存峰值 1,688 MiB。每批 12 项耗时 55 秒，峰值 1,088 MiB。整个文件从达到主动停止线时的 4,987 MiB 降到完成时的 1,141 MiB，私有缓存增加约 11.7 MiB，公开缓存增加 1,088 字节。临时将第一个代入表达式的系数增加 1，内核在第一批的等式检查中就拒绝了它。

## 零交换下的复测

下表为同一台机器上的独立服务，每次都重编指定模块、复用已有的上游依赖。内存列来自内核的 `memory.peak`，包括 Lake 和计入该组的文件页。各次交换峰值和组内 OOM 计数均为零。机器负载和文件缓存会影响耗时及内核记账。

| 重编范围 | 服务耗时 | 整组内存峰值 |
| --- | ---: | ---: |
| 147 次，`Cube/To12` 至 `To15` | 166 秒 | 2,349 MiB |
| 147 次，`Cube/End` | 60 秒 | 1,965 MiB |
| `TripleSixteen`，三组 `Rows` 和 `Input` | 107 秒 | 2,087 MiB |
| 192 次，`Layer6` 至 `Layer8` 及分段引理 | 254 秒 | 2,843 MiB |
| 直接三重分支，`Five/First`、`End` 及分段引理 | 252 秒 | 3,060 MiB |
| 判别式，`Twelve` 和 `Fourteen` 的 `Residual` 与 `End` | 650 秒 | 2,335 MiB |
| `WideTriple` 的 `SevenPower`、`SevenEnd` 和 `EightLow` 至 `EightEnd` 共七个文件 | 1,334 秒 | 4,114 MiB |
| 200、224、343 次的三份消元证书及九个上游模块 | 1,753 秒 | 2,581 MiB |
| 210 次，从 `Grid` 到 `Layers` 的五个模块 | 251 秒 | 2,294 MiB |
| 240 次，`Fifteen/Eleven/End` 及其余 24 个待编模块 | 168 秒 | 1,973 MiB |
| 252 次，`Odd/Fourth`、`Fifth` 和 `Close` | 293 秒 | 2,896 MiB |
| 255 次，`P4023Linear` 和 `P4104Linear` | 85 秒 | 3,604 MiB |
| 285 次，`SixMark/Jet`、`FourteenA/Table` 和 `FourteenC/Table` | 82 秒 | 2,677 MiB |
| 300 次，`FiveRows/Row4` 至 `Row9` | 239 秒 | 2,786 MiB |
| 330 次，`TwinQuint/Low`、`Certificate` 及分段引理 | 132 秒 | 1,404 MiB |
| 336 次，两个 `Project` 模块及分段引理 | 31 秒 | 1,113 MiB |
| 360 次，角点和路径 | 365 秒 | 3,175 MiB |
| 378–379 次，角点和路径 | 183 秒 | 2,444 MiB |

另在临时副本中分别改错首个角点、三次方程的一个中间系数，以及 `Left6` 代入后的一行。最后一处把系数 −60 改成 43，两者模 103 同余。三份副本都在对应的内核等式检查处失败，最后一份在核验取模前的整数行时就被拒绝。
