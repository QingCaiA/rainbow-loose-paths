# 定理、证明与核验对照

新声明使用命名空间 `Rainbow.Nested`。[论文](PAPER.md) 按数学推导顺序组织。[Audit.lean](Audit.lean) 给出定义、声明检查、公理打印和核心项的完整输出命令。[核验记录](verification/check.txt) 包括 357 条具名公开定理或引理的逐项记录，其中新增 70 条。下列代码链接指向声明首行。

## 量词和主要结果

| 范围 | 主声明 | 核对要点 |
|---|---|---|
| 固定四片链 | [`four_order`](Rainbow/OrderFour.lean#L63) | 同一个自然数最小起点同时满足两侧不等式。自然数标号 0 到 8，每个三角形由连续三个点构成，相邻块只共一个点 |
| 任意固定附树 | [`extension_order`](Rainbow/Fringed.lean#L82) | 对每个固定目标先选除数，再对所有充分大的颜色数成立。允许反复接叶、孤点、另起树分量及重标号 |
| 任意长链上界 | [`universal`](Rainbow/UpperPath.lean#L47)、[`upper`](Rainbow/UpperPath.lean#L56) | 第一条为给定向量后的一份着色，同时避免所有片数至少四的链。后一条给出每个正整数颜色数的最小起点上界 |
| 三片到四片 | [`drop`](Rainbow/UpperPath.lean#L71) | 每个实数倍数非负，充分大起对所有片数至少四的目标同时严格分离。三片侧用原有证明，核对有限类型与自然数标号的对应 |
| 共用中间边 | [`marked`](Rainbow/UpperPath.lean#L23)、[`common`](Rainbow/Shared.lean#L14)、[`split_spines`](Rainbow/Shared.lean#L55) | 目标图中任两份七点链都必须有相同的无向中间边。两份的交集不受额外限制。失败给上界，未证明逆向 |
| 退化度 | [`degree`](Rainbow/Fringed.lean#L109) | 每个非空子集有度不超过二的点，另有子集最小度至少二。对任意可判定实现的邻接谓词成立 |
| 向量下界 | [`forceAt`](Rainbow/Forced.lean#L82)、[`vector`](Rainbow/OrderFour.lean#L47) | 一个合法且可实现的有序向量。任意对称实现都强迫目标。前者还保留最深一层的位置 |

[固定图定义](Rainbow/Separation.lean) 的 `loose` 用存在一个块号表述邻接。[无向副本与起点](Rainbow/Graph.lean) 的 `Copy` 通过交换端点判定同一无向边。`Universal` 对每个更大阶数和每份向量全称量化。[质量定义](Rainbow/Basic.lean) 数两个方向，因此 [Matches](Rainbow/Simultaneous.lean) 比较的是配额的两倍。对角线无贡献。[九点证书](Rainbow/Nine.lean) 将中间证明所用的有向代表转换为原无向谓词。

## 新模块完整索引

| 正文章节和任务 | 源码中的具名结果 |
|---|---|
| §2 逐行合并整包和补色，逆向支付 | [`bill_next`](Rainbow/Payments.lean#L16) · [`units`](Rainbow/Payments.lean#L25) · [`addRows`](Rainbow/Payments.lean#L29) · [`stack`](Rainbow/Payments.lean#L84) · [`core`](Rainbow/Payments.lean#L91) · [`safe`](Rainbow/Payments.lean#L97) |
| §2 五档宽度所需的全部整数不等式 | [`outside`](Rainbow/Schedule.lean#L7) · [`schedule`](Rainbow/Schedule.lean#L16) |
| §2 新增一个点后的三角形和颜色计数 | [`flip`](Rainbow/Mark.lean#L18) · [`esym`](Rainbow/Mark.lean#L27) · [`keep`](Rainbow/Mark.lean#L32) · [`stepMark`](Rainbow/Mark.lean#L41) · [`mass_step`](Rainbow/Mark.lean#L99) |
| §2 初始内层与前缀的实际着色 | [`initial`](Rainbow/Paint.lean#L17) · [`paint`](Rainbow/Paint.lean#L71) |
| §2 四片链在标记条件下不可能出现，预留一次颜色费用 | [`obstruction`](Rainbow/Obstruct.lean#L13) · [`design`](Rainbow/Obstruct.lean#L55) |
| §1–2 取整、统一实现、最小起点和阶的严格分离 | [`fifth_pow`](Rainbow/UpperPath.lean#L10) · [`sixth_eq`](Rainbow/UpperPath.lean#L15) · [`fifth_one`](Rainbow/UpperPath.lean#L20) · [`marked`](Rainbow/UpperPath.lean#L23) · [`universal`](Rainbow/UpperPath.lean#L47) · [`upper`](Rainbow/UpperPath.lean#L56) · [`drop`](Rainbow/UpperPath.lean#L71) |
| §1–2 同一彩虹目标的多个七点链 | [`common`](Rainbow/Shared.lean#L14) · [`split_spines`](Rainbow/Shared.lean#L55) |
| §3 可继续接环的顶点、阻断表的来源 | [`root_mem`](Rainbow/Joints.lean#L21) · [`supply`](Rainbow/Joints.lean#L30) · [`barriers`](Rainbow/Joints.lean#L52) |
| §4 样本投影重数、关系计数与双列色估计 (3) | [`Few.add`](Rainbow/Cost.lean#L12) · [`Few.imp`](Rainbow/Cost.lean#L20) · [`Few.bound`](Rainbow/Cost.lean#L25) · [`Few.swap`](Rainbow/Cost.lean#L29) · [`rows`](Rainbow/Cost.lean#L37) · [`MapCap.rest`](Rainbow/Cost.lean#L55) · [`liftPairs`](Rainbow/Cost.lean#L58) · [`mentionsSum`](Rainbow/Cost.lean#L69) · [`mutualCost`](Rainbow/Cost.lean#L81) |
| §4 固定未参与连边的端点，计入其颜色表的总费用 | [`charge`](Rainbow/ObserverPair.lean#L9) · [`Walls.eq`](Rainbow/ObserverPair.lean#L57) · [`byRow`](Rainbow/ObserverPair.lean#L65) · [`Few.weaken`](Rainbow/ObserverPair.lean#L85) |
| §4.1 每个观察点增加一个颜色，控制双侧漏标 | [`repeatCost`](Rainbow/Align.lean#L11) · [`alignAt`](Rainbow/Align.lean#L28) |
| §4.2 四个端点的冲突与列色方向 | [`meet`](Rainbow/Conflict.lean#L18) · [`noClean`](Rainbow/Conflict.lean#L50) |
| §4.2 从两个样本到低度关联总量 (2) | [`orient`](Rainbow/Low.lean#L8) · [`lowIncidence`](Rainbow/Low.lean#L40) |
| §5、7 去掉大行与构造一份强迫向量 (5) | [`sparse`](Rainbow/Forced.lean#L14) · [`forceMany`](Rainbow/Forced.lean#L56) · [`forceAt`](Rainbow/Forced.lean#L82) |
| §6 定色矩形、叶片补全和不一致行数 (6) | [`finishLink`](Rainbow/Discord.lean#L9) · [`discord`](Rainbow/Discord.lean#L38) · [`copyRow`](Rainbow/Discord.lean#L91) |
| §6 两个量级的高行集合，排除所有实现均无连接的可能 | [`tallRich`](Rainbow/Trade.lean#L11) · [`trade`](Rainbow/Trade.lean#L47) · [`crossing`](Rainbow/Trade.lean#L92) |
| §3、7 四片三角形的逐点放置、全体异色与标号 | [`cert`](Rainbow/Nine.lean#L17) · [`transfer`](Rainbow/Nine.lean#L22) · [`place`](Rainbow/Nine.lean#L52) · [`embed`](Rainbow/Nine.lean#L147) |
| §7 有限参数到最终渐近量词 | [`rounding`](Rainbow/OrderFour.lean#L10) · [`vector`](Rainbow/OrderFour.lean#L47) · [`four_order`](Rainbow/OrderFour.lean#L63) |
| §1、7 一般附树目标和链的退化度 | [`base_mem`](Rainbow/Fringed.lean#L16) · [`base_info`](Rainbow/Fringed.lean#L19) · [`restrict`](Rainbow/Fringed.lean#L39) · [`trees`](Rainbow/Fringed.lean#L55) · [`extension_order`](Rainbow/Fringed.lean#L82) · [`degree`](Rainbow/Fringed.lean#L109) |

## 采用的既有定理

1. [Cuts.stars](Rainbow/UpperCuts.lean)、[Cuts.with_ready](Rainbow/Reserve.lean) 及 [Realization.on_set](Rainbow/Realize.lean) 给出星支付、整包提升和递归切分的实现。
2. [double_bound](Rainbow/Double.lean)、[no_roots](Rainbow/Roots.lean) 和 [mass_drop](Rainbow/Counts.lean) 分别用于双列色小边、无可用根部分和删点成本。新关联估计独立于无根部分，在最后一步合并。
3. [bridge_bad](Rainbow/Connect.lean) 和 [cross_find](Rainbow/Collision.lean) 控制不能补边的叶片及固定颜色的矩形例外。
4. [distribute_two](Rainbow/Quotas.lean)、[any_budget](Rainbow/AnyBudget.lean)、[peel](Rainbow/Peel.lean)、[layer_mass](Rainbow/Embed.lean) 和 [fringe_layers](Rainbow/Fringe.lean) 支持整数量化、非空实现、附树预留和实际延伸。
5. [family_order](Rainbow/Results.lean) 仅用于三片侧比较。本文未将其作为四片链上下界的来源。

[复用和许可证清单](NOTICE.md) · [文献比较](PRIORITY.md)
