# 查新、问题来源与贡献边界

2026 年 12 月 13 日，北京时间。下文按可定位的原始版本比较。网页、代码和索引都有覆盖缺口。日期是公开稿件、讲义或本系列仓库的署期，不能据此判定独立发现的先后。

## 结论

在下列范围内，未检出先前已经给出同一逐色配额模型下九点四片链 $\Theta(k^{6/5})$、两侧同指数的一般包含定理，或蕴含该界的更强解答。也未检出在 $O(k^{6/5})$ 同时约束所有彩虹子图中的七点链必须共用一条中间边的先例。最接近的是本系列的七点链、嵌套前缀、分批支付和森林挂环工作。已知方法贡献了多项证明组件，详情见下表。

本轮主张的数学进展是具体固定图的新匹配界、相对三片链的严格下降、对所有更长链的共同上界和对四片链接树的推广。方法方面，提供一个只要求部分三角形被局部颜色表命中的有限关联估计，以及利用两档配额联合强迫两个可延伸端点的证明。形式化方面，给出可复核的 Lean 证明。以上三者分别评价。未确认全球首次、首次形式化、独立同行评审或达到某期刊的录用标准。

## 1. 原问题及量词

* [Gyárfás、Pálvölgyi、Patkós、Wales](https://arxiv.org/abs/1903.04380) 初稿 2019-03-11，修订 2019-07-26。原问题是无彩虹三角形时实现指定分布。[Feffer、Fu、Yan](https://arxiv.org/abs/1910.13623) 初稿 2019-10-30，修订 2020-08-22。其[定理 1.3、1.4 及下界构造](https://arxiv.org/pdf/1910.13623v2#page=3)改进三角形界。大小颜色分组已有先例。[Yan 单作稿](https://arxiv.org/abs/2303.10748) 初稿 2023-03-19，2023-09-12 撤稿并入合著工作。
* [Jun Yan 的 Warwick 讲义](https://warwick.ac.uk/fac/sci/maths/people/staff/yan/distribution_of_colours_in_rainbow_h-free_colourings.pdf#page=31)署期 2023-05-19，末页第 31 页明确问所有退化度二图的阶。该日是讲义上的报告日期，未核实文件首次上传日期。
* [Zhuo Wu、Jun Yan，2023-09-11](https://arxiv.org/abs/2309.05606) 的[第 2 页定义 1.3、引理 1.4、问题 1.5、定理 1.9](https://arxiv.org/pdf/2309.05606#page=2)是直接研究对象。固定有限简单图与正整数 $k$。从最小合格起点开始，对每个 $n$、每个总和为 $\binom n2$ 的非负整数向量，各自存在一份完全图染色，逐项实现配额且没有彩虹目标。无起点取无穷。颜色可不用尽，宿主允许同色邻边，副本允许额外边，所有目标边全局异色。一般退化度二图的下界为 $\Omega_H(k)$，上界为 $O_H(\sqrt{k^3/\ln k})$。三角形的阶已知。本文用 `IsLeast` 直接记录有限起点。下界只需一份向量在一个阶数上对全部实现强迫目标。上界要对全部更大阶数成立。
* 这些早期文献提出母问题。未找到原作者更早单列四片三角形链、猜测三片链的对数延续或提出 $6/5$ 指数的证据。不能把特定子题的年龄追溯到 2019 年。

## 2. 按主张比较

| 本文的声明 | 最接近的已公开工作 | 差异与旧方法断点 |
|---|---|---|
| [four_order](Rainbow/OrderFour.lean) | [2026-12-13 七点三角形链](https://github.com/QingCaiA/rainbow-cactus-chains/tree/c63e5d4c37aa4b33aa83ae88769b9818a56e77d0)，特别是 `ChainRate.loose`、`longer`、`family_order` 和[正文末段](https://github.com/QingCaiA/rainbow-cactus-chains/blob/c63e5d4c37aa4b33aa83ae88769b9818a56e77d0/PAPER.md) | 旧阶 $S=(k^4/\ln k)^{1/3}$ 的下界允许在同一割点反复接环。原来的长链只有统一 $131S$ 上界。原证据只有一个仍能自由接环的远端。四片链要两个不同远端都可以继续接三角形。本文给出 $\Theta(k^{6/5})$，上界与下界均单独证明 |
| [marked、upper、drop](Rainbow/UpperPath.lean) 和 [common](Rainbow/Shared.lean) | [2026-12-13 仙人掌](https://github.com/QingCaiA/rainbow-cactus-order/tree/6e25c994b5a5d3b9dc554a45c0556e3dd7b4a233)、[嵌套前缀](https://github.com/QingCaiA/rainbow-cone-obstruction/tree/e19cdb01e460b471b49c12adf6e275c7af6a5a81)、[固定列数](https://github.com/QingCaiA/rainbow-quota-packing/tree/65ba1bdd7866e1f1e13b2dc4117be87e38bd6e1b) | 行按前缀嵌套、单色块、保留和升宽均有先例。新组合让每个新点在所有彩虹三角形中花掉同一个标记，同时只给内层中接触短前缀的边统一付费。长宽两档的乘积与总配额均值同量级。升宽按五个批次完成，外侧余量逐行逆序支付。共有中间边的推论是标记一经建立后的短推论 |
| [lowIncidence](Rainbow/Low.lean) | [2026-12-12 风车](https://github.com/QingCaiA/rainbow-friendship-order/tree/706e1e1bccb0d3ab5ae3b02979e114d9d438e67c)、[七点链的无可用根估计](https://github.com/QingCaiA/rainbow-cactus-chains/blob/c63e5d4c37aa4b33aa83ae88769b9818a56e77d0/Rainbow/Roots.lean) | 旧稀疏表控制两个端点都列色及每点有阻断表的质量。本文允许指定集合中一个中心通过任意两个外点形成的三角形完全不受控。每个观察点补一个颜色后，比较两个有向样本的四条横边，并排除两侧不能同时成立的列色方向。所用的上限 $sAd\le(db)^2$ 在小配额时取等号。没有把它当成必要条件 |
| [crossing](Rainbow/Trade.lean)、[forceAt](Rainbow/Forced.lean) | [三片链交叉计数](https://github.com/QingCaiA/rainbow-cactus-chains/blob/c63e5d4c37aa4b33aa83ae88769b9818a56e77d0/Rainbow/Collision.lean)、[三环链变体](https://github.com/QingCaiA/rainbow-cycle-corridors/tree/ca5cbb778cd7c2cc741b6fe204103fc8d966ec11)、[二步臂](https://github.com/QingCaiA/quota-staircases/tree/6a5905791a0aa7bbe87cc65040032f61ff816db0) | 已有跨矩形排除、单点补路和两档小色。旧三环链任一环增长时回到三角形阶，距离二花束和二步臂的主体是连接路。本次要两个中间三角形整体异色。对任意非双列色的候选根对，用至多十六个固定色矩形控制不一致，再用两侧规模不同的双列色估计。实际向量固定在 $n=r^6$，两个小配额为 $r^5,r^4$。未从模板难度推断具体图的阶 |
| [extension_order](Rainbow/Fringed.lean) | [旧叶延伸](https://github.com/QingCaiA/rainbow-cactus-chains/blob/c63e5d4c37aa4b33aa83ae88769b9818a56e77d0/Rainbow/Fringe.lean)及[含环伪森林](https://github.com/QingCaiA/rainbow-cycle-budgets/tree/f1f600d2068642ab07b578e3c26c176befe33749) | 上界直接用子图单调性。下界需先验证两档配额在任意固定轮数清理后仍足够。放置九点核以后的逐叶延伸沿用旧证明。未把叶延伸或退化度的检查单独列作发现 |

固定 $p$ 列的尺度是 $k(k/\ln k)^{1/(p+2)}$。即使在 $p=3$ 时恰有相同的幂指数，也还含对数。固定列判据的反向陷阱见[列障碍](https://github.com/QingCaiA/rainbow-quota-obstructions/tree/4ba894334073863bfe1d67983500446f28618f86)和[联合实现](https://github.com/QingCaiA/rainbow-joint-realizations/tree/a052d9db4632a69c561ffe34d10a9b26396a5f16)。本文没有计算四片链所需最少列数。

## 3. 其他相邻结论

下列为 QingCaiA 已公开的相关仓库。12 月 12 日的前序工作包括含环伪森林、[蝴蝶图](https://github.com/QingCaiA/rainbow-windmill-budgets/tree/45f0090aa2c9331c2f289942dd245c82855d8043)、固定风车、[线性充分条件](https://github.com/QingCaiA/rainbow-degeneracy-two/tree/a07deded2c46a91e369bf4df8b7b286421236b9c)及[九点极小障碍](https://github.com/QingCaiA/split-obstructions/tree/dba6fbaf930cb03f786b8169257bb1891f3916f7)。同一中心共点和多个不同割点在强迫问题中有不同要求。九个顶点本身不能区分增长阶。

12 月 13 日的补充对照如下。

* [书图](https://github.com/QingCaiA/rainbow-book-quotas/tree/63770dba3aa99f14d206d3d3ae99503dfb4b5ed1)、[五点 2-树](https://github.com/QingCaiA/rainbow-triangle-trees/tree/154a10f63f0315b2ee85d79184d6afc6b8335e7e)、[书脊粘合](https://github.com/QingCaiA/rainbow-book-gluing/tree/25b90c5021e0eb97e23fdc9f39512eaf35f11d05)、[2-树分类](https://github.com/QingCaiA/rainbow-two-tree-orders/tree/50e6d74f98c8a4d3db984a2d5ae6671891903315)处理共边、饱和及全邻点等结构。三角形链是单点交，未在上述书或 2-树结论中得到本阶。[两片森林的反例](https://github.com/QingCaiA/rainbow-quota-separations/tree/6eb414e5caa0d1c5fb2df77e5ce1b7cbe0cc10ae)与嵌套前缀工作都说明不能仅凭通过划分检验断言超线性。
* [非相邻二极点](https://github.com/QingCaiA/rainbow-biclique-quotas/tree/29be077db100d260a7fe0ee16b21e1c094341501)、[混合多路径](https://github.com/QingCaiA/rainbow-theta-order/tree/db0d63bd24b1065ad6c1060d54777413e96e02c4)、[矩形强迫](https://github.com/QingCaiA/rainbow-rectangle-forcing/tree/fb01d80b9f96a39d7b8598a333d893428f4b7fbe)和[长细分](https://github.com/QingCaiA/rainbow-subdivision-stability/tree/15d18b9543513e3e04defcd82c6baea94dd54122)已有带禁表的路径、同时连接和矩形计数。保留相邻割点之间的一条直接边和一条二步路，并连续两次满足这个条件，超出每条边至少换成三步路的假设。
* [不交并](https://github.com/QingCaiA/rainbow-union-transfer/tree/ee0198f28d267d4bea0c6c1b47c874f969a0beb7)的分量下界需要鲁棒假设。[森林挂环](https://github.com/QingCaiA/rainbow-forest-bouquets/tree/67d3158b77b7236a5d989c8b11f91f9ab91c8431)已指出一份副本至多花掉一条单色块内边，且分量取最小阶的规则不能任意外推。该工作的普遍负向界为 $131S$。本文将共享的颜色约束施加在三角形链的特定边上，并把规模降到 $201k^{6/5}$。这一新界也适用于同一目标中不同分量要求不同中间边的情形。
* [低缺口](https://github.com/QingCaiA/rainbow-defect/tree/b2be428c3744b266f1b0236a9518311f728040b3)、[双根相交](https://github.com/QingCaiA/rainbow-root-overlap/tree/da04857c49db212504abdcb1f524e3041d933ca9)的密度假设和[多根延伸](https://github.com/QingCaiA/rainbow-root-expansion/tree/7243d610a7ce2451cf22d10b83aa8942be623158)的长连接路假设没有给出本题匹配界。四片链九点十二边，低于 $2m-4$ 的十四边门槛。这里也不声称填补上述分类的所有空白。

## 4. 外部文献和相邻模型

| 核对的原始来源 | 不能直接替代本文的原因 |
|---|---|
| [Sudakov、Volec，2015-04-23，v3 定理 7](https://arxiv.org/pdf/1504.06176v3#page=3) | 以二步路数量和全局颜色重复上限保证嵌入。固定目标补孤点后，该充分条件的全局颜色上限是宿主阶数的线性量级。本文要处理 $n=r^6$ 而大色上限为 $r^7$，靠两组小配额抵消 |
| [Falgas-Ravry、Markström、Räty，2022-12-14](https://arxiv.org/abs/2212.07180) | 多个图层可重叠，考察无彩虹三角形模板的密度极值。本文要求完全图每条边恰有一个颜色 |
| [Chen、Ning，2023-02-02](https://arxiv.org/abs/2302.00851)，[Chen、Li，2026-12-01](https://arxiv.org/abs/2612.12595) | 以最小颜色度条件研究共点、共边三角形或互不交奇环。逐色全局计数没有给出这类最小颜色度保证，奇环不交也没有指定三个割点 |
| [Liu、Lu、Luo，2024-11-13](https://arxiv.org/abs/2411.08475) | 反 Ramsey 数问题控制实际使用的颜色总数。没有指定每色使用次数 |
| [Grebennikov、Mattos、Szabó，2025-03-21](https://arxiv.org/abs/2503.17334)，[Cao、Lu、Zhang，2026-08-05](https://arxiv.org/abs/2608.04845) | 前者研究禁止两彩虹团共边时彩虹团个数。后者研究随机图上无彩虹图染色的熵。两者均未给出任意直方图的完全图实现定理 |

## 5. 公开代码及检索局限

读取了 Google DeepMind 的 [formal-papers-2023 对应目录](https://github.com/google-deepmind/formal-papers-2023/tree/07aeb63067d9f2b6e2e31b0f56f66747f4ec7bfc/arxiv/2309.05606)。逐项核对了 [rainbowColorThreshold](https://github.com/google-deepmind/formal-papers-2023/blob/07aeb63067d9f2b6e2e31b0f56f66747f4ec7bfc/arxiv/2309.05606/Papers/arxiv_2309_05606/Defs.lean#L317)、[general_lower](https://github.com/google-deepmind/formal-papers-2023/blob/07aeb63067d9f2b6e2e31b0f56f66747f4ec7bfc/arxiv/2309.05606/Papers/arxiv_2309_05606/MinDegreeThree.lean#L377)、[degen2_threshold_upper](https://github.com/google-deepmind/formal-papers-2023/blob/07aeb63067d9f2b6e2e31b0f56f66747f4ec7bfc/arxiv/2309.05606/Papers/arxiv_2309_05606/DegeneracyTwo.lean#L1408) 和 [triangle_threshold_theta](https://github.com/google-deepmind/formal-papers-2023/blob/07aeb63067d9f2b6e2e31b0f56f66747f4ec7bfc/arxiv/2309.05606/Papers/arxiv_2309_05606/Triangle.lean#L758) 等签名。给定四片链后可用已有一般下界。此前形式化的三角形结论和一般上界均不足以识别 $6/5$。未引入该库作依赖。

使用网页和 arXiv 论文检索，组合包括英文原题、`g(H,k)`、`colour distribution sequence`、`prescribed edge multiplicities`、`rainbow H-free`、`anti-Ramsey`、`degeneracy two`，以及 `triangle chain`、`triangular snake`、`loose path`、`cactus`、`6/5`、`rainbow colour quotas`、`Gallai colouring templates`。对比了以颜色总数、局部重复、模板、强彩虹连通、互不交环和共边三角形表述的邻近问题。

通过 GitHub 官方接口核实了代码基准提交、同系列项目公开状态及相关近期仓库。核对了本报告和首页、论文、归属说明中链接的 27 个不同的本系列固定提交。GitHub 公开代码搜索 `ChainRate.loose`、`rainbow H-free` 与 `distribution`、`rainbow-cactus-chains` 等组合未命中，连部分已知仓库也搜不到，故另按仓库直查。OpenAlex 的[母文记录](https://openalex.org/W4386655748)被引过滤在此次请求返回零项，OpenCitations 按 arXiv DOI 返回空表，Semantic Scholar 返回 429。Crossref 按母文题名的前五项未给出对应后续论文。Zenodo 按 `rainbow H-free` 短语查询为空。不能据此认定真实被引数为零。未穷尽异名、未索引、付费、不同语言、未公开和刚发布的文稿。内部进度记录仅用于定位公开材料。
