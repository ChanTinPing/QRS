# 查询响应系统（QRS）

[English](README.md)

[按论文填写 Palomar 路径](docs/palomar/PAPERS.zh-CN.md) · [Lean 4.37.1 定理索引](docs/palomar/README.md) · [逐项核验记录](docs/palomar/ACCEPTANCE.md)

从一张有 $n$ 个顶点的完全图出发，每次均匀随机选取一个三角形，删除它的三条边，直到图中不再存在三角形。

**我们能否预测最终得到的图是什么样子？**

考虑这一过程中的某个中间状态，假设图中还剩至少一个三角形。

**查询（Query）**　当前图中有多少个三角形？记为 $T$。

**响应（Response）**　如果再执行一次随机删除操作，三角形的数量平均会减少多少？

仅凭 $T$ 无法回答。因为删除一个三角形时，所有与它共用边的三角形也会同时消失。

于是，我们增加一项查询。当前图中有多少对三角形共用一条边？记为 $P$，每对只计一次。

有了这两项查询，经计算可得，下一步消失的三角形数量的期望为

$$
\boxed{1+\frac{2P}{T}}.
$$

然而，删除三角形后，$P$ 本身也发生了变化。为了计算 $P$ 的响应，我们又需要查询更加复杂的图结构。

**每增加一项查询，都可能解决一个已有的响应问题，同时产生一个新的响应问题。如此下去，我们是否最终需要掌握整张图？**

一种解决思路是允许响应存在误差。只要能够控制[误差的产生与传播](papers/qrs/qrs.pdf#page=5)，我们就有可能用有限的查询持续追踪整个系统的演化，甚至在经历大量随机操作后，仍然对最终结果作出渐近精确的预测。

在上述[删三角形问题](papers/triangle-removal/triangle-removal.pdf)中，我们通过追踪一系列局部图结构及其响应，证明了即使随机抽取 $\lfloor\sqrt{2n}\rfloor$ 个顶点，观察它们之间的**全部连边关系**，也可以用一个简单的随机模型渐近精确地描述其联合分布。这个模型只需知道终图的边密度，按该密度独立连边，再条件于不存在三角形。

**查询与响应是我们这一系列成果的核心概念。** 我们甚至抽象出了查询响应系统（Query–Response Systems，QRS），建立了一系列通用定理。这些定理加深了我们对[不同问题中共有数学结构](papers/qrs/attachments/APPLICATIONS.md)的理解，也简化了部分证明。例如，在随机 3-SAT 中，我们将一类误差不放大的证明归结为一个几何投影问题。

[Query–Response Systems（PDF）](papers/qrs/qrs.pdf) · [Lean 核验](papers/qrs/attachments/VERIFICATION.md#verification-index)

## 八个问题

前四个问题研究随机公式的可满足性和随机图的染色。接下来三个问题研究随机贪心过程结束时，留下的图或集合有多大、有什么结构。第八个问题研究温度如何影响无序自旋系统中的有序性。

### 随机 3-SAT 的精确阈值

- **问题**：在 $n$ 个布尔变量上独立抽取 $\lfloor\alpha n\rfloor$ 条子句。每条均匀抽取三个不同的变量，正负号独立等概率。密度 $\alpha$ 超过多少时，公式从几乎必有解变为几乎必无解？
- **我们的结果**：我们证明了与已有上界匹配的下界，从而确定阈值恰好是调查传播预测的复杂度零点，约为 $4.266784294$。在严格低于和高于该值的固定密度下，有解概率分别趋于 1 和 0。我们用 Lean 核验了原模型中这两个方向的结论。
- **关键技术**：在候选阈值处植入辅助警告，构造违反子句比例趋于零的赋值。抹去警告后，我们用解析估计和数值证书证明，对警告的任何校准观测都无法带来正的净信息收益，从而把违反比例趋零的结论转回普通随机模型。再利用 [Panchenko 的命题 5.1](https://arxiv.org/pdf/2611.35973#page=10)，证明在任意严格低于阈值的固定密度下，公式都以高概率有解。
- **相关工作**：[Mertens、Mézard 和 Zecchina](https://arxiv.org/abs/cs/0309020) 预测了调查传播零点。[Carenini](https://eccc.weizmann.ac.il/report/2026/229/) 证明阈值存在；[OpenAI #235](https://github.com/openai/math/blob/main/lean/docs/235.md) 证明 3-SAT 阈值可计算。[Panchenko](https://arxiv.org/abs/2611.35973) 用完整 Mézard–Parisi 变分公式的零点集刻画阈值，但未将其化为单层调查传播零点。[Achlioptas 和 Vorobyev（v2）](https://arxiv.org/html/2611.40512v2#S2) 证明了相应的上界，并在[后续论文](https://arxiv.org/abs/2612.21251)中确定了所有固定 $k\ge3$ 的随机 $k$-SAT 阈值，其中 $k=3$ 的结果与这里一致。

[The exact threshold for random 3-SAT（PDF）](papers/sat3/sat3.pdf) · [Lean 核验](papers/sat3/attachments/VERIFICATION.md)

### 稀疏 Erdős–Rényi 随机图的可染色阈值

- **问题**：在随机图 $G(n,d/n)$ 中，每对顶点独立地以概率 $d/n$ 连边。哪些固定的 $d$ 允许用 $k$ 种颜色给顶点染色，使相邻顶点颜色不同？
- **我们的结果**：对每个充分大的固定 $k$，我们证明已有的变分上界恰好就是可染色阈值，并将其表示为小均值不动点分支上得分函数在指定区间内的唯一零点。对固定的 $d$，严格低于该值时，$k$-可染概率趋于 1，严格高于时趋于 0。
- **关键技术**：为证明上界以下可染，我们在同一棵随机邻域树上比较两套局部染色消息。给定这棵树后，我们用两套消息之间的互信息控制二阶矩估计中的误差。哪怕留下极小的固定加法误差，也会在阈值附近留下缺口。
- **相关工作**：[Carenini](https://arxiv.org/abs/2611.21665) 与 [Aronow、Lopatto](https://hexagonmath.org/2610.00608v1) 证明阈值对每个固定 $k\ge3$ 都存在，但没有确定其值。[Ayre、Coja-Oghlan 和 Greenhill](https://arxiv.org/pdf/1812.09691#page=3) 给出了变分上界。 [Liu](https://hexagonmath.org/pdf/2612.02289v1#page=29) 给出了另一种变分刻画并证明了可计算性。

[The exact Erdős–Rényi colourability threshold from a single fixed-point branch（PDF）](papers/er/erdos-renyi.pdf) · [Lean 核验](papers/er/attachments/VERIFICATION.md)

### Zigzag 猜想与随机图色数的波动

- **问题**：在随机图 $G(n,1/2)$ 中，每对顶点独立地以概率 $1/2$ 连边。多窄的区间能以高概率容纳色数？
- **我们的结果**：我们证明了 [Zigzag 猜想（Heckel 和 Riordan 文中的猜想 10）](https://arxiv.org/pdf/2103.14014#page=8)。存在长度为 $n^{\lambda(n)+o(1)}$ 的确定区间，以高概率包含色数。指数 $\lambda(n)$ 的下极限和上极限分别为 $1/4$ 和 $1/2$。对任意固定 $\varepsilon>0$，若把区间长度缩至 $n^{\lambda(n)-\varepsilon}$，即使选择最优区间，色数落在其中的概率也趋于零。
- **关键技术**：每个颜色类都是独立集。大小相差 1 的两类大独立集都可能影响色数的波动。我们统计这些独立集中哪些可以同时作为颜色类，按剩余顶点的染色方案数估计值加权，再分析这个加权和的波动。
- **相关工作**：[Howe、Huffman、Kohlmeyer 和 Kruer 的预印本](https://hexagonmath.org/2611.00582v1) 给出全序列的 $n^{1/4-\varepsilon}$ 反集中下界，其中 $0<\varepsilon<1/4$ 固定。其[第 4–5 节](https://hexagonmath.org/pdf/2611.00582v1#page=11)还在部分参数范围内将色数的波动与一种或两种大小的独立集计数作了比较。

[The zigzag of chromatic fluctuations in the dense random graph（PDF）](papers/zigzag/zigzag.pdf) · [Lean 核验](lean/lean-4.34.1/proofs/zigzag/REPLAY.md)

### 随机正则图的典型色数

- **问题**：从 $n$ 个带标号顶点、每点度数均为 $d$ 的简单图中均匀抽一张，最少需要几种颜色？
- **我们的结果**：对每个充分大的固定 $d$，给出一个可计算的整数。当 $n$ 沿满足 $nd$ 为偶数的序列趋于无穷时，色数都以高概率等于这个整数。
- **关键技术**：固定颜色数 $k$ 后，先找出已有上下界之间唯一可能未决的度数。根据邻居排除的颜色构造一个判据，并证明其值非零。若为负，已有结果排除 $k$-可染性。若为正，我们只保留剩余冲突构成森林的配置，使染色能逐棵树补全，再用二阶矩分析和小子图条件法证明这类配置以高概率存在。
- **相关工作**：对每个充分大的颜色数，[Coja-Oghlan、Efthymiou 和 Hetterich](https://arxiv.org/pdf/1308.4287) 留下至多一个未决度数。[Ayre、Coja-Oghlan 和 Greenhill](https://arxiv.org/pdf/1812.09691#page=2) 给出了不可染色的判据。 标量递推及相应的复杂度公式见 [Krzakala、Pagnani 和 Weigt](https://arxiv.org/pdf/cond-mat/0403725#page=9) 的空腔法分析。

[The chromatic number of random regular graphs at every sufficiently large fixed degree（PDF）](papers/regular/regular.pdf) · [Lean 核验](papers/regular/attachments/VERIFICATION.md)

### 随机删三角形过程与终图的结构

- **问题**：从 $n$ 个顶点的完全图出发，每步均匀选一个三角形并删去它的三条边。没有三角形时，图是什么样子？
- **我们的结果**：临界尺度的样本像条件于无三角形的独立边随机图，**整张终图**却能和同边数、各点度数奇偶性相同的均匀无三角形图区分开。具体地，先固定实际终图 $H$，记 $q$ 为其边密度；对固定 $t$，从 $H$ 均匀无放回地抽取 $r=\lfloor\sqrt{2n}+t n^{1/3}\rfloor$ 个顶点，只按抽取顺序编号。整个诱导子图的条件分布与条件于无三角形的 $G(r,q)$ 之间的总变差距离依概率趋于零。点对的最大共同邻居数依概率渐近等于 $2\log n/\log\log n$。
- **关键技术**：对随机样本，我们先比较探索过程中发现的连边，再接上未访问顶点之间的整个诱导子图。对整张终图，我们从每条边的指示量中减去实测边密度，沿四环相乘后求和，再结合保持边数的换边估计，证明两种分布的重叠趋于零。
- **相关工作**：[OpenAI](https://github.com/openai/math/tree/main/preprints/The-Sharp-Terminal-Leave-in-Random-Triangle-Removal-September-25-2026) 与 [Keevash](https://arxiv.org/abs/2610.20414) 已确定终图边数的渐近主项 $n^{3/2}/(2\sqrt2)$；上面的结果研究的是终图的结构。

[What survives random triangle removal?（PDF）](papers/triangle-removal/triangle-removal.pdf) · [Lean 核验](VERIFICATION.md#triangle-removal-lean-419)

### 偶阶循环群上的随机无和集过程

- **问题**：在模 $2n$ 的剩余类中，从空集出发，每次在能合法加入的新元素中均匀选一个。集合中始终不允许出现 $a+b=c$，即使三者有重复也不行。没有合法选择时停止。最终集合有多大？
- **我们的结果**：集合大小除以 $\sqrt{n\log n}$，依概率趋于 $\sqrt{2/3}$。
- **关键技术**：我们用归一化冲突矩阵偶次幂的迹估计合法选项减少的速度。临近终点时，若两个元素可能共同阻止某个候选入选，就按时间顺序交错检查它们。一旦确定其中一个不会入选，就停止检查这一对。由此证明后续加入的元素数量不影响首项常数。
- **相关工作**：[Bennett](https://arxiv.org/pdf/1502.01644v2#page=3) 证明了常数为 $1/6$ 的下界，并在[猜想 3.1](https://arxiv.org/pdf/1502.01644v2#page=7) 中预测了这一过程的准确常数。

[The terminal size of the random greedy sum-free process on an even cyclic group（PDF）](papers/sumfree/bennett.pdf) · [Lean 核验](VERIFICATION.md#greedy-processes)

### 超立方体上的随机禁四环过程

- **问题**：在 $d$ 维超立方体 $Q_d$ 上进行随机禁四环过程（$Q_2$-free process）。起初保留所有顶点，不保留任何边。每次从加入后不会形成四环的缺边中均匀选一条加入，直到没有合法选择。最后有多少条边？
- **我们的结果**：最终边数以高概率具有 $2^d d^{2/3}(\log d)^{1/3}$ 的量级。
- **关键技术**：早期，我们控制判断一条边能否加入时需要检查多少条边，并与使用独立副本的树模型比较。后期，若同一顶点的两条候选边所在的正方形已有另外两条边，这两条候选边就不能同时加入。我们证明，一大批候选边同时避开这类阻碍的概率呈指数级衰减。
- **相关工作**：[Johnson 和 Pinto](https://arxiv.org/pdf/1804.09029#page=4) 证明了 $2^d d^{2/3}$ 量级的下界，并在[猜想 4](https://arxiv.org/pdf/1804.09029#page=8) 中预测了上述量级。

[The final size of the square-free process on the hypercube（PDF）](papers/cube/cube.pdf) · [Lean 核验](papers/cube/VERIFICATION.md)

### 一维长程自旋玻璃的低温有序性

- **问题**　在长度为 $L$ 的链或环上，相距 $r$ 的两个自旋之间的耦合服从均值为零、标准差为 $r^{-\sigma}$ 的高斯分布，各对耦合相互独立，且 $1/2<\sigma<1$。在同一组耦合、零外场下独立抽取两份自旋构型 $s,t$。记两份构型的重叠度为 $q=L^{-1}\sum_i s_i t_i$。在足够低的正温度下，随着 $L$ 增大，$q^2$ 的期望能否保持正下界？
- **我们的结果**　温度足够高时，$q^2$ 的期望至多为 $2/L$。温度趋于零时，它对所有长度一致趋于一。在无限直线上，对每个足够低的正温度，可以预先选定一列覆盖整条直线的嵌套区间。即使把外部自旋全部固定为 $+1$，也几乎必然在每个格点观察到磁化强度的正负振荡。若距离加权前的变量独立同分布、均值为零且方差有限并严格为正，则长度趋于无穷和温度趋于零时，重叠平方的期望联合趋于一。此时即使分布不对称，弱唯一性也会在足够低的正温度下失效。
- **关键技术**　从连接两个子区间的耦合中分离出一个高斯场，使两份构型对应向量的内积恰好等于两个子区间重叠度的乘积。我们控制这个乘积的负部，再让子区间的个数随母区间的长度增长，使各尺度累积的误差有一个与 $L$ 无关的上界。
- **相关工作**　[Kotliar、Anderson 和 Stein](https://doi.org/10.1103/PhysRevB.27.602) 预测这个指数范围内存在正温相变。[Read](https://arxiv.org/pdf/1709.05270v3#page=1) 介绍了零均值高斯模型及其周期边界版本。

[Low-temperature order in one-dimensional spin glasses with power-law interactions（PDF）](papers/spin-glass/spin-glass.pdf) · [Lean 核验](papers/spin-glass/attachments/VERIFICATION.md) · [逐式索引](papers/spin-glass/attachments/FORMALIZATION.md)

## 论文与核验

[论文目录](papers/README.md)提供九篇论文的 LaTeX 源码和相关附件。[共用证明技巧](papers/shared/README.md)介绍了同一种论证方法如何用于不同问题。

[Lean 核验指南](VERIFICATION.md)列出了[各篇论文的核验范围与复跑状态](VERIFICATION.md#coverage)，并说明了 [Lean 和 Mathlib 的版本要求及例外情况](VERIFICATION.md#toolchain-policy)。

[Palomar 比对项目](docs/palomar/README.md)按论文划分，QRS 理论和八篇应用论文各有一份配置，共 58 条定理。每篇都提供可独立阅读的定理陈述、单独的证明入口、来源说明和比对配置。请从仓库根目录运行复验命令。[逐项核验记录](docs/palomar/ACCEPTANCE.md)分别列出本地检查、官方验证和登记状态。

## 论文署名与 AI 贡献

本版本收录的一维长程自旋玻璃、Erdős–Rényi 图染色、随机正则图染色、随机删三角形、无和集与超立方体六篇稿件均只署名 **CHAN TIN PING**。各篇首页说明了作者在研究计划和思路上的贡献，并列出 ChatGPT 和 Codex 在数学论证、Lean 形式化与写作中的贡献。

本版本的 QRS 理论、随机 3-SAT 与 Zigzag 三篇稿件署名 **ChatGPT 和 CHAN TIN PING**。[Zigzag 的 Hexagon 版本](https://hexagonmath.org/2612.04864v1)另有贡献者记录。引用时请以具体版本为准。
