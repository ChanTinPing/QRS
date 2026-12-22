# QRS Lean 4.37.1: 接手说明

本分支保存两份**完整的 Git 增量 bundle**，包含接手所需的最新源码与提交历史。它们都基于本分支父提交 `d8384d4afc7173b1db1984b8cdf80af478ed35c0`。这里保存的是**原始 Git 提交**，不是只剩旧基线，也不是手工拼接的代码片段。两条源码线独立，不要未经复验就相互合并。

- 删三角形源码快照：`c7fa4ebb22c42091d0de561a5ba7578fad3b7118`，相对基线变更 404 个跟踪文件（包括续证明细）。Lean 4.37.1 基础闭包核实 1,110 / 3,617；五个定理入口中只有最大共同邻居数完成（660 / 660，定理仅依赖三个标准公理）。临界抽样、确定规模、增长窗口/掩码与已知宿主超临界分离未完成；7,485 模块全图续证也未完成。当前七个基础入口上游失败：ReservoirEntropy、ActualCoarseCaps、ActualMarkedHellinger、ActualSignedBatchBias、ReferenceFIFOWidthTail、TrueResidualForestLabelings、TrueResidualWalks。目录 `lean/lean-4.19.0` 中的版本号是历史目录名；本轮复验用 4.37.1。
- Issue #34 源码候选：`fe341b8962463b3a9b62e90b2fbd4c469716620b`，包含新版 module、Challenge/Solution 首个样例、Comparator 与 formalization.yaml、Apache-2.0 配置、生成源说明与检查工具。静态扫过 12,994 个跟踪 Lean 文件，理论模块 80/80，首个样例通过原生编译；不代表应用都已重新编译。Comparator 和完整预检未运行，也未提交 Palomar。
- 先前 Lean 4.37.1 联合审计（原文件头）为理论及其余七项，2,078 个模块、23,711 个定理声明，只依赖 `propext`、`Classical.choice`、`Quot.sound`，不适用于换了 module 头后的源码。3-SAT 走原有可重现生成，不把大型生成件直接加回。论文和第三方许可不改。

## 从 GitHub 直接还原

```sh
git clone --branch handoff/lean4371-20261222 https://github.com/ChanTinPing/QRS.git qrs-handoff
cd qrs-handoff
cat handoff/issue34.bundle.part-* > handoff/issue34.bundle
(cd handoff && sha256sum -c SHA256SUMS)
git bundle verify handoff/triangle.bundle
git bundle verify handoff/issue34.bundle
git fetch ./handoff/triangle.bundle HEAD:refs/heads/resume/triangle-lean4371
git fetch ./handoff/issue34.bundle HEAD:refs/heads/resume/issue34
git rev-parse resume/triangle-lean4371 resume/issue34
```

本分支不改 `main`，不启用或运行任何预检工作流。
