# 按论文提交 Lean 验证

[九篇论文的定理索引](README.md) · [源码版本与验收记录](ACCEPTANCE.md) · [Palomar 投稿页面](https://submit.palomar-registry.org/)

每篇论文有独立的题面、证明入口、比对配置和元数据。一次选择表中的一行。九篇共用同一个 GitHub 仓库、源码版本和根目录 Lake 项目，共 58 条定理。

## 共用字段

- **Repository** 填 `ChanTinPing/QRS`。
- **Commit** 从[验收记录](ACCEPTANCE.md)复制核验过的 40 位源码提交哈希。保存验收记录的提交晚于源码提交，两者哈希不同。
- **Project directory** 留空。即使配置放在 `Palomar/` 下，Lake 项目仍在仓库根目录。
- **Comparator configuration** 和 **Formalization metadata** 按同一行成对填写。后者留空会默认读取根目录 QRS 理论的元数据，八篇应用论文都要显式选择自己的 YAML 文件。

| 论文及定理对照 | 定理数 | Comparator configuration | Formalization metadata |
| --- | ---: | --- | --- |
| [QRS 理论](QRS-REPRESENTATION.md) | 23 | `comparator.json` | `formalization.yaml` |
| [随机 3-SAT](../../Palomar/Sat3/README.md) | 2 | `Palomar/Sat3/comparator.json` | `Palomar/Sat3/formalization.yaml` |
| [Erdős–Rényi 随机图染色](../../Palomar/ER/README.md) | 3 | `Palomar/ER/comparator.json` | `Palomar/ER/formalization.yaml` |
| [Zigzag 猜想](../../Palomar/Zigzag/README.md) | 1 | `Palomar/Zigzag/comparator.json` | `Palomar/Zigzag/formalization.yaml` |
| [随机正则图染色](../../Palomar/Regular/README.md) | 3 | `Palomar/Regular/comparator.json` | `Palomar/Regular/formalization.yaml` |
| [随机三角形移除](../../Palomar/Triangle/README.md) | 14 | `Palomar/Triangle/comparator.json` | `Palomar/Triangle/formalization.yaml` |
| [随机贪心无和集](../../Palomar/SumFree/README.md) | 1 | `Palomar/SumFree/comparator.json` | `Palomar/SumFree/formalization.yaml` |
| [超立方体无四环过程](../../Palomar/Cube/README.md) | 1 | `Palomar/Cube/comparator.json` | `Palomar/Cube/formalization.yaml` |
| [一维长程自旋玻璃](../../Palomar/SpinGlass/README.md) | 10 | `Palomar/SpinGlass/comparator.json` | `Palomar/SpinGlass/formalization.yaml` |

QRS 理论包括有限表示与传输 7 条、后验矩 7 条、Gram 比较 8 条、压缩补充结果 1 条。三角形移除包括最大共度 1 条、抽样 9 条、整图 4 条。两篇各用一份配置。各组的证明和论文对照保留在相应目录。

## 提交前核对

1. 打开对应论文的定理对照，确认命题、适用范围、已知缺口和作者信息。平台会检查整个快照。请核实[许可范围](../../LICENSE-SCOPE.md)和仓内论文、第三方材料的存档再分发权限。
2. 核实自己是实质形式化的负责作者或维护者，或已获其批准。按实际情况填写身份。可选授权说明也会公开。
3. 查询[登记库](https://palomar-registry.org/)。首次投稿或之前未登记的重试，**Existing Palomar ID** 留空。更新已登记的同一成果时才沿用对应 ID。
4. 在网页预览中核对论文标题、声明列表和路径。提交验证会留下公开机械记录。审核结束后，先阅读该版审核意见，再单独决定是否永久登记。

本地编译、官方工作流预检、平台验证和永久登记各有独立结果。[本地复验命令](README.md#audit-and-comparison-commands)与[手动工作流](../../.github/workflows/palomar-full-preflight.yml)仅供准备和检查。实际投稿以[平台指南](https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md)为准。
