# 原创性复查 · 2026-12-14

**已找到同一完整结论的在先预印本。** Zixuan He, [The sharp power-sum range for maximal polygon area](https://zenodo.org/records/25026762)，2026-12-10，具体版本 DOI [10.5281/zenodo.25026762](https://doi.org/10.5281/zenodo.25026762)，概念 DOI 10.5281/zenodo.25026761。由 OpenAlex 检索 maximal polygon area concavity 命中首项。已从 Zenodo 读取 7 页全文，MD5 a27d7a6a8a48a0f9a5fca55ff1115e07 与该记录一致。早于所给 12 月 14 日稿。预印本不代表同行评审。未作全球最早时间判断。

|事项|He 的公开稿|本次整理|
|---|---|---|
|任意边数、任意配对、实指数、比例等号、最优 4|全部具备|不主张新定理|
|几何|固定边长最大面积与有符号高度|用余切权逐步合并闭链，直接控制鞋带和|
|二阶导|幂坐标、径向核、约束优化与正切加法|同类总体思路，比较两个端点，外部取固定 b/P，直径直接求导|
|反例|外部小角三角形与相反扰动|给出等腰底边幂的整个开区间和两处显式内点|
|边界|另含正共线延拓|限严格域|
|形式化|所核对 PDF 未提供 Lean 工程|仅以实际构建清单为准|

这些是比较中观察到的表述和技术差异。闭链不等式、固定参数法、显式区间或 Lean 模块的首创性均未认定。继续工作的价值在于可复核的推导与机器证明。

## 可追踪检索

[原问题](https://math.stackexchange.com/questions/5153591/)和[前序题](https://math.stackexchange.com/questions/5152423/)通过 Stack Exchange API 读到原文。两题合查答案只返回 [cubesteak 的 5152427](https://math.stackexchange.com/a/5152427)，对应普通和。不能由网页是否有回答推断是否已有论文。MathOverflow 查询 cyclic polygon area 出现排序及固定边长最大面积相关题。Crossref 查询 cyclic polygon area inequality 前八项未提供相同题名。完整 API 查询 URL、HTTP 状态和标题见 search.json。

- [Pinelis 2005](https://digitalcommons.mtu.edu/michigantech-p/4627/)，DOI 10.1007/s00022-005-1752-8，凸圆内接存在唯一性，为本文几何输入。
- [Kouřimská、Skuppin、Springborn](https://arxiv.org/abs/1506.08069)，DOI 10.1007/978-3-662-50447-5_5，固定边长变分问题。与随边长幂变化的凹性有区别。
- [Maley、Robbins、Roskies](https://arxiv.org/abs/math/0407300)，广义 Heron 多项式给出面积平方和边长平方的关系。代数关系自身没有给出目标 Hessian 的符号。
- [DeBlois](https://arxiv.org/abs/1101.4971)，双曲几何的面积导数和内外心区别，不直接适用于欧氏结论。
- 补充网页组合检索涉及 Sinha power sum、Euclidean cyclic polygon area Hessian、polygonal isoperimetric inequality、Brunn–Minkowski、fourth powers、generalized Heron polynomials、Robbins、Lean4 mathlib Heron formula。GitHub API 的 polygon area language:Lean 返回 BrandonHilde/biggest-little-polygons 和 yoaxi001-math/polygon-sixth-distance-moment，题名不对应。本机 Mathlib v4.24.0 按 Heron、polygon area、Wirtinger 检索未定位可直接调用的主定理。未穷尽代码和社区历史。
- Google Scholar 及 Semantic Scholar 返回 429，zbMATH 接口未获取有效响应，MathSciNet 返回机构选择页。没有从这些入口获得可用于排除同类结果的证据。
