# 边长幂和与多边形最大面积

**frost mercy** · [English PDF](Papers/Polygon-EN.pdf) · [中文论文](Papers/Polygon-ZH.pdf) · [Release](https://github.com/1978472/Polygon-Lean4/releases/tag/v0.1.0)

正式入口为 Polygon.lean。工程使用 Lean 4.24.0 和固定提交的 Mathlib。Windows 下在本目录运行 .\check.ps1，已有项目会使用相邻 Tools 中的官方工具链，不修改全局 PATH。首次在其他设备构建见 REPRODUCE.md。

## 如何核查结论

1. 先读 Polygon/Area.lean 的 polygonAreas 和 M。顶点来自实数平面上的累积边向量。第一边和末边单列，其余边记录为列表。任意排列由 List.Perm 表示。长度条件使用平方范数，正边长保证无歧义。中间边附带的实数标签不参与实际面积或长度约束。
2. Polygon/Simple.lean 的 apart 要求任意两条半开边的点不重合。相邻边只能在衔接处共用顶点，每个点按起点计一次。面积是鞋带和绝对值除以二。正面积排除退化。M_eq 证明上确界达到，镜像处理反向。
3. Polygon/Main.lean 的 main_inequality 量化任意至少三元素的有限索引类型，实数 p 取闭区间 [1,4]。配对由共同索引表示，b 的任意重排仍属于全称量化范围。最后的双向蕴含要求同一正比例系数。
4. Polygon/Sharpness.lean 的 counterexamples 与 optimal_range 将等腰截面接回同一 M。对任意实数 p>4 均给出严格反例。

证明不依赖实验数字。几何面积按标准鞋带公式定义，未在测度论中另行证明与内部区域勒贝格测度等价。He 的 2026 年 12 月 10 日预印本已包含相同数学结论。原稿由 ChatGPT 生成，本次形式化、复核、补充推导、实验和文稿由 Codex 完成。未宣称首创，未经过独立同行评审。
