# 完整几何定理验证报告

**验收等级 A。** 日期 2026-12-14。工程 Polygon 0.1.0。在下述数学模型中，任意边数、严格域、任意固定配对、实数指数范围、比例等号和所有 p>4 的反例已经由 Lean 4 内核验证。原始题目 [5153591](https://math.stackexchange.com/questions/5153591/)。没有将解析面积或最大值存在性作为前提。

## 定理读法

|入口|实际量化与结果|
|---|---|
|Polygon.main_inequality|任意至少三元素的有限类型，实数 1≤p≤4。输入 a,b 满足逐项正及每一边严格小于其余边之和。证明 c 也满足条件，三组面积均有最大值，M(a)^(p/2)+M(b)^(p/2)≤M(c)^(p/2)，等号当且仅当存在同一正比例因子。|
|Polygon.counterexamples|每个实数 p>4，都存在 Fin 3 上的两组合法边长，合并后可行且严格违反不等式。|
|Polygon.optimal_range|对任意实数 p≥1，所有 n≥3 和合法边长普遍成立当且仅当 p≤4。|

pair p a b 定义为 (a^p+b^p)^(p⁻¹)。有限类型的可判等实例服务于有限求和，可对任意 Fin n 取用。共同索引表示任意配对，与多边形遍历次序独立。

## 几何核验

- Area.lean 的 polygonAreas 遍历起点、平面边向量和所有边长排列。最后一边由闭合确定。平方长度条件和正输入共同固定每个长度。列表里的额外标签仅在估计时分配半角，不限制几何形状。
- Simple.lean 定义半开边上的仿射插值。任意不同边的半开参数区间的像均不相交。这允许相邻端点衔接，又排除了自交和重复顶点。每条边非零，故边内部自身无回折。
- 面积取标准鞋带和绝对值的一半，限制为正。shoelace 将该量与行列式求和联系。upper_simple 通过镜像处理负向。simple_attains 和 M_eq 证明圆内接实现简单、非退化，确实达到上界。工程未将鞋带面积另行等同于内部点集的勒贝格测度。
- Existence.lean 用介值定理分支构造，Smooth.lean 构造局部二阶光滑逆。Path.lean 和 Segment.lean 在严格域内证明非径向二阶导严格负，ChainMain.lean 处理比例及非比例情况。
- Sharpness.lean 中 tri_area 将坐标等腰公式接回同一 M。反例定理的最终陈述只含原定义，未用浮点值替代存在性。

## 构建与可信边界

Windows x86-64，Lean 4.24.0，Lean commit 797c613eb9b6d4ec95db23e3e00af9ac6657f24b。官方 [Windows 压缩包](https://github.com/leanprover/lean4/releases/tag/v4.24.0) 的实测 SHA-256 为 c2fcf1cba1089e526e184de2a6f6763a6e15596a2991f096dfacd4a6e3ce2cdd，与 GitHub 发布元数据一致。Mathlib 固定为 [f897ebc](https://github.com/leanprover-community/mathlib4/tree/f897ebcf72cd16f89ab4577d0c826cd14afaafc7)。

主目录和新建干净目录均完成 lake build（2321 个 Lake 任务，包含依赖）。复核目录使用单独的依赖工作树，从本机 Git 对象取固定提交，复用官方 Mathlib 下载缓存，重新解压并从源文件编译项目各模块。未复用主目录的 Polygon 编译产物。两份工程的 24 个模块 SHA-256 一致。此为同机复建，未在另一操作系统执行。

两次 #print axioms 均为 96/96，通过逐项比对。三条最终定理和其余具名定理仅有 propext、Classical.choice、Quot.sound。未发现未证明占位符、自定义公理、原生计算证明或直接假设目标结论。Replay.lean 在仅载入上游依赖的基线中重新提交本项目模块数据，24 个模块共提供 352 个常量，三条主结论均重放成功。重放使用相同的 Lean 内核，不构成独立内核实现。详见 AXIOM_AUDIT.md 与 Reports 下原始记录。

## 研究结论与边界

Zixuan He 在 [2026-12-10 的预印本](https://doi.org/10.5281/zenodo.25026762) 中已给出同一完整数学结论。本次工作提供可复核的几何形式化与另一种组织证明的方式。未认定全球首创，未通过独立同行评审。原稿由 ChatGPT 推导和撰写，本次复核、补充推导、Lean 工程、运行和文稿由 Codex 完成。公开版本署名 frost mercy。
