# 压力识别与引理 3.1、3.2 的共同归约

对应原稿附录 A和引理 3.2. 本页区分原压力、张量生成的候选压力与两者之差. 不能直接选取新的压力代表作为解类的一部分.

## 原解在每个闭时刻满足的方程

[逐时 Poisson 配对](../DoubleExp/Pressure/Poisson.lean)对原始散度形式的动量方程求散度. 在闭时间柱上, 通过混导交换和不可压缩性消去 `∂ₜ div u` 与 `Δ div u`. 对任何紧支撑光滑空间测试 ψ, 得

$$
\int p\,\Delta\psi=-\sum_{i,j}\int u_i u_j\,\partial_i\partial_j\psi.
$$

[局部化](../DoubleExp/Pressure/Localize.lean)证明: 若两个源速度在 D 上相同, 两个 L² 压力之差在 D 内弱调和. 证明使用混导支撑包含于测试函数的支撑, 并在相减前核查两个积分可积.

[坐标转换](../DoubleExp/Pressure/Coordinates.lean)分别传递标准基方向、二阶混导、拉普拉斯和带限制的 Lebesgue 测度. `Fin 3 → ℝ` 上的球定义为欧氏球的原像, 不使用函数空间的默认范数. 测试函数的紧支撑、球内支撑及分布配对都随坐标转换一起核查.

## 主库中的两个显式空间输入

1. [ScalarEstimate q](../DoubleExp/Pressure/Tensor.lean): 对每个 `g ∈ L² ∩ Lᑫ` 和每一对指标, 存在 L² 函数 f, 它满足 `∫ f Δψ = −∫ g ∂ᵢ∂ⱼψ` 以及 `‖f‖q ≤ Cq ‖g‖q`. 只需要 q=3/2 和 q=9/4. 不预设张量求和或与原解压力的一致性.
2. [Interior](../DoubleExp/Pressure/Uniqueness.lean): 弱调和的 L^(3/2) 函数在半径 R/2 球上的本质上确界至多为 `H/R²` 倍半径 R 球上的 L^(3/2) 范数.

[张量输入](../DoubleExp/Pressure/Products.lean)只用 L²∩L⁶ 恢复 L⁴ 及两个所需的 L^(2q) 范数有限性. 每个张量分量受速度范数平方控制, [九项求和](../DoubleExp/Pressure/Tensor.lean)只损失因子 9. 两个同源压力的差在全空间弱调和. 由 L² 上界, 其半径 R 球上的 L^(3/2) 范数至多按 R 线性增长. 把内估计应用于可数个扩张球并统一零测例外, 得两压力几乎处处相同. [逐时来源](../DoubleExp/Pressure/Estimate.lean)给出两个指数的原压力估计及右端有限性, 不引入未知的高阶范数常数.

## 单位试验与返回原解

- [近远场](../DoubleExp/Pressure/NearFar.lean)使用与原稿等价的局部估计路线: 在大球外将速度置零, 取对应候选压力 n. 近场由球内速度 L³ 范数平方控制. 余项 `p−n` 在大球内弱调和, 用内估计替代直接计算无穷远核卷积, 保留 `B²/R²` 增益. 这不声称证明了原稿所有核表示公式.
- [单位球压力](../DoubleExp/Backward/Pressure.lean)取 `R=B⁵/2`, 得单位球上压力 3/2 次积分至多是近场速度三次积分与 `B⁻³` 之和的常数倍. 只对真实速度和压力积分, 因此无须假设辅助压力族随时间可测.
- [单位柱和顶面](../DoubleExp/Backward/Test.lean)结合[局部能量](energy.md)得到 `F(1)≤M/B³`. 取 B 足够大后得 `Y(1)≤3(M+1)/B`, 用引理 2.1 的线性估计恢复四项点态界, 再按[原稿尺度](spatial.md)返回到同一停止点的每个允许时间.

因此主库中 3.1 和 3.2 现在都由 `LocalSmallness`, `Interior`, `ScalarEstimate (3/2)` 推出. 对应类型和公理清单分别在[自动核验](../scripts/check.py)和[展开审计](../Audit.lean)中单独检查. 这不是两条编号结果的无条件证明.

## 联合构建: 两个空间输入的证明

[第二个 Lake 工程](../upstream/PoolProbe/Pressure.lean)使用[固定的 Lean Pool 版本](../upstream/lake-manifest.json), 直接导入 `InteriorSupDisplay` 与 `RieszPressureLp`. 对应 216 个本机已编译 CKN 源模块, 与主库共用同一版 Mathlib. 压力证明不使用未完成的上游练习文件, 不以弱解结论替换原始解类.

1. `Pool.round_eq` 证明上游显式欧氏球恰为项目球的原像. 对调和余项用 3R/4 球的本质上界, 再限制到 R/2. 只在已知范数有限时取实数值.
2. `Pool.output_two` 在同一 L²∩Lᑫ 输入上比较 q 和 2 的算子, 推出输出属于 L². `Pool.scalar_estimate` 同时验证算子范数和 `∫ f Δψ = −∫ g ∂ᵢ∂ⱼψ`. 这个符号与真实压力的配对一致, 无需对原点的分布项做任何舍弃.
3. `Pool.actual_pressure` 适用于 `1<q≤3`, 同时确认右端有限. [展开核查](../upstream/Audit.lean)对所需的 `(q,2q)=(3/2,3),(9/4,9/2)` 逐项验证原 `ClassicalOn` 下每个闭区间时刻的估计, 不是另取等价类压力后再修改解.
4. `Pool.stopping` 与 `Pool.concentration` 的参数 `LocalSmallness` 已由[局部小量证明](../upstream/PoolProbe/Smallness.lean)给出。[最终合成](../upstream/PoolProbe/Regularity.lean)中仅定理 1.2 保留 `Continuation` 这一显式前提。`--pool` 会重新构建并检查这些签名及公理。不带该参数时只验证主库归约。
