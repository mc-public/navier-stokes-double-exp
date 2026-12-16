# 引理 5.2 | 带权重启与末时涡量下界

对应第 5 节。[主库归约](../DoubleExp/Lower/Theorem.lean)使用两个编号输入：

```lean
DoubleExp.Restart.propagation : DoubleExp.Restart.Propagation
DoubleExp.terminal_of_selection :
  DoubleExp.BackwardConcentration → DoubleExp.RegularEpoch → DoubleExp.TerminalEnstrophy
```

即 3.2、3.3 共同推出 5.2. [目标球下界](lower.md)已经归约至 3.2. [有限条带估计](slab.md)已经证明, 不再作为输入. `Propagation`、`VorticityLaw` 和 `NormalizedControls` 都已有不带附加输入的证明. 具体分解的第一步是:

```lean
DoubleExp.Restart.terminal_of_steps :
  DoubleExp.RegularEpoch → DoubleExp.TargetBallLower →
  DoubleExp.Restart.Propagation → DoubleExp.TerminalEnstrophy
```

第三项参数已由 `propagation` 给出: 存在绝对 C 和阈值, 使每个有效节点均满足 (5.11). 仅当 j<J_max, 0≤t<s*+h₀/2 且 Yⱼ(t)≤1 时才需要此估计. 没有要求预先存在一条完整节点序列.

进一步, [传播桥](../DoubleExp/Restart/Propagation.lean)已给出以下较细的归约:

```lean
DoubleExp.Restart.propagation_of_controls :
  DoubleExp.FiniteSlab → DoubleExp.Restart.NormalizedControls → DoubleExp.Restart.Propagation
```

`NormalizedControls` 只涉及同一缩放场的光滑性、反热不等式及点态能量界, 不含零端、截面积分或传播假设. 从这些前提推出 5.2 的蕴含是 `terminal_of_controls`. [反时剖面](../DoubleExp/Restart/Profile.lean)进一步证明 `VorticityLaw → NormalizedControls`: 只需原变量中的涡量光滑性与正向方程的范数界.

## 已验证的路径

| 证明模块 | 内容 |
| --- | --- |
| [Step](../DoubleExp/Restart/Step.lean) | 末时质量正好是初始节点质量. 以窗口总积分严格小于后半窗长度推出存在切片 ≤1. 证明下一纵向区域包含于本步输出域、权不增, 合并为实际的两层非负积分比较. |
| [Reserve](../DoubleExp/Restart/Reserve.lean) | 令 n=⌈log₂ A⌉, 使用 A≤2ⁿ≤A², 直接推出 (5.10)、400ℓⱼ≤ηUⱼ. 若 8C/δ≤ηA 则单步代价严格小于 δ(S−t)/8. 这里使用的是严格小于, 不需要从等号情况下的平均值推断逐点存在性. |
| [Time](../DoubleExp/Restart/Time.lean) | 每 2⁴³ 步剩余时间至少减半, 全部步数足够. 归纳同时记录剩余时间、节点质量和从 0 到已达时间的积分. 达到目标后保持见证不变; 在此之前, 用区间并的次可加性覆盖整个闭区间而非离散切片. |
| [Position](../DoubleExp/Restart/Position.lean) | 证明 (z,ξ) ↦ x*+(4+z,ξ) 保持标准体积. 目标球上 d/3<z<2d, ‖ξ‖≤d/2. 只为保证球在每个输出域内使用 A≥4, 这是原稿允许的绝对阈值, 没有增加对解的限制. |
| [Ball](../DoubleExp/Restart/Ball.lean) | 目标球上指数权和横向因子之积至少 exp(ηA²⁵d²/96−d). 利用推前与迭代非负积分的不等式方向, 得到同一物理球上的 (5.13). 不额外假定切片光滑或可积. |
| [Terminal](../DoubleExp/Restart/Terminal.lean) | 以等距反射把同一个 I⁺ 放进覆盖时间段. 对 K=C₁, 若 C·6·2⁴³≤A 且 96(K+2)≤ηA, 则 (5.13) 右端严格小于 (5.3) 左端要求的下界. 选取阈值的顺序先于解和停止点. |
| [Scaling](../DoubleExp/Restart/Scaling.lean) | 反时缩放场取振幅 √(ρ³)√μ. 已核实振幅平方、a 和 b 的约束、输入输出空间及时间域的双向等价、零端与输出权指数以及 ab 的精确系数. 尚不包含积分换元或反热微分不等式. |
| [Jacobian](../DoubleExp/Restart/Jacobian.lean) | 对非负积分证明 Haar 伸缩和时间平移公式. 一维与二维空间 Jacobian 合为 ρ³. 在切片上用局部可测性和 Tonelli 得到等式, 而非反向使用单侧积分不等式. |
| [Transfer](../DoubleExp/Restart/Transfer.lean) | 由缩放场在开条带上的光滑性保证切片可测, 零端的半指数率上界由节点质量推出. 输出仅舍弃非负梯度项, 恢复原时间后留下 ρ², 不改变常数 C. |
| [Section](../DoubleExp/Restart/Section.lean) | 代替极坐标, 利用 √(1+2‖ξ‖²)≥\|ξ₁\|+\|ξ₂\| 和 ∫ exp(−\|x\|) dx=2. 由 √2 伸缩得 ∫ μ≤8. 截面上界 16ρ∫ μ≤128, 正好适用于 4.3 的非严格界. |
| [Multiplier](../DoubleExp/Restart/Multiplier.lean) | 把含常数振幅的乘子写成严格正二次式的光滑复合, 直接微分得到梯度范数 ≤f/2、拉普拉斯绝对值 ≤2f, 包括横向原点. |
| [Product](../DoubleExp/Restart/Product.lean) | 闭柱切片的乘积法则和欧氏列向量范数给出原稿 4‖v‖+2‖∇v‖ 的反热估计与 4f 的点态上界. |
| [Parabolic](../DoubleExp/Calculus/Parabolic.lean) | 空间一阶按 ρ、二阶按 ρ², 两个时间区间之间的导数按 −ρ². 只要求时间映射将给定区间映入原区间, 不延拓原解. |
| [Cylinder](../DoubleExp/Calculus/Cylinder.lean)、[Symmetry](../DoubleExp/Calculus/Symmetry.lean) | 将区间内导数与空间切片联系起来, 用柱内点逼近闭时间面, 在端点同样得到 ∂ₜ∂ᵢ=∂ᵢ∂ₜ. |
| [Momentum](../DoubleExp/Calculus/Momentum.lean)、[Vorticity](../DoubleExp/Calculus/Vorticity.lean) | 由散度形式和不可压缩性得到对流形式, 逐分量微分. 空间混导交换消去压力, 循环索引证明伸展项的符号. 结论为 Δω−∂ₜω=(u·∇)ω−(ω·∇)u, 及相应的欧氏范数界. |
| [Profile](../DoubleExp/Restart/Profile.lean)、[FromSlab](../DoubleExp/Restart/FromSlab.lean) | 对同一有效节点, 以停止点的闭条带控制原场, 把涡量微分不等式拉回单位时间窗, 乘横向权, 应用 4.3 并返回物理变量. 不引入独立的导数或截面假设. |

## 联合构建

[选择引理与最终合成](../upstream/PoolProbe/Regularity.lean#L15-L23)提供 `BackwardConcentration` 和 `RegularEpoch`。前者对每个允许的 h 给出浓缩种子，后者给出全空间共同时间窗。代入上面的归约后，`Proved.terminal` 的类型正是 `TerminalEnstrophy`。
