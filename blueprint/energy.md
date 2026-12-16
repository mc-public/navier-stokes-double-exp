# 局部能量与归一化试验

原稿 320–333 行的能量恒等式不需要压力乘子定理. 使用该恒等式估计具体解的通量时, 压力 3/2 范数界由[联合证明层](../upstream/PoolProbe/Pressure.lean)给出. 这里没有预设初始全空间动能受临界常数控制.

## 独立证明的能量等式

1. [逐点方程](../DoubleExp/Energy/Pointwise.lean)使用原始张量散度形式的动量方程和不可压缩性, 证明 `∂ₜ|u|²+2|∇u|²=Δ|u|²−u·∇(|u|²+2p)`. 全部梯度项均按三维平方和计算.
2. [空间分部积分](../DoubleExp/Energy/Parts.lean)只要求测试因子具有固定空间紧支撑, 不要求速度或压力紧支撑. 拉普拉斯项分部积分两次, 输运项利用散度为零转移一阶导数.
3. [局部能量](../DoubleExp/Energy/Balance.lean)先对允许随时间变化的测试函数证明单侧导数等式, 再在任意闭子区间 `[a,b]` 上积分. 固定空间截断 φ 时得到

$$
\int\phi|u(b)|^2+2\int_a^b\!\int\phi|\nabla u|^2
=\int\phi|u(a)|^2+\int_a^b\!\int\big[|u|^2\Delta\phi+(|u|^2+2p)u\cdot\nabla\phi\big].
$$

## 由压力估计得到的条件性传播

- [径向截断](../DoubleExp/Energy/Cutoff.lean)支撑在半径 r 球内, 在 r/2 球上为 1. 一阶与二阶导数代价分别是 K/r、K/r². [通量控制](../DoubleExp/Energy/Flux.lean)用 `|p||u|≤|p|^(3/2)+|u|³` 和 `|u·∇φ|≤|u||∇φ|`. 通量绝对值积分由 K/r² 倍球上动能及 3K/r 倍总密度积分控制.
- [积分转换](../DoubleExp/Energy/Window.lean)对有紧支撑且可积的能量与耗散进行实积分和非负积分换算. [单位窗传播](../DoubleExp/Backward/Flux.lean)取 `r=2D=2B⁵`, 利用[初始动能](../DoubleExp/Backward/Initial.lean)和几乎处处的通量上界, 得到对每个 `t∈[−1,0]` 的内球动能和整窗耗散各自至多 `M/B²`. 因此两项之和至多 `2M/B²`.
- [三次插值](../DoubleExp/Energy/Interpolation.lean)以 4/3、4 为 Hölder 共轭幂, 得 `∫|u|³≤X^(3/2)Y^(3/2)`, 其中 X、Y 为同一内球上的 L² 和 L⁶ 范数. 以 `X(X²+Y²)` 控制右端, 再用局部 Sobolev 控制 Y², 只留下可直接积分的耗散和常数. [时间积分](../DoubleExp/Backward/Cubic.lean)给出 `∫_{−1}^0 ∫_{B(0,D/2)} |u|³≤C/B³`.

后两个结论依赖 `PressureBound (3/2)`. 它们不等同于引理 3.2. [压力归约](pressure.md)记录了从空间估计到单位柱密度和线性顶面控制的后续推导.
