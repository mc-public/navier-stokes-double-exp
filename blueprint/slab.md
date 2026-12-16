# 命题 4.3 | 有限条带上的传播

对应原稿和[冻结声明](../DoubleExp/FiniteSlab.lean#L32-L49). 记 `b=ηB`, `δ=2⁻⁴⁰`, `η=2⁻³²`, `R=2¹⁴`, `κ=10⁴`. 原场只需在 `a/2<x<2B`, `0≤s≤1` 光滑, 不指定侧面数据. 已证命题的第一步: 存在与 a、B、场和分量数无关的绝对常数 C, 使

$$
X_0=\int_0^\delta\int_{a<x<b} e^{2\kappa x^2}W[v]\,dy\,ds\le C.
$$

## 纵向平均

1. [局部抛物微分](../DoubleExp/Calculus/OpenScale.lean)使用开空间域内的局部导数相等性, 不对侧面外的值求导. [参数](../DoubleExp/Slab/Geometry.lean)证明整个高斯试验域映入原域, `R√t≤1/64`, `x≥0.9z`.
2. [缩放](../DoubleExp/Slab/Rescale.lean)取 `w(θ,X,Ξ)=v(tθ,z+√t X,√t Ξ)`. 直接验证引理 4.2 的轴向输入, `M²=128/t`. 时间导数在各自区间内取, 没有借用时间延拓. 全空间能量满足 `tW[v]≤W[w]≤W[v]`.
3. [换元](../DoubleExp/Slab/Transport.lean)保留空间因子 `t^(3/2)`、时间因子 t 和平均中的 `t^(−1/2)`. 零端只用空间 Jacobian. [双项估计](../DoubleExp/Slab/Average.lean)得到 `G_t(z)≤256t` 和 `G_t(z)≤C exp(−R²z²/800)+C t^(−1/2) exp(R²z²−0.9Bz)`.
4. [几何平均](../DoubleExp/Slab/Mean.lean)先验证原稿中的两项 `√t exp(−z²)` 与 `t^(1/4) exp(−Bz/4)`. 再用 `z≥7`, `B≥1000` 将二者都放宽到 `t^(1/4) exp(−|z|)`, 从而中心积分有统一上界 `64√C t^(1/4)`.
5. [Tonelli 换序](../DoubleExp/Slab/Tonelli.lean)只对原域中的非负标量能量做零延拓. 由 `|z−x|<√t` 推出 `4z²≥2x²`, 中心区间长度恰是 `2√t`. 恢复的是 `[t,2t]` 的整个积分, 不是某个单独时刻的切片.
6. [完整覆盖与选时](../DoubleExp/Slab/Window.lean)在时间上采用等价的二进制窗口求和, 代替连续的 `dt/t` 积分. 选 `t_j=δ·2^(−j−1)`, 窗口并覆盖 `(0,δ]`, 且 `t_j^(1/4)≤(7/8)^j`. 用非负积分次可加性得到 `X₀≤512√C`. 零时刻仅在这个时间积分中是零测集, 不能在初始迹估计中忽略. 证明切片可测后用有限测度上的均值原理找到 `s₀∈[δ/2,δ]`, 满足 `slice(s₀)≤2 X₀/δ`, 包括 `X₀=0`.

此处的 C 是纵向平均双项估计的常数. 下文记 `X₀≤C₀`, 其中 `C₀=512√C`.

## 增长权与两层截断

- [相位](../DoubleExp/Slab/Growing.lean)取 `S=s₀`, `β=b/(2δ)`, `g=β(S−s)x+κx²`. 已证 `p=gₓ`, `q=−βx/2−p²/4`, `qₛ−p qₓ=βp+κp²`. 引理 4.1 的第一种密度给出 `4κ|fₓ|²`, `1000|∇f|²` 和 `((κ−250)p²+β(p−500x))|f|²` 三项.
- [双层截断](../DoubleExp/Slab/Cutoff.lean)取 `ψ(x)=T(x−a−1)−T(x−b+2)`, T 是在 0 以下为 0、1 以上为 1 的光滑过渡函数. 两个过渡区均严格包含于开条带内, ψ 在中间区恒为 1. K 由固定过渡函数的一二阶导数控制, 与 a、B 无关.
- [局部场](../DoubleExp/Slab/Field.lean)将时间导数从 [0,1] 限制到 [0,S] 并验证去截断条件. 对 `V=ψv`, `f=exp(g/2)V`, [吸收](../DoubleExp/Slab/Absorb.lean)直接对平方求和, 得 `exp(g)W[V]≤2|∇f|²+p²|f|²`. 三个正项之和至少为 `500 exp(g)W[V]`; 内区反热损失至多 `100 exp(g)W[v]`, 于是可保留 `exp(g)W[v]`. 横向导数由完整梯度项控制.
- [指数比较](../DoubleExp/Slab/Rates.lean)与[逐点比较](../DoubleExp/Slab/Pointwise.lean)在外层给出 `g≤ab+2κx²`, 在初始端给出 `g≤Bx/2` 和 `b² exp(g)≤exp(Bx)`, 末时用 `g=κx²` 和 `p=2κx` 吸收导数系数. 在 `0≤s≤δ/4`, `32a<x<b/2` 直接得到 `g≥2ab+bx/16`.

## 积分、端点与绝对常数

[切片积分](../DoubleExp/Slab/Slices.lean)分别验证初始数据、选定末时和完整时间窗的可积性, 避免依赖不可积时的实积分默认值. [时空积分](../DoubleExp/Slab/Integrate.lean)先加入 `exp(1000) cost(K,10) exp(ab)` 倍的 X₀ 密度消除外层负项, 再缩小到目标区域. 由已经证明的第一种去截断不等式控制时间两端之差, 得

$$
\int_0^{\delta/4}\!\int_{32a<x<b/2} e^{bx/16}W[v]\,dy\,ds
\le e^{-2ab}\left(D_K\frac{2C_0}{\delta}+D_0+e^{1000}\operatorname{cost}(K,10)e^{ab}C_0\right).
$$

这里 `D_K=endCost K`, `D₀=startCost` 只依赖 K 和固定数值. [命题证明](../DoubleExp/Slab/Theorem.lean)用 `exp(ab)≥1` 得到准确的最终衰减 `exp(−ab)`. 存在常数先于 a、B、分量数和场选取, `DoubleExp.finite_slab : DoubleExp.FiniteSlab` 精确匹配冻结声明. [应用到重启](../DoubleExp/Restart/PropagationProof.lean)后式 (5.11) 不再需要未证数学输入. 这不包含原稿中另列的无编号侧边界反例。
