# 命题 1.3 | 从末时涡量恢复条带速度质量

对应原稿 712–724 行和[冻结声明](../DoubleExp/Targets.lean#L47-L52). [证明入口](../DoubleExp/Mass/Theorem.lean)的两条类型分别是:

```lean
DoubleExp.slab_mass_of_terminal :
  DoubleExp.StoppingPoint → DoubleExp.TerminalEnstrophy → DoubleExp.SlabMass
DoubleExp.slab_mass_of_selection :
  DoubleExp.StoppingPoint → DoubleExp.BackwardConcentration → DoubleExp.RegularEpoch →
  DoubleExp.SlabMass
```

以上是主库的归约。联合构建将第 3 节的三个证明传入，得到[命题 1.3 的直接证明](../upstream/PoolProbe/Regularity.lean#L15-L25)。

## 坐标、权与积分分部

1. [坐标](../DoubleExp/Mass/Coordinates.lean). 把速度场平移到 `x=x_*+(4+z,ξ)` 坐标, 保持原物理时间不变. 证明旋度、导数和 scaledSize 与该平移交换. 在 `0<z<L` 直接使用同一停止点的 Clear, 获得速度与旋度的一阶控制.
2. [末时权](../DoubleExp/Mass/Weight.lean). 取横向权 μ 为重启乘子在 ρ=1 时的平方. 证明逐分量 `|∂ᵢμ|≤μ`. 取纵向过渡函数之差 ψ, 在 `10<z<L/2` 恒为 1, 在外域每点的邻域恒为 0. 导数界 D 在选择场之前固定.
3. [移除指数](../DoubleExp/Mass/Removal.lean). `S≥h₀` 保证原纵向指数至多 `L²/(4h₀)`. 用原截面 Tonelli 公式得到 `∫ψμ|ω|²>exp(−L²/(4h₀))`. 所用实积分有独立的可积性证明, 其支配函数总质量至多 8L.
4. [乘积可积性](../DoubleExp/Mass/Test.lean)与[分部积分](../DoubleExp/Mass/Parts.lean). 对 `f=ψμω_k`, `g=v_j`, 逐项证明 `fg`, `(∂ᵢf)g`, `f(∂ᵢg)` 均可积. 直接调用 Mathlib 的全空间 Fréchet 导数积分分部定理, 不假设横向无穷处存在边界迹. 对六个有符号的标量项分别估计, 得 `∫ψμ|ω|² ≤ H∫μ|v|`, 其中右端在 `0<z<L` 积分, `H=6(D+2)`.

## 三次质量和指数

[三次恢复](../DoubleExp/Mass/Cubic.lean)采用等价的初等估计替代 Hölder: 在 `T|v|≤1` 与其补集分别证明 `Tμ|v| ≤ μ+T³|v|³`. 取 `T=16HL exp(L²/(4h₀))`, 由严格下界推出 `8L<T³∫|v|³`. 如果三次质量为无穷, 原下界直接成立; 反证时先证明它有限才换成实积分.

[指数与位置](../DoubleExp/Mass/Powers.lean). 令 `R=A^(2F₀+5)=L²/h₀`. 当 `A≥max(4,16H)` 时, `T³≤exp(9R)≤exp(A^Q₀)`. 因 `L≥32`, 得到冻结的 `exp(−A^Q₀)` 下界. 停止点的位置上界仅在最后用于证明 `1<x₁<A^P₀`, 其中 `2(⌈C₀A³⌉+1)≤A⁵` 对 `A≥max(4,C₀)` 成立. 平移对 Lebesgue 体积保持不变. 不限制停止点的横向坐标.
