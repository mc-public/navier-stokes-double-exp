# 附录 A.1 | 旋度、散度和三维 Sobolev

对应英文稿 768–786 行. 本节是非编号分析工具. 证明对象是原稿所用的光滑场及其切片, 不宣称建立了所有抽象弱 H¹ 函数的密度理论.

## 积分恒等式和截断

[混导积分](../DoubleExp/Analysis/DivCurl.lean)先证明 `∫∂ᵢf ∂ⱼg=∫∂ⱼf ∂ᵢg`, 再展开三维平方和. 已证对固定空间紧支撑的光滑场, 每个时刻都有

$$
\int |\nabla v|^2=\int |\operatorname{curl}v|^2+\int |\operatorname{div}v|^2.
$$

[局部乘积](../DoubleExp/Analysis/Localized.lean)分别计算 `curl(χv)` 和 `div(χv)` 的误差, 证明两项平方和恰为 `|∇χ|²|v|²`. [球上能量](../DoubleExp/Analysis/Energy.lean)把实积分等式转为非负积分估计, 并给出以球上涡量和速度平方积分控制内球速度 L⁶ 的结论.

## Sobolev 常数和作用域

- [紧支撑](../DoubleExp/Analysis/Sobolev.lean): 对同版 Mathlib 中已证明的 `MeasureTheory.eLpNorm_le_eLpNorm_fderiv_of_eq_inner` 取 n=3、p=2、p'=6. 在标准坐标基上用 Cauchy–Schwarz 证明 Fréchet 算子范数不大于坐标平方和范数. 不是以未经核查的 Sobolev 假设代替原稿证明.
- [全空间](../DoubleExp/Analysis/Whole.lean): 在光滑且具有有限空间 L² 范数的切片上, 截断误差最多为 `C/(n+1)` 倍该范数. 用 Fatou 引理去截断, 得 `‖v‖₆≤S‖∇v‖₂`, 右端不含额外的 L² 项.
- [内球](../DoubleExp/Analysis/Ball.lean): 只需在 `B(x,r)` 内光滑. 在半径 r/2 的内球上, 速度 L⁶ 至多为 `S(‖∇v‖₂+(K/r)‖v‖₂)`, 两个右端范数均取在原球. 通过固定过渡函数的伸缩和平移获得与半径、球心无关的 K.
- [闭时间切片](../DoubleExp/Analysis/Slices.lean): 由 `SmoothL2` 所有阶数的时间本质界和联合连续性, 在良好时间稠密集中取趋向给定时刻的序列, 以 L² 下半连续性获得同一界. 这包括闭时间区间两端. 从而原压力每一切片属于 L², 原速度属于 L²∩L⁶. 没有用到这些范数的定量大小.

## 引理 3.2 的第一次应用

原稿 308–319 行归一化到 `[−1,0]`, 取 `R=B¹⁴`, `D=B⁵`. 在临界上界 B≥2 和时刻 −1 的大球涡量平方积分至多 `B⁻¹²` 下, [初始动能证明](../DoubleExp/Backward/Initial.lean)由球上的散度旋度与 Sobolev 估计得到内球 L⁶ 范数平方至多 `C/B¹²`. 由于 `2D≤R/2`, 再用 Hölder 得 `∫_{B(0,2D)} |v(−1)|²≤C'/B²`. 这个推论不假设初始全空间动能受 B 控制. 它本身不包含后续的时空通量估计、压力分拆或原变量下的浓缩结论.

## 从单位试验返回原停止点

[单位试验](../DoubleExp/Backward/Return.lean)要求在上述条件和 B 充分大时, `scaledSize v 1 (0,0)≤C/B`. 已独立验证的蕴含为 `Backward.UnitTest → BackwardConcentration`. 在[压力证明层](pressure.md)中, 单位试验与[已证的 2.1](../upstream/PoolProbe/Smallness.lean)合成后给出 [Proved.concentration](../upstream/PoolProbe/Regularity.lean).

1. 取 `B=A¹⁰`, `r=√h`. [旋度的缩放](../DoubleExp/Scale/Vorticity.lean)逐项给出速度、速度梯度、涡量、涡量梯度的因子 `r,r²,r²,r³`. 球上涡量平方积分的换元因子为 `r⁴/r³=r`. 若原稿种子下界不成立, 则归一化初始平方积分至多 `r/(A¹²⁰r)=1/B¹²`, 空间半径恰为 `B¹⁴`.
2. `[−1,0]` 完整映入原时段, 包括 h 的两个允许端点. 由 `h≥1/(4A⁵)` 和 `8C≤A` 得 `C/A¹⁰≤r³`. 因 `r≤1`, 四个因子都至少为 r³. 单位试验将迫使原始坏点处的四项总和至多为 1, 与严格超界矛盾. 未将坏点改成速度单项超界.
