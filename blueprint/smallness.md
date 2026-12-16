# 引理 2.1 | 局部小量和四项线性估计

对应原稿 109–130 行及移心步骤. [冻结声明](../DoubleExp/Local.lean#L59-L69)适用于任意开柱, 没有全空间有限能量、压力规范或侧边界光滑的要求.

## 尺度与压力中心化

1. [局部测度换元](../DoubleExp/Smallness/Measure.lean). 对 `F(x,s)=(y+rx,b+r²s)`, 参考柱半径为 ρ, 推前测度为 `r⁻⁵` 倍物理柱 `Q_{ρr}(b,y)` 上的体积. 逐时压力均值的空间体积和分子都带 `r⁻³`, 抵消后仅剩压力自身的 `r²`.
2. [范数换元](../DoubleExp/Smallness/Invariance.lean). 变换场为 `r u∘F` 与 `r² p∘F`. 速度和中心化压力的时空范数乘子分别为 `r^(−2/3)` 和 `r^(−4/3)`. 因此任意 ρ>0 时有 `Y_new(ρ)=Y_old(ρr)`, 两项各自相等.
3. [微分和方程](../DoubleExp/Smallness/Equation.lean). 直接使用开柱内部的导数, 无散式乘 `r²`, 动量式各项乘 `r³`. 分量通量未换成其他定义. 四项尺度量逐点协变, 包括涡量的空间梯度.
4. [子柱振荡](../DoubleExp/Smallness/Recenter.lean). 允许任意逐时函数 `c(t)`. 若 `p−c` 在子柱的 3/2 范数有限, 先证明其在子柱上可积, 再由 Fubini 得到原压力在几乎每个空间切片可积. 子柱去均值消去 c, 范数至多增大两倍. 若右端无穷则直接比较. 不要求母柱的未中心化压力时空可积.

## 单位顶点测试

`Core` 的两个辅助场全局光滑, 只要求在单位开柱内满足方程. [截断构造](../DoubleExp/Smallness/Interior.lean)说明为何不需要对原解加强任何假设. 对单位半柱中任一点 `(x,t)` 取半径 1/4 的后向柱. 空间截断在半径 3/4 内为 1, 支撑在半径 7/8 内. 时间截断以 `t−1/32` 为中心, 外半径 `1/32−t/2`, 因此最晚支撑时刻为 `t/2<0`. 在整个小闭柱上保持原值, 不在母柱边界作延拓. [限制引理](../DoubleExp/Smallness/Restriction.lean)检查方程、逐时压力均值、顶面空间导数均未改变.

[双向等价](../DoubleExp/Smallness/Center.lean)把四项顶点测试恢复到原来的任意开柱. 小柱的 Y 增大至多 `D=2·4^(4/3)` 倍. 若单位测试给出 ε、C, 则 `ε/D` 和 `64 C D` 可用于原声明. 因子 64 来自外半径三次方, 不改变对 Y 的线性依赖. [顶面定理](../DoubleExp/Smallness/Top.lean)在 `SmoothToTop` 条件下补入同一常数的顶面界. 反向直接在辅助场上使用原引理.

## 内柱局部能量和速度插值

对应原稿 132–144 行. 在上面已归约的单位辅助场上, 取 `Y(1)≤E≤1`. [逐时规范](../DoubleExp/Smallness/Normalize.lean)减去单位球上的压力均值, 不改变方程或小柱振荡. [能量等式](../DoubleExp/Smallness/Balance.lean)只对测试非零的位置使用动量式与无散条件, 不在截断后的柱外使用方程.

测试函数在半径 15/16 的闭柱上为 1, 空间支撑在半径 31/32 的闭球内, 底面取 0. [通量估计](../DoubleExp/Smallness/Flux.lean)先把中心化压力与速度按 3/2 和 3 配对, 不用 `∫|p|^(3/2)` 代替乘积, 从而没有损失 E 的幂次. [内球能量](../DoubleExp/Smallness/Energy.lean)给出 `sup_t ∫|u|² ≤ C E²` 和 `∫∫|∇u|² ≤ C E²`. 常数在选解之前确定.

[第二次空间截断](../DoubleExp/Smallness/Six.lean)在 7/8 球上为 1, 在 15/16 球外为 0, 齐次 Sobolev 给出 `∫‖u(t)‖₆²dt ≤ C E²`. [插值](../DoubleExp/Smallness/Interpolation.lean)在每个切片上分解 `|u|^(10/3)=|u|^(4/3)|u|²`, 再积分得到 `‖u‖_{L^(10/3)(Q_{7/8})} ≤ C E`. 全程未除以 E, 因而包括 E=0.

## 固定空间平滑与局部压力二次项

对应原稿 146–173 行的部分推导. [局部配对](../DoubleExp/Smallness/Poisson.lean)只在单位开柱内取散度. [逐时分解](../DoubleExp/Smallness/Slice.lean)把实际截断取为 χ², 在 7/8 球上恒为 1. 每个内时刻, 用已核验的标量乘子得到一个可测的空间函数 f, 满足 `‖f‖_{3/2}≤C‖u‖_{L³(B₁)}²`, 并使实际压力 p 与 f 的差在 7/8 球上弱调和.

不对这些 f 的时间可测性作假设. 用[径向核](../DoubleExp/Smallness/Radial.lean)定义 `Aₐ p(x)=∫a³ k(a(y−x))p(y)dy`. [逆半径导数](../DoubleExp/Smallness/Dilation.lean)恰是紧支撑函数的负拉普拉斯. 当 `a>1/2` 且 x 在 3/4 球上时, 对弱调和差测试可得 `Aₐ(p−f)=A₁(p−f)`. [固定尺度余项](../DoubleExp/Smallness/Remainder.lean)在光滑侧令 a 趋于无穷, 在 f 一侧用 Young 收缩与 Fatou 控制. 最后仅对光滑的 `p−A₁p` 和速度使用 Tonelli, 得到

$$
\|p-A_1 p\|_{L^{3/2}(B_{3/4}\times(-1,0))}\le C\|u\|_{L^3(Q_1)}^2.
$$

[联合证明](../upstream/PoolProbe/Young.lean)无额外的乘子、卷积或压力假设. 这是原稿分解的一个替代实现: 不声称 `A₁p` 自身调和, 也不声称残差在全空间满足此界. 后续热方程只在 3/4 内球使用分解.

## 平滑项的梯度、压力振荡和尺度迭代

[平滑项的梯度](../DoubleExp/Smallness/Gradient.lean)由固定核的全局 Lipschitz 界控制. 比较两个平移核后, 空间导数上界为 `K∫_{B₁}|p(x,t)|dx`, 不需对原压力求导. [时间包络](../DoubleExp/Smallness/Envelope.lean)的 `L^(3/2)` 范数至多为单位柱压力范数的固定倍数. 对已经中心化的压力, [第一热表示的压力输入](../DoubleExp/Smallness/Split.lean)给出 3/4 球内余项的 `C E²` 界和平滑项空间偏导的可积时间包络, 后者的时间积分至多为 `C E`.

[振荡](../DoubleExp/Smallness/Oscillation.lean)先减去平滑项在球心的值, 再扣除小球逐时均值. 平滑项的空间增量给出一份半径因子, 小球体积的 `2/3` 次幂再给两份. 乘回归一化因子后得到原稿的 `θ^(5/3) Π(r)`; 二次项为 `θ^(-4/3) U(r)²`. 联合工程的 `Pool.oscillation_decay` 对每个 `0<r≤1` 和 `0<θ≤1/2` 都成立, 未引入额外的速度一步衰减假设.

[尺度迭代](../DoubleExp/Smallness/Iteration.lean)使用下段已验证的 `VelocityDecay`. [先选缩率再选阈值](../DoubleExp/Smallness/Ratios.lean), 在相同的 `rₖ=θ^k` 上首先得到 `Y(rₖ)≤E rₖ^(3/4)`, 再利用该界的平方吸收压力递推, 得 `Π(rₖ)≤M E rₖ^(3/2)`. `θ`、阈值和 `M` 都在选解之前固定, 推导包括 `E=0`. [联合结论](../upstream/PoolProbe/VelocityDecay.lean)不再保留额外的速度衰减前提; 这还不是速度、涡量和联合梯度的顶点估计.

## 第一热表示

[变时热核](../upstream/PoolProbe/HeatMoving.lean)对 `s<t` 求导, 两次空间分部积分把拉普拉斯移回场上. [上端迹](../upstream/PoolProbe/HeatTrace.lean)复用 TauCeti 的近似恒等式: 先冻结 `f(t)`, 再用热核质量 1 及固定紧支撑上统一的时间增量界处理 `f(s)-f(t)`. [通量表示](../upstream/PoolProbe/HeatFlux.lean)再将散度的每个空间偏导移到热核上, 并证明各项时间可积. 所有方程等式只需在开时间区间内成立.

[速度乘积公式](../upstream/PoolProbe/VelocitySource.lean)取 `H=u⊗u+(p−A₁p)I`, 保留误差中的 `−φ∂ᵢA₁p`. [固定截断](../upstream/PoolProbe/VelocityCutoff.lean)的空间支撑包含在闭 11/16 球内, 时间半宽为 1/2, 在闭 5/8 柱上恒为 1. 第一热表示可在辅助场的闭内柱上评价, 但只用原开单位柱内的方程.

[时空改写](../upstream/PoolProbe/HeatConvolve.lean)先从 [滞后 `0<t−s<1` 的核及一阶导数的时空 L¹ 可积性](../upstream/PoolProbe/HeatLag.lean)取得 Fubini 所需的逐点可积性, 再换时间变量得到与原轨道积分的逐点等式. [主通量](../upstream/PoolProbe/VelocityPrincipal.lean)是 `−φH`, 其时空 `L^(3/2)` 范数只需 `E²`. Young 将同一二次界传给主卷积, 常数不依赖解.

[分项等式](../upstream/PoolProbe/VelocityPieces.lean)将速度分成该主卷积、两个截断误差卷积和光滑压力项. [光滑压力项](../upstream/PoolProbe/HeatEnvelope.lean)由热核质量 1 与已证时间包络直接得到 `C E` 点态界. 在闭 1/2 柱评价时, [截断导数的几何证明](../upstream/PoolProbe/VelocitySeparation.lean)保证非零误差要么有至少 1/8 的正时间滞后, 要么离评价点的空间距离至少为 1/8. [远场核估计](../upstream/PoolProbe/HeatOffDiagonal.lean)在这两种情况下给出统一全阶核界. [截断误差的实际 L¹ 界](../upstream/PoolProbe/VelocityRimL1.lean)使用固定柱测度、截断导数有界及二次应力小量. [合成](../upstream/PoolProbe/VelocityRemainder.lean)在闭 1/2 柱上逐点得到 `‖u-v‖≤C E`.

## 速度一步估计

[三指数插值](../DoubleExp/Smallness/ThreeInterpolation.lean)将 `|v|=|v|^(1/11)|v|^(10/11)` 在 `L³` 中按 Hölder 指数 `33/2, 11/3` 分配, 得到原 `L^(3/2)` 与 `L^(10/3)` 范数的 `1/11, 10/11` 次幂组合. [速度桥接](../DoubleExp/Smallness/VelocityBridge.lean)把主项的 `C E²` 界与主项在 1/2 柱的 `C E` 界插值为 `C E^(12/11)`. 余项用柱体积 `r⁵` 的 `1/3` 次幂, 再乘定义中的 `r^(-2/3)`, 正好得到 `C r E`. [联合结果](../upstream/PoolProbe/VelocityDecay.lean)以实际欧氏范数证明对所有 `0<r≤1/2`, `U(r)≤C(r E+r^(-2/3) E^(12/11))`, 并接入上面的两阶尺度衰减.

## 第二热表示与点态速度

[完整通量](../upstream/PoolProbe/CenterFlux.lean)恢复整个中心化压力. 在第 k 个抛物壳, [空间反射](../upstream/PoolProbe/CenterShell.lean)保持体积、时间和壳, 而热核导数变号. 截断在空间上是偶函数, 所以[逐壳重选压力均值](../upstream/PoolProbe/CenterCancellation.lean)在最外壳也成立. [应力的积分界](../upstream/PoolProbe/CenterBudget.lean)为 `C E rₖ^(9/2)`, 与 `C rₖ⁻⁴` 核界相乘得到 `C E (√θ)^k`. [可数求和](../upstream/PoolProbe/CenterSeries.lean)使用原卷积的绝对可积性及开柱精确分割. 加上[截断误差](../upstream/PoolProbe/CenterRim.lean), 再移心、缩放, 得到[任意原开柱半径减半后的速度估计](../upstream/PoolProbe/CenterVelocity.lean).

## 涡量的三次提升

[输运和散度形式](../upstream/PoolProbe/OmegaEquation.lean)只在开柱内使用方程. 用[嵌套截断](../upstream/PoolProbe/NestedCut.lean)作[通量热表示](../upstream/PoolProbe/OmegaRepresentation.lean). [核的 6/5 次幂](../upstream/PoolProbe/HeatGain.lean)用空间 L¹ 界乘上高斯上界的 1/5 次幂控制, 得到时间指数 −3/10 和 −9/10. [源项](../upstream/PoolProbe/OmegaSource.lean)只需要速度有界; 在每层柱上用 [Young 不等式](../upstream/PoolProbe/OmegaGain.lean)提升涡量. [最终合成](../upstream/PoolProbe/OmegaBound.lean)从局部耗散给出的 L² 界起步, 半径依次为 16/32、15/32、14/32、13/32, 指数依次为 2、3、6、∞. 开集内的连续性把本质上界变成逐点上界, 特别在 3/8 柱内成立.

## 联合梯度与原声明

这里对原稿的梯度步骤采用另一条推导. 不把热核的二阶导数直接移到空间截断上. 在归一化时间 `0<s<η²` 对空间紧支撑函数 f 使用 `s f` 的[零初值表示](../upstream/PoolProbe/ShortHeat.lean), 其源项为 `f+s Df`. [乘空间截断](../upstream/PoolProbe/ShortInterior.lean)后保留一阶混合误差. 记函数值、各偏导与热算子上界分别为 V、G、F, 在 `0<ℓ≤1` 的[原尺度](../upstream/PoolProbe/ShortScale.lean)得到

$$
|\partial_i f(x,t)|\le H\left(\frac{V}{\eta\ell}+\eta(G+F)\right),\qquad 0<\eta\le 1.
$$

设 `Z=|∇u|+|∇ω|`. 对速度[冻结目标时刻](../upstream/PoolProbe/FrozenVelocity.lean), 用 `−Δu=curl ω` 代替含压力的输运项. 对涡量直接使用输运方程. 当 `Z≤G` 在 R 柱内成立, 两者热源上界可共用 `(D+2)G`, 其中 D 是已证速度和涡量线性界的常数且 `E≤1`. 取 `ℓ=R−r`, [一次选定足够小的 η](../upstream/PoolProbe/GradientPair.lean), 得到 `Z≤KE/(R−r)+G/4` 在 r 柱内成立.

设 `a=3/8`, 取 `R=(a+r)/2`. 若所有 `1/4≤r<a` 上 `(a−r)Z≤M`, 下一轮可用 `2KE+M/2` 代替 M. [迭代](../upstream/PoolProbe/GradientAbsorb.lean)中只对辅助光滑场取一个不必统一的临时上界, 系数 `2^(−n)` 趋于零. 故在 1/4 柱内 `Z≤32KE`. 不对原解假设边界值或统一高阶范数, 也不除以 E.

[最后一步](../upstream/PoolProbe/Smallness.lean)先在光滑辅助场取顶点, 再用上述精确等价恢复全部开柱及有条件顶面. `DoubleExp.Pool.local_smallness : DoubleExp.LocalSmallness` 已按冻结类型及[四项展开式](../upstream/Audit.lean)分别核验.
