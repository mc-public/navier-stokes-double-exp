# 引理 3.3 | 高斯平均和同初值比较场

对应原稿 357–372 行. 目标是 [SixBudget](../DoubleExp/Epoch/Density.lean#L26-L28), 不是用定性的全阶 L² 有界性换取依赖初始动能的常数.

## 精确高斯平均

[归一化权](../DoubleExp/Heat/Weights.lean)从 `G(y)=exp(−|y|²/4)` 开始, 其质量为 `(4π)^(3/2)`. 对概率密度 w, 定义 `Tᵣ f(x)=∫w(y) f(x+ry)dy`. [平移平均](../DoubleExp/Heat/Average.lean)用概率测度上的范数比较和 Tonelli 证明每个正整数指数的收缩. 对任意满足 `|k|≤Cw` 的连续带符号核, 相应算子范数最多为 C.

若 w 有统一上界, [尺度估计](../DoubleExp/Heat/Smoothing.lean)用三次矩和仿射换元证明 `r³|Tᵣ f(x)|³≤C‖f‖₃³`, 再乘以三次方并对 x 积分. [完整高斯](../DoubleExp/Heat/Orbit.lean)取 `r=√s`, 得 `‖Tᵣ f‖₃≤‖f‖₃` 和 `‖Tᵣ f‖₆≤C A s^(−1/4)`; 同时验证每个中心的 Bochner 积分可积, 不依赖不可积时积分为零的约定.

## 避免对未截断热流作形式微分

1. [时间变换](../DoubleExp/Heat/Clock.lean)取 `t=−2+r²`, `0≤r≤√2`. 非负积分的 Jacobian 是 `2r`, 不在起点求逆导数. `2r‖Tᵣ f‖₆²` 至多为常数倍 A², 连 r=0 也成立.
2. 用 `χₙ(y)=χ(y/(n+1))` 截断平移变量而不截断初始速度 f. 设 `mₙ=∫χₙG`, `wₙ=χₙG/mₙ`. 质量下界由固定单位球给出. [参数求导](../DoubleExp/Heat/Differentiate.lean)和[无散性](../DoubleExp/Heat/Spatial.lean)保证 `aₙ(x,r)=∫wₙ(y)f(x+ry)dy` 光滑, 逐点有 `aₙ(x,0)=f(x)`, 且无散初值仍无散.
3. [高斯分部积分](../DoubleExp/Heat/Equation.lean)给出 `∂ᵣaₙ=2rΔaₙ+eₙ`. 这是近似热方程, 不是精确热方程. 误差是三个以 `2G ∂ᵢχₙ/mₙ` 为核的导数平均. [核界](../DoubleExp/Heat/Rim.lean)和[统一误差](../DoubleExp/Heat/Defect.lean)证明对任意 ε>0, 可选一个 n 使每个 r 都满足 `‖eₙ(r)‖₂≤ε`.
4. [比较场构造](../DoubleExp/Heat/Profile.lean)从冻结的原始解类给出定性常数 M>0, 控制速度和压力的 L² 范数, 再选一个 n 使 ε=1/M. 这个 n 允许依赖具体解, 但高斯平均的 L³ 和加权 L⁶ 常数统一. 只需要一个这样的 n, 无须把近似方程当成精确方程, 也无须假设无限域导数可以直接移入积分.

## 扰动能量和定性常数的消除

记 `U(x,r)=u(x,−2+r²)`, `a=aₙ`, `v=U−a`. [扰动方程](../DoubleExp/Heat/Perturb.lean)从原解的方程得到, 且 U 和 v 无散. 关键的输运重写为

$$
2v\cdot (U\cdot\nabla)U=U\cdot\nabla(|U|^2-|a|^2)-2a\cdot (U\cdot\nabla)v.
$$

[空间积分](../DoubleExp/Heat/Balance.lean)只对紧支撑测试函数使用分部积分. 对半径 R 的截断 φ, 令 `E_R=∫φ|v|²`, `L_R=∫φ|∇v|²`. 已验证

$$
E_R'+2r L_R=2r\,(B_R+N_R)-2\int\phi v\cdot e_n,
$$

其中 `B_R` 收集测试函数的一阶与二阶导数项, `N_R=∫φ(2a·(U·∇)v−|∇v|²)`. 另一份耗散已在左侧. 这里区分了两个无关的截断: n 是平移核的截断指数, R 是物理能量测试半径.

1. [误差和内部项](../DoubleExp/Heat/Interior.lean). 误差配对绝对值至多 `2M·(1/M)=2`. [非线性吸收](../DoubleExp/Heat/Products.lean)用 `2a·(U·∇)v−|∇v|²≤9|U|²|a|²`. 由 3 和 6 的 Hölder 配对以及高斯平滑界, `2r N_R≤18 C₀ A⁴`, 其中 `C₀=Heat.ceiling` 固定.
2. [边界项](../DoubleExp/Heat/Boundary.lean). 当 `R≥1` 时, `B_R≤K(8M²+2A³)/R`, 所以对所有充分大的 R, 每个 r 都有 `B_R≤1`. 门槛可以依赖 M, 估计常数不能依赖 M.
3. [闭区间积分](../DoubleExp/Heat/Dissipation.lean). 由 `E_R(0)=0` 和 `E_R(√2)≥0` 得 `∫2r L_R dr≤√2(8+18C₀)A⁴`. [去截断](../DoubleExp/Heat/Exhaust.lean)先在空间再在时间应用 Fatou, 不假设截断单调, 也不预设极限耗散可积.
4. [最终估计](../DoubleExp/Heat/Budget.lean). 对 v 应用齐次 Sobolev, 对 a 使用加权 L⁶ 界. 若 S 为 Sobolev 常数, 则 `C=4(S²√2(8+18C₀)+2C₀√2)` 可用. 代回原物理时间后得到 `six_budget : GoodTime.SixBudget`, 不再含 M、n、R 或未证的分析输入.
