# 引理 3.1 | 坏点的计数与单向停止

原稿 258–298 行对应[冻结声明](../DoubleExp/Selection.lean#L40-L58). 已有的定理为

```lean
DoubleExp.stopping_of_pressure :
  DoubleExp.LocalSmallness → DoubleExp.PressureBound (3 / 2) → DoubleExp.StoppingPoint
```

它使用两个输入. 第一个是[引理 2.1](../upstream/PoolProbe/Smallness.lean). 第二个是[附录 A.3 的压力估计接口](../DoubleExp/Stopping/Total.lean), 要求存在与解和时段无关的 C>0, 对任意闭区间上的经典解, 几乎处处的时刻满足 `‖p(t)‖_(3/2)≤C‖u(t)‖₃²`. [联合证明层](../upstream/PoolProbe/Pressure.lean)已对每个实际时刻证明此界. 两项合成得到 [Proved.stopping](../upstream/PoolProbe/Regularity.lean), 无需待证前提. [主库审计](../Audit.lean)另行展开压力输入检查类型, [清单](../formalization.json)单列于 `analytic_reductions`.

## 局部量与计数

1. [同球逐时均值](../DoubleExp/Stopping/Mean.lean). 对球体积 V, Hölder 给出 `|∫p|≤V^(1−1/q)‖p‖q`. 常数函数的 Lᵠ 范数贡献 `V^(1/q)`, 恰好抵消均值中的 V. 由 Fubini 和 Tonelli 得到时空 Lᵠ 收缩, 适于所有 `1≤q<∞`. 取 q=3/2 后, 减均值至多损失因子 2. 可积性来自原解在包含所用柱的紧集上的连续性.
2. [柱密度](../DoubleExp/Stopping/Density.lean)和[顶面检验](../DoubleExp/Stopping/Small.lean). 对每个 r>0, `Y(r)≤F(r)^(1/3)+2F(r)^(2/3)`. 若 2.1 的常数为 δ,C, 取 `a=min(1,min(δ,1/C)/3)`, `ε*=a³`. 柱密度至多 ε* 时顶点满足 `scaledSize u r≤1`, 包括顶面与原解右端点重合的情形. 故坏点的单位柱质量严格大于 ε*, 不要求速度本身超界.
3. [总量](../DoubleExp/Stopping/Total.lean). 若压力估计的常数为 B, 则在时间段 [−2,0] 的总密度至多 `D A³`, 其中 `D=2(1+B^(3/2))`. [不交计数](../DoubleExp/Stopping/Packing.lean)用首坐标相差至少 4 保证空间球不交, 从而有限坏点族的大小至多 `N=⌈(D/ε*)A³⌉`.
4. [选择](../DoubleExp/Stopping/Choice.lean). 令 `C₀=D/ε*`, `A₀=max(4,C₀)`. 否定停止结论就能归纳构造 N+1 个分离坏点. 每步仅控制新的逆时间不超过 `(k+1)h₀`, 不要求它比旧时间更晚. 停止后得到整个闭条带的控制, 不限制横向坐标.
