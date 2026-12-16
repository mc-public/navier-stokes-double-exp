# 引理 5.1 | 给定好时段上的目标球下界

对应英文稿 581–616 行. [冻结声明](../DoubleExp/Assembly.lean#L23-L29)量化了给定的停止点 P 和满足全空间估计的时段 I. 因此从该时段推出下界时只需 3.2, 不用先证明时段存在. [条件性证明](../DoubleExp/Lower/Theorem.lean)的完整类型为:

```lean
DoubleExp.target_ball_of_concentration :
  DoubleExp.BackwardConcentration → DoubleExp.TargetBallLower
DoubleExp.terminal_of_selection :
  DoubleExp.BackwardConcentration → DoubleExp.RegularEpoch → DoubleExp.TerminalEnstrophy
```

## 归约路径

1. [几何](../DoubleExp/Lower/Geometry.lean). 取 τ=1/A¹⁷, ρ=√τ, d=distanceScale A, q=A¹⁷d², K=512, σ=2⁻³², r=K√q. 若 cA≥200, 则 100τ≤|I|/2. 任取 t₀∈I⁺, 全部 t₀−τs (0≤s≤100) 都落在同一 I 内. 偏移量落入种子所需闭区间. ρ√q=d, 种子球在半径 2d 的同心大球中, 这里的大球中心是目标球中心而非停止点.
2. [反时剖面](../DoubleExp/Lower/Profile.lean). 由原始方程及涡量演化推导径向输入. 系数为 C/A 和 C/A², 在 1000C≤A 时满足高斯阈值. 取 M=2CA¹⁵. 只用全空间时段估计, 不要求半径 Kd 的大球位于正则条带内.
3. [种子项](../DoubleExp/Lower/Seed.lean). 只作空间换元. 在 [1,2] 的每一时刻, 用同一停止点的 Seeded 性质和高斯下界 exp(−q). 乘 ρ³ 后的高斯主项至少 `exp(−q)/A¹²⁰`.
4. [初始迹](../DoubleExp/Lower/Trace.lean). 严格使用输入目标球 D, 球内由 1 控制高斯权, 球外及球面上使用 `exp(−q/(16σ))`. 大球体积换算为 `(Kd)³ vol(B(0,1))`. 这里不借用未知的目标球质量有限性.
5. [数值与误差](../DoubleExp/Lower/Errors.lean). 记 `λ=K² log(e/σ)`, 由 `log 2≤1` 得 `K²/800>100`、`1/(16σ)>λ+10`. 误差合计至多 `D A³⁰ d³ exp(−10q)`, 其中 D 只依赖全空间界常数和高斯绝对常数 G. 用 `2D≤A`, `A¹⁵⁰≤d≤q` 吸收全部多项式因子, 误差至多主项一半.
6. [逐时下界和后半窗积分](../DoubleExp/Lower/Compare.lean). 仅消去有限的非负误差, 得原目标球每个 t₀ 上的下界, 再用 `|I⁺|≥c/(2A¹⁵)` 积分. [最终常数](../DoubleExp/Lower/Theorem.lean)可取 C₁=λ+3. 明确选取阈值, 包括 `4G/c≤A`, 足以吸收剩余的 `A¹³⁵` 因子.

联合构建用 `Proved.concentration` 和 `Proved.epoch` 给出上述输入，得到[引理 5.1 和 5.2 的直接证明](../upstream/PoolProbe/Regularity.lean#L21-L23)。
