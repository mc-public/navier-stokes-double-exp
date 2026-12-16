# 引理 3.3 | 全空间共同正则时段

对应原稿 348–378 行和[冻结的 Epoch.Valid](../DoubleExp/Selection.lean#L76-L96). [主库归约](../DoubleExp/Epoch/Theorem.lean)需要三个输入: 引理 2.1、压力 9/4 范数界和 `SixBudget`. [联合证明层](../upstream/PoolProbe/Pressure.lean)已证明压力界. `SixBudget` 要求对所有归一化经典解, 只用临界上界 A≥2 就有

$$
\int_{-2}^{0}\|u(t)\|_6^2\,dt\le C A^4.
$$

此估计不是从定性的全阶可积性自动得到的. [统一积分证明](heat.md)给出了不依赖初始全空间动能的常数. [主库](../DoubleExp/Heat/Budget.lean)已有 `six_budget : GoodTime.SixBudget`, [联合工程](../upstream/PoolProbe/Closure.lean)还提供无条件的 `GoodTime.DensityBudget`.

## 已验证推导

1. [空间范数](../DoubleExp/Epoch/Density.lean). 以 3、3 两个指数估计 `|u|·|u|²`, 得 `‖u‖_(9/2)³≤‖u‖₃‖u‖₆²`. 将压力 9/4 范数估计提升至 3/2 次幂后使用同一个速度上界, 从而 `∫‖f(t)‖_(3/2) dt≤K A⁵`.
2. [选窗](../DoubleExp/Epoch/Window.lean). 在 `[−1/4,−1/8]` 中放入 `⌊1/(16r²)⌋+1` 个长度为 r² 的开区间. 总量上界推出其中一个的积分至多为 `16 K A⁵ r²`. 选择 b 时根本未引入球心, 所以不产生空间覆盖损失.
3. [所有空间中心](../DoubleExp/Epoch/Common.lean). 固定 b 后对任意 y 应用空间 Hölder, 球体积的 1/3 次方为 `r |B₁|^(1/3)`. 取 `r=c/A⁵` 和与解无关的小常数 c, 得 `F(r;b,y)≤ε*` 对所有 y 同时成立.
4. [闭内窗](../DoubleExp/Epoch/Closed.lean). 引理 2.1 的开柱在下端 `b−r²/16` 不取等号. 利用原闭时段内速度、梯度、涡量及涡量梯度的连续性, 通过闭包恢复 `[b−r²/16,b]` 的两个端点, 没有缩短窗口.
5. [返回原尺度](../DoubleExp/Epoch/Physical.lean). 取时间单位 `2h₀`, 空间单位 `√(2h₀)`, 则物理半径平方为 `2c²/A¹⁵`. 恢复的时段完全落在同一停止点的偏移区间内, 长度恰为 `c²/(8A¹⁵)`. 在逆变换下得到速度、梯度加涡量、涡量梯度的上界幂次 `15/2`, `15`, `45/2`. 常数均在选解之前固定.

[主库审计](../Audit.lean)把积分结果展开为原始 `ClassicalOn` 和 `CriticalBound` 下的界。[联合审计](../upstream/Audit.lean)保留了早期的条件推导，并单独核验 `Proved.epoch : RegularEpoch`、`Proved.regularity : Regularity` 和 `Proved.blowup_of_continuation : Continuation → Blowup`。只有最后一项依赖外部准则。
