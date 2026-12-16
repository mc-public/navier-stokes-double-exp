# 定理 1.2 | 双对数上极限和延拓

对应英文稿 748–761 行. [条件性定理](../DoubleExp/Growth/Theorem.lean)的输入分别是 `Regularity → Continuation → Blowup` 和 `StoppingPoint → BackwardConcentration → RegularEpoch → Continuation → Blowup`. 结论与[冻结定义](../DoubleExp/Targets.lean#L35-L45)相同. 没有假定存在爆破解, 没有用双侧极限代替从左趋近.

## 精确界的用途

1. [临界上极限](../DoubleExp/Growth/Limit.lean). 若其小于 1, 取严格介于它和 1 之间的实数 c. 对所有充分接近 T 的 t<T, 有 `‖u(t)‖₃≤A(t)=cΛ(t)^(1/Q₀)`. Λ 在 T 左侧单调并趋向无穷. 该推理不将正的上极限误读为最终逐时下界.
2. [指数余量](../DoubleExp/Growth/Margin.lean). 精确式内层有 `A(t)^Q₀=c^Q₀Λ(t)`. 因 `A³log A≤A^Q₀` (A≥2), 只需吸收一次多项式. 对 `l=Λ(t)` 充分大, 有 `4P₀ l≤exp((1−c^Q₀)l)`. 所以精确界不超过 `2√2 exp(H(t)/4)`, 这里 `H=exp Λ=log(e^e+T/(T−t))`. 只用含未定常数 C 的粗双指数估计无法得到这个推论.
3. [次临界幂](../DoubleExp/Growth/Limit.lean). 若临界上极限至少为 1, 则临界商大于 1/2 的时刻在任意左邻域内都存在. 对任意有限阈值 B 和 γ<1/Q₀, 有 `Λ^(1/Q₀−γ)≥2B` 最终成立, 所以次临界商频繁超过 B. 结论为扩展非负实数中的无穷上极限, 非逐时发散.

## 与原稿等价的末段论证

原稿先使用早期紧时间段的定性范数上界. 此处改为两次平移起点, 避免给证明额外增加一个尚未核验的紧时间段嵌入引理.

- [第一次平移](../DoubleExp/Growth/Tail.lean). 固定 a∈(0,T), 使临界商上界在 [a,T) 全部成立. 对足够晚的 t, 在 `[a,t]` 使用平移后的定理 1.1. 因 `t−a≥(T−a)/2`, 得 `‖u(t)‖∞≤K exp(H(t)/4)`.
- [第二次平移与积分](../DoubleExp/Growth/Integral.lean). 固定更晚的 b∈(0,T), 使上式在 [b,T) 成立. 在 `[0,T−b)` 上, 平移后速度无穷范数的平方由 `K²(√(e^e)+√T(T−b−s)^(−1/2))` 支配. 右边可积, 左边的非负积分因此有限. 只对这个平移后的经典解使用显式给定的 `Continuation`。
- [闭条带局部性](../DoubleExp/Growth/Overlap.lean)和[拼接](../DoubleExp/Growth/Splice.lean). 平移回来后, 新旧速度、压力在 `[b,T)` 上逐点相同. 任一跨越 T 的闭子区间, 可用两个具有真正重叠的闭子区间覆盖. 先证明全域光滑, 再限制各阶混导并合并每一阶的时间本质界. 方程用区间内导数的相容性逐点转移. 因此得到的是原始 `ExtendsPast`, 与不可延拓假定矛盾.

[联合工程](../upstream/PoolProbe/Regularity.lean)已直接证明第 3 节选择引理和定理 1.1。定理 1.2 最终验收的类型为 `Continuation → Blowup`。延拓准则本身不在工程范围内；上述积分与拼接仍是条件推导的一部分。
