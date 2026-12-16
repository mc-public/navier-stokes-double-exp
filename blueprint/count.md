# 定理 1.1 | 同一末时的尺度计数

英文稿 728–746 行的推导已经形式化为 [SlabMass → Regularity](../DoubleExp/Scale/Theorem.lean). [与第二阶段合成](../DoubleExp/Scale/Selection.lean)得到 3.1、3.2、3.3 → 1.1. 这里没有把未证命题 1.3 或第 3 节的选择结论当作公理.

## 实际解的缩放

- [积分与零测集](../DoubleExp/Scale/Volume.lean). 时空映射为 `(y,s) ↦ (x+r y,T+r²s)`, r>0. 时间映射逆像保持零测, 空间平移保持体积, 空间膨胀产生因子 r³. 速度的立方因子恰好抵消, 得强 L³ 范数不变. 空间 L² 保留一个有限因子, 只用于定性控制.
- [全阶混导](../DoubleExp/Scale/Jets.lean). 对每个闭子区间 `[a,b]`, 先伸缩到 `[r²a,r²b]`, 再平移到 `[T+r²a,T+r²b]`. n 阶时空导数与线性伸缩映射的 n 个副本复合. 它的范数由原导数范数乘 `|k| ‖dilation r‖ⁿ` 控制, 其中速度取 k=r, 压力取 k=r². 这也覆盖 n=0. 在每个阶次单独转移时间上几乎处处一致的空间 L² 界.
- [原方程](../DoubleExp/Scale/Equation.lean). 散度带 r², 速度时间导数、黏性项、张量散度和压力梯度均带 r³. 不把闭区间端点导数当作延拓后的双侧导数. 结论为冻结的 `ClassicalOn`, 不仅是光滑解方程.
- [单尺度质量](../DoubleExp/Scale/Theorem.lean). `rM≥2`, `2r²≤T` 保证可以在归一化的 `[−2,0]` 应用 1.3. 末时条带的仿射原像严格为 `1<y₁<A^P₀`, 从而每个物理条带 `r<x₁−x₀,₁<A^P₀r` 具有同一个质量下界.

## 精确界

[不交积分](../DoubleExp/Count/Slabs.lean)只量化单个空间函数, 因而不同尺度不可能使用不同的末时时刻. 当 `M√T>2√2`, [尺度计数](../DoubleExp/Count/Precise.lean)选取 `rⱼ=(2/M)(A^P₀)^j` 及

$$
N=1+\left\lfloor\frac{\log(M\sqrt{T}/(2\sqrt{2}))}{P_0\log A}\right\rfloor.
$$

对所有 `0≤j<N` 均验证两端的不严格尺度约束, 包括末个半径恰为 `√(T/2)` 的情形. 开条带没有重叠, 因而 `N exp(−A^Q₀)≤A³`. 反解再取空间本质上界得到

$$
\sqrt T\,\|u(T)\|_\infty\le 2\sqrt{2}\exp\!\big(P_0 A^3\log A\,\exp(A^{Q_0})\big).
$$

[统一粗界](../DoubleExp/Count/Norm.lean)使用 `max(A₀,A)` 和 `C=(P₀+4)A₀^Q₀`, 在 `2≤A<A₀` 时也成立. 精确式始终保留内层指数中的系数 1. [主审计](../Audit.lean)另用展开后的公式检查两个结论及全部量词.
