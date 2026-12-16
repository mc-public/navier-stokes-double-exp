# 定理 1.1｜原稿与 Lean 证明的语义核对

**结论：在[定理 1.1](../README.md)规定的经典解类下，未发现假设增强、结论削弱或常数依赖改变。** 原始对照使用中文稿第 57–79 行和英文稿第 48–70 行。此处提供可独立检验的两份 Lean 表述，不附研究稿。

## 命题

在整个三维欧氏空间考虑无外力、黏性为 1 的不可压 Navier–Stokes 方程

$$
\partial_t u_i-\sum_{j=1}^3\partial_j^2u_i
+\sum_{j=1}^3\partial_j(u_i u_j)+\partial_i p=0,
\qquad \sum_{j=1}^3\partial_j u_j=0.
$$

经典解指在任意紧时间子区间上光滑，速度和压力以及它们各阶时空导数均属于 $L_t^\infty L_x^2$，包含的端点取单侧导数。令

$$
D_0=2^{52},\quad F_0=2D_0+175,\quad P_0=F_0+5,\quad Q_0=2F_0+7.
$$

存在绝对常数 $A_0,C\ge 2$，对任意 $T>0$、$A\ge2$ 和 $[0,T]$ 上满足 $\sup_{0\le t\le T}\|u(t)\|_{L^3(\mathbb R^3)}\le A$ 的经典解，均有

$$
\sqrt T\,\|u(T)\|_{L^\infty(\mathbb R^3)}\le \exp\!\big(\exp(C A^{Q_0})\big).
$$

若 $A\ge A_0$，同一左端还满足

$$
\sqrt T\,\|u(T)\|_{L^\infty(\mathbb R^3)}\le
2\sqrt2\,\exp\!\big(P_0 A^3\log A\,\exp(A^{Q_0})\big).
$$

## 怎样排除“证明了另一条命题”

原工程的[冻结声明](../DoubleExp/Targets.lean#L18-L33)和[直接证明](../upstream/PoolProbe/Regularity.lean#L15-L27)之外，本次另写了[独立命题](../upstream/Verify11.lean#L22-L78)。它不调用工程中的 `ClassicalOn`、`SmoothL2`、`SolvesOn`、`CriticalBound`、`sliceNorm`、`preciseBound` 等定义。先在不导入联合工程的环境分别证明各组成部分的双向等价；再导入已证定理，取得独立版本的证明。等价性证明在两个方向上都传递同一对 $A_0,C$，而不是仅凭两边各自为真得到等价。

| 检查对象 | 方法与结果 |
|---|---|
| 空间、长度、体积 | [欧氏长度及坐标推前测度](../upstream/Verify11.lean#L90-L96)：速度长度的平方是三个分量平方和，空间体积在坐标映射下为三份实 Lebesgue 测度的乘积。没有使用三分量最大值范数。 |
| 方程 | [独立逐分量方程](../upstream/Verify11.lean#L36-L44)用直线偏导和确实存在的时间导数。[等价证明](../upstream/Verify11.lean#L263-L301)核对正负号、通量和拉普拉斯；[输运检查](../upstream/Verify11.lean#L443-L452)又从无散条件得到通常的对流项。 |
| 解类 | [闭区间等价](../upstream/Verify11.lean#L303-L322)：因 $T>0$，整个 $[0,T]$ 本身在紧子区间量词内；反向则证明所有非退化子区间的限制相容。光滑是每个有限阶都连续可微，不是解析性。 |
| 混合导数 | [逐次求导](../upstream/Verify11.lean#L184-L220)按三个空间方向和时间方向的任意有序串定义，证明它就是相应多重导数在这些方向的取值。零阶包括场本身。 |
| 导数阵列的范数 | [阵列与算子范数](../upstream/Verify11.lean#L120-L181)并不相等。记 $N=4^n$，$S$ 为第 $n$ 阶所有坐标项的欧氏平方和，$L$ 为该阶导数。已证 $S\le N\|L\|_{\rm op}^2$ 及 $\|L\|_{\rm op}^2\le N^2S$。再[积分并取时间本质界](../upstream/Verify11.lean#L222-L252)，得到相同的有限性条件。常数只用于每阶解类的定性有限性，不乘入临界范数或主结论。 |
| 时间端点与压力 | [端点、区间外不变性及压力唯一性](../upstream/Verify11.lean#L402-L441)：零时右导数、末时左导数，内部是普通导数。区间外任意赋值不改变解类。同一速度对应的两份合格压力在闭区间上逐点相同。 |
| 临界假设 | [时间上确界与三次积分](../upstream/Verify11.lean#L324-L341)：等价于 $\sup_{0\le t\le T}\int_{\mathbb R^3}\lVert u(x,t)\rVert^3\,dx\le A^3$。不是时间平均、时间本质上确界或弱 $L^3$。 |
| 末时结论 | [逐点等价](../upstream/Verify11.lean#L343-L378)：由空间连续性和开球正测度，末时本质上界等价于对所有 $x$ 的实数不等式。没有用可能把无穷映为零的实数转换处理末时范数。 |
| 量词、常数和指数 | [数值核对](../upstream/Verify11.lean#L95-L96)得到 $P_0=9007199254741172$、$Q_0=18014398509482341$。独立版本使用这些整数而不是工程别名。大参数界中的内指数为 $A^{Q_0}$，系数为 1；$\log$ 为自然对数。 |

## 复验

在工程根目录依次运行：

```sh
python scripts/check.py --pool
python scripts/verify11.py
```

第一条核对冻结声明、两个工程的构建和公理。第二条执行[隔离验证](../scripts/verify11.py)：先仅用主库导入证明 `Verify11.exact_statement : DoubleExp.Regularity ↔ Verify11.statement`，再运行完整审计，检查 `Verify11.verified : Verify11.statement` 及各项辅助结论的公理。允许的公理仅为 `propext`、`Classical.choice`、`Quot.sound`。

**边界：** 自然语言到独立重述的对应由逐项数学阅读判断，Lean 检查的是两个形式表述之间的等价与证明。零解见证排除了假设在逻辑上完全不可满足，但不用于论证非零解的存在。结论是对已在闭区间存在、且临界范数有界的经典解的定量估计，不是任意初值的全局存在性，也不包含新颖性或优先权判断。
