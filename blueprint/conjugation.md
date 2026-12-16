# 引理 4.1 | 共轭恒等式的 Lean 证明

对应英文稿 384–424 行. [声明](../DoubleExp/Conjugation.lean#L78-L94)在 M1 冻结, [证明](../DoubleExp/Weights/Identity.lean#L79-L90)直接给出 `DoubleExp.conjugation_identity : DoubleExp.ConjugationIdentity`. 该定理不需要任何其他论文编号结论作为参数. 不依赖 ESS、CKN 或 PaperLib. 无界横截面的积分不等式另见下文.

## 精确范围

- 空间固定为三维, 值域是任意有限维实欧氏空间. 主体证明实际上针对实内积空间, 最后才取论文类型.
- 时间域是任意非退化实区间, 端点若包含在内, 所有时间导数均从区间内取. 速度测试场在空间有一个固定紧支撑, 不要求时间紧支撑或在两个时间端点为零.
- 相位的常数、一次与二次系数只需在同一时间区间上光滑. 允许非对角交叉项, 也不要求输入系数矩阵对称.
- 目标同时要求能量积分表示、带两个半平方项的真导数、共轭变量和原变量下的两种交换子表达. 交换子定义是 `D (A f) - A (D f)`, 不以要证明的公式定义它.

## 证明路径

| 部分 | 证明与复核要点 |
| --- | --- |
| [区间与正则性](../DoubleExp/Weights/Regular.lean) | 从序连通和非退化推出内部非空、导数唯一及内点逼近. 将闭时间面的混导交换推广到任意端点约定. |
| [空间二次权](../DoubleExp/Weights/Quadratic.lean) | 每个时刻的一阶空间导数是仿射函数. 二阶导数只依赖时间, 三阶空间导数为零. |
| [点态共轭](../DoubleExp/Weights/Pointwise.lean) | 对任意光滑相位直接证明 `Df − A_g f = exp(g/2) ℒV`. 尚不需要二次性. |
| [共同支撑](../DoubleExp/Weights/Test.lean) | 支撑性质在求导和乘任意光滑权后保留, 因而每一时刻的空间配对可积. |
| [端点求导](../DoubleExp/Weights/Time.lean) | 在 J 中取相对邻域闭窗. 空间紧集乘闭窗上导数有界, 用均值定理控制穿孔相对邻域的差商, 再用支配收敛. 这一步不能直接假设端点有完整实邻域. |
| [伴随关系](../DoubleExp/Weights/Pairing.lean)、[演化](../DoubleExp/Weights/Evolution.lean) | 只在空间分部积分, 证明 A 对称及 D 的漂移部分反对称. 用极化保留正负两个半平方项, 不提前丢弃正项. |
| [算子运算](../DoubleExp/Weights/Operators.lean)、[真实交换子](../DoubleExp/Weights/Commutator.lean) | 先证明微分与有限和、拉普拉斯交换, 再展开 `D(Af)−A(Df)`. 利用二次权消掉空间三阶导数项. |
| [混合项修正](../DoubleExp/Weights/Correction.lean)、[二次型收缩](../DoubleExp/Weights/Forms.lean) | 在空间积分中消去混合项, 不能逐点删项. 对角收缩给出能量表示, 与两倍 Hessian 收缩给出第二种交换子表示的中间式. |
| [势项](../DoubleExp/Weights/Potential.lean)、[组装](../DoubleExp/Weights/Identity.lean) | 显式消去时间混导, 证明修正后恰为 `ℒF_g / 2`. 对实际二阶算子积分分部得到第一式, 再代入收缩公式得第二式. |

核心复用公式如下. 记空间配对为 `(·,·)`, `f=exp(g/2)V`. 在任意固定时刻, 每一对 i,j 满足

$$
(\partial_i f,\partial_j f)
= (e^{g/2}\partial_i V,e^{g/2}\partial_j V)
-\int\left(\frac12 g_{ij}+\frac14 g_i g_j\right)|f|^2.
$$

该式以 [pairing_derivatives](../DoubleExp/Weights/Correction.lean#L113-L135) 为准. 用同一个等式分别处理能量和交换子, 可以直接核对两处混合项的符号与系数.

## 引理之后: 从紧支撑到无界横截面

- [一阶密度](../DoubleExp/Weights/Density.lean)区分 `first` (使用 f) 与 `second` (使用 V). 两个能量密度的空间积分相同, 不声称逐点相等. [时间积分](../DoubleExp/Weights/Integrated.lean)对任意非负 C¹ 乘子先丢弃非负平方项, 两个端点均保留; 目前 `integrated_compact` 仍要求空间统一紧支撑.
- [扩张球截断](../DoubleExp/Weights/Exhaustion.lean)用三维 χ(y/(n+1)) 代替稿件的纯横向截断. 在纵向已截断的应用里, 它也在每个固定点的邻域最终恒为 1. 额外的纵向交叉项由原本就需要的全空间梯度控制. 不加边界条件.
- [误差估计](../DoubleExp/Weights/Error.lean)证明 `‖ℒ(χₙV)−χₙℒV‖² ≤ C(n+1)⁻² W[V]`. 只要时空能量有限, 该误差的时空平方积分就趋于 0. 去截断证明直接使用此点态界, 不要求二阶空间导数或时间导数分别可积.
- [局部一致性](../DoubleExp/Weights/Stable.lean)、[支配规则](../DoubleExp/Weights/Majorant.lean)和[两种密度控制](../DoubleExp/Weights/Control.lean)证明: 对纵向局部化后的 V, 任意固定点的密度最终不变, 绝对值受 `C(W[V]+‖ℒV‖²)` 支配. 仅在此支配函数非零处才要求权的系数有界.
- [取极限](../DoubleExp/Weights/Limit.lean)先在每个给定时刻对空间积分取极限, 包括两个端点; 再用切片积分的统一界处理时间积分. 证明同时给出极限积分的可积性. 两个模式使用相同的论证, 不把两个一阶密度误作逐点相等.
- [轴向系数](../DoubleExp/Weights/Axial.lean)利用横向平移不变性将系数控制限制在紧线段与时间窗上. [纵向局部化](../DoubleExp/Weights/Localization.lean)只需原场在开空间域内光滑. 对乘子 ψ, 若其值、梯度范数及拉普拉斯绝对值均不超过 K, 且 `‖ℒw‖ ≤ L(‖w‖+‖∇w‖)`, 则 `W[ψw]+‖ℒ(ψw)‖² ≤ (3K²+2K²(L+2)²)W[w]`. 乘子在域外每点的邻域为零, 不假设原场在侧面有迹.
- [截面条件版](../DoubleExp/Weights/Sections.lean)用 Tonelli 将横截面上界 M 变成每个时间切片的总量上界 `M(r−l)` (l < r). `integrated_axial` 已把中间的系数有界、空间可积、时间一致控制等全部化为轴向二次权、光滑局部化乘子、原场在开条带内的反热界和有限截面上界. 此处 M 是截面积分的上界本身, 可分别代入引理 4.2 的 M² 或命题 4.3 的 128.

## 验收

在仓库根执行 `python scripts/check.py --pool`。除冻结声明及构建检查外，脚本还使用[节点清单](nodes.json)中的名字生成 `example : ConjugationIdentity := conjugation_identity`，并检查[具名审计](../Audit.lean)中实际证明的公理闭包。时间导数和空间分部积分属于本引理；[横向去截断](../DoubleExp/Weights/Sections.lean)单独证明。
