# 三维 Navier–Stokes 方程的双重指数估计

简体中文 · [English](README.en.md) · [Lean 证明入口](upstream/PoolProbe/Regularity.lean) · [定理 1.1 语义核验](blueprint/theorem-1-1.md) · [证明导读](blueprint/README.md)

本库用 Lean 4 证明：若三维不可压 Navier–Stokes 经典解在整个时间区间上具有一致的空间 $L^3$ 上界，则末时速度的 $L^\infty$ 范数有双重指数上界。精确估计还给出一个推论：**若有限时间爆破发生，则沿某列趋近爆破时刻的时间，临界范数至少达到指定的双对数增长率。**

两个结论的证明范围不同。联合构建中，12 个编号结果有 **11 项直接证明、1 项条件推导**。

| 结果 | Lean 中已核验的类型 | 额外数学前提 |
|---|---|---|
| [定理 1.1：双重指数界](DoubleExp/Targets.lean#L18-L33) | `DoubleExp.Proved.regularity : DoubleExp.Regularity` | 无 |
| [定理 1.2：双对数爆破准则](DoubleExp/Targets.lean#L35-L45) | `DoubleExp.Proved.blowup_of_continuation : DoubleExp.Continuation → DoubleExp.Blowup` | 经典延拓准则 |

`Continuation` 是证明的显式参数，不是新增公理。定理 1.1 不依赖它。这里既不假设爆破解存在，也不证明任意初值都产生全局光滑解。

## 定理 1.1：从临界范数控制末时速度

在 $\mathbb R^3$ 上考虑无外力、黏性系数为 1 的方程

$$
\partial_t u-\Delta u+\operatorname{div}(u\otimes u)+\nabla p=0,
\qquad \operatorname{div}u=0.
$$

这里 $u$ 是速度，$p$ 是压力，$\lVert\cdot\rVert_q$ 表示空间 $L^q(\mathbb R^3)$ 范数。按[经典解定义](DoubleExp/Setting.lean#L44-L73)，在时间定义域的每个紧子区间上，$u,p$ 光滑，且它们自身和各阶时空混合导数均属于 $L^\infty_tL^2_x$。包含的时间端点取单侧导数。只要求这些范数有限，其大小不进入下述绝对常数。所有对数均为自然对数。

固定整数

$$
D_0=2^{52},\qquad F_0=2D_0+175,\qquad P_0=F_0+5,\qquad Q_0=2F_0+7.
$$

存在绝对常数 $A_0,C\ge 2$，对任意 $T>0$、$A\ge 2$ 及 $[0,T]$ 上的经典解，若

$$
\sup_{0\le s\le T}\lVert u(s)\rVert_3\le A,
$$

则

$$
\sqrt T\,\lVert u(T)\rVert_\infty\le \exp\!\big(\exp(C A^{Q_0})\big).
$$

当 $A\ge A_0$ 时，还有以下**精确界**：

$$
\sqrt T\,\lVert u(T)\rVert_\infty
\le 2\sqrt 2\,\exp\!\left(P_0 A^3\log A\,\exp(A^{Q_0})\right).
$$

注意内层是 $\exp(A^{Q_0})$，而非 $\exp(C A^{Q_0})$。这个系数决定了下面临界上极限下界中的 **1**。

## 定理 1.2：有限时间爆破的必要条件

设 $[0,T_\ast)$ 是经典解的最大向前存在区间，$0<T_\ast<\infty$。即不存在越过 $T_\ast$ 且在原区间上与原速度和压力逐点相同的经典延拓。记

$$
H(t)=\log\!\left(e^e+\frac{T_\ast}{T_\ast-t}\right),
\qquad \Lambda(t)=\log H(t).
$$

**外部前提。** 对任意 $0<S<\infty$，若 $[0,S)$ 上的经典解满足 $\int_0^S\lVert u(t)\rVert_\infty^2\,dt<\infty$，则它可作为经典解延拓至 $S$ 之后。这是本库采用的 [Prodi–Serrin 型延拓准则](DoubleExp/Targets.lean#L54-L57)，不在本库中证明。

在此前提下，

$$
\limsup_{t\uparrow T_\ast}\frac{\lVert u(t)\rVert_3}{\Lambda(t)^{1/Q_0}}\ge 1.
$$

因此，对每个 $0<\gamma<1/Q_0$，

$$
\limsup_{t\uparrow T_\ast}\frac{\lVert u(t)\rVert_3}{\Lambda(t)^\gamma}=+\infty.
$$

这里是**从左趋近的上极限**，不要求下界在所有充分晚的时刻都成立。

### 证明：由定理 1.1 推出爆破准则

**第一步：把反设变成整个末段上的统一上界。** 若第一个上极限小于 1，取严格介于它与 1 之间的 $c\in(0,1)$。存在 $a\in(0,T_\ast)$，使得对所有 $a\le s<T_\ast$ 都有 $\lVert u(s)\rVert_3\le c\Lambda(s)^{1/Q_0}$。由于 $\Lambda$ 单调递增并趋于无穷，令 $A(t)=c\Lambda(t)^{1/Q_0}$，则对充分接近 $T_\ast$ 的 $t$，

$$
A(t)\ge A_0,\qquad \sup_{a\le s\le t}\lVert u(s)\rVert_3\le A(t).
$$

**第二步：在平移后的区间使用精确界。** 把 $a$ 平移到零时，在长度为 $t-a$ 的闭区间上应用定理 1.1。取 $t\ge (a+T_\ast)/2$，则 $t-a\ge (T_\ast-a)/2$，故存在与 $t$ 无关的常数 $K$，使得

$$
\lVert u(t)\rVert_\infty\le K\exp\!\left(P_0 A(t)^3\log A(t)\,e^{A(t)^{Q_0}}\right).
$$

令 $\ell=\Lambda(t)$，则 $H(t)=e^\ell$ 且 $A(t)^{Q_0}=c^{Q_0}\ell$。因 $A(t)\ge2$、$Q_0\ge4$，有 $A(t)^3\log A(t)\le A(t)^{Q_0}\le\ell$。于是

$$
0\le \frac{P_0 A(t)^3\log A(t)\,e^{A(t)^{Q_0}}}{H(t)}
\le P_0\ell\,e^{-(1-c^{Q_0})\ell}\longrightarrow 0.
$$

关键是 $1-c^{Q_0}>0$。只用粗界时，内层的未知常数会把这个差变为 $1-Cc^{Q_0}$，无法保证它对每个 $c<1$ 都是正的。

**第三步：得到平方可积性并导出矛盾。** 选 $b\in(a,T_\ast)$，使得上式中的比值在 $[b,T_\ast)$ 上至多为 $1/4$。因此

$$
\lVert u(t)\rVert_\infty^2\le K^2 e^{H(t)/2}
= K^2\sqrt{e^e+\frac{T_\ast}{T_\ast-t}}
\le K^2\left(e^{e/2}+\frac{\sqrt{T_\ast}}{\sqrt{T_\ast-t}}\right).
$$

右端在 $[b,T_\ast)$ 上可积。现在才使用外部延拓准则：把 $b$ 平移到零时，便可将这个末段解延拓至 $T_\ast-b$ 之后。平移回来，新旧解在 $[b,T_\ast)$ 上逐点相同，故可拼接成越过 $T_\ast$ 的经典解。这与最大性矛盾，临界下界得证。

**第四步：推出所有正次临界幂的结论。** 由临界上极限至少为 1，可取 $t_n\uparrow T_\ast$，使临界商沿该列至少为 $1/2$。于是

$$
\frac{\lVert u(t_n)\rVert_3}{\Lambda(t_n)^\gamma}
\ge \frac12\Lambda(t_n)^{1/Q_0-\gamma}\longrightarrow+\infty.
$$

这就证明了第二个上极限。∎

对应 Lean 证明：[左上极限](DoubleExp/Growth/Limit.lean) → [末段平移](DoubleExp/Growth/Tail.lean) → [指数比较](DoubleExp/Growth/Margin.lean) → [可积性与延拓前提](DoubleExp/Growth/Integral.lean) → [拼接](DoubleExp/Growth/Splice.lean) → [两条结论](DoubleExp/Growth/Theorem.lean)。

## 证明结构与复验

定理 1.1 的关键中间结果是[命题 1.3](DoubleExp/Targets.lean#L47-L52)：归一化后的末时速度若在原点足够大，同一时刻的一个条带内就必须有一定的三次质量。将这一结论用于多个尺度，所得条带互不相交；总质量不超过 $A^3$，于是[可用尺度数受到限制](DoubleExp/Count/Precise.lean)，进而控制末时速度。完整依赖见[数学导读](blueprint/README.md)与[机器可读依赖图](blueprint/nodes.json)。

需要 Git、[Elan](https://github.com/leanprover/elan)、Python 3.10 或更高版本及首次下载依赖所需的网络和磁盘空间。Lean 固定为 **4.36.0**。请使用仓库中的[主库锁](lake-manifest.json)和[联合库锁](upstream/lake-manifest.json)，不要先运行 `lake update`。在仓库根目录执行：

```sh
lake exe cache get
python scripts/check.py --pool
python scripts/verify11.py
```

- 第一条下载 Mathlib 缓存。第二条构建主库和联合工程，核对[冻结声明](blueprint/contracts.json)、依赖版本、证明类型和公理。**不能省略 `--pool`** 来验证定理 1.1；只运行主库检查仅核验第 4 节的三个直接证明。
- 第三条先在不导入联合证明的环境中验证[独立坐标重述](upstream/Verify11.lean#L22-L78)与原定理的双向等价，再接入定理 1.1。核查允许的公理只有 `propext`、`Classical.choice`、`Quot.sound`。
- [联合审计](upstream/Audit.lean#L329-L360)同时检查 1.1 的精确式和 1.2 的显式前提。[证明清单](formalization.json)区分直接证明、条件推导与中间归约。论文原稿、PDF、第三方库和构建缓存均不随仓库分发；上述命令不需要论文文件。
