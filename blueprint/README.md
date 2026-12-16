# 证明导读 · Proof guide

[中文首页](../README.md) · [English overview and proof](../README.en.md) · [依赖图 / Dependency graph](nodes.json) · [声明锁 / Statement hashes](contracts.json)

下表按数学依赖组织，而非按文件名排序。Lean 名称均以 `DoubleExp.` 为根命名空间。主库保留中间蕴含，最终结果以表中链接的证明为准。导读中的原稿行号仅作定位，不是构建所需的文件路径。

The table is ordered by mathematical dependency. All declarations are in the `DoubleExp` namespace. The individual notes are in Chinese. The linked Lean proofs and the two README files do not require a copy of the manuscript.

| 编号 | 数学内容 · Topic | 证明 · Lean declaration | 导读 |
|---|---|---|---|
| 4.1 | 共轭恒等式 · Conjugation | [conjugation_identity](../DoubleExp/Weights/Identity.lean) | [交换子与端点](conjugation.md) |
| 4.2 | 衰减高斯权 · Gaussian weights | [decaying_gaussian](../DoubleExp/Gauss/Theorem.lean) | [高斯估计](gaussian.md) |
| 4.3 | 有限条带 · Finite slab | [finite_slab](../DoubleExp/Slab/Theorem.lean) | [双端传播](slab.md) |
| 2.1 | 局部小量与导数 · Local smallness | [Pool.local_smallness](../upstream/PoolProbe/Smallness.lean) | [局部估计](smallness.md) |
| 3.1 | 停止点 · Stopping point | [Proved.stopping](../upstream/PoolProbe/Regularity.lean#L15) | [单方向停止](stopping.md) |
| 3.2 | 反向浓缩 · Backward concentration | [Proved.concentration](../upstream/PoolProbe/Regularity.lean#L17) | [能量](energy.md) · [空间估计](spatial.md) · [压力](pressure.md) |
| 3.3 | 共同正则时段 · Common regular epoch | [Proved.epoch](../upstream/PoolProbe/Regularity.lean#L19) | [热流](heat.md) · [选时](epoch.md) |
| 5.1 | 目标球下界 · Target ball | [Proved.target](../upstream/PoolProbe/Regularity.lean#L21) | [目标球](lower.md) |
| 5.2 | 末时涡量 · Terminal enstrophy | [Proved.terminal](../upstream/PoolProbe/Regularity.lean#L23) | [带权重启](restart.md) |
| 1.3 | 条带质量 · Slab mass | [Proved.mass](../upstream/PoolProbe/Regularity.lean#L25) | [质量恢复](mass.md) |
| 1.1 | 双重指数界 · Double-exponential bound | [Proved.regularity](../upstream/PoolProbe/Regularity.lean#L27) | [计数](count.md) · [独立核验](theorem-1-1.md) |
| 1.2 | 双对数准则 · Conditional blow-up criterion | [Proved.blowup_of_continuation](../upstream/PoolProbe/Regularity.lean#L29) | [条件推导](growth.md) |

只有最后一行需要外部数学前提 `Continuation`。第 1.1 条的证明不依赖该前提。各结果的量词、边界及解类见[陈述核对单](faithfulness.md)。

Only the last row requires the explicit `Continuation` premise. It is not used by Theorem 1.1. The [proof manifest](../formalization.json) records the precise build layers and audit coverage.
