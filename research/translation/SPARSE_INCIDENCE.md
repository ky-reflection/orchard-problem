# 稀疏外点关联与规范权重

[Lean 总入口](SparseIncidence.lean) · [原量子化恒等式](QUANTIZATION_LEAN.md) · [固定次数备用路线](SPARSE_PROJECTION.md)

[后续的投影弧刚性证明](ARC_RIGIDITY.md) 给出代数弧的统一标记上界。

从 37eb6c3 出发。下文定理名都在 `Orchard.RealRows.TheoremC.Spectrum` 中。结论按 Lean 声明区分。[后续证明](SUBCRITICAL.md)以一致的单外点界证明了下文四个等价命题。

## 已经无条件成立的范围

对任意实仿射点集序列 $S_i$，令 $n=|S_i|\to\infty$，$D=\binom n2-3t_3(S_i)$。由 [cube_quantization](CubeQuantization.lean)，

$$
\frac{D^3}{n^4}\longrightarrow0
\quad\Longrightarrow\quad
\frac{2D}{n}-w(S_i)-2\longrightarrow0,\qquad
w(S_i)=\operatorname{round}(2D/n)-2\ \text{最终成立}.
$$

这里的整数在点集上由唯一解码母陪集定义。Lean 使用三次方比值，避免分数幂的约定。更一般的 cube_outside 只要求 $D=o(n^{3/2})$ 且规范外点数 $e$ 满足 $e^3=o(n)$。所以当误差主要来自空位时，结论可以超过 $n^{4/3}$ 的缺陷尺度。

## 1. 有限计数

取任意完整封闭的规范射影母陪集 $B$，$M=|B|$。$A$ 为 $S$ 中提升后属于 $B$ 的点。$R=B\setminus\widehat S$，$E=S\setminus A$，$r=|R|$，$e=|E|$。定义

$$
I(B,E)=\sum_{p\in E} k(p,B),\qquad
L=|\mathcal T(A)\setminus\mathcal T(S)|,
$$

其中 $\mathcal T$ 只含恰有三个不同点的直线。以下不需要规模或缺陷假设。

* [ProjectiveRays](ProjectiveRays.lean) 将 $[X:Y:Z]$ 送到从 $p$ 出发、方向向量为 $(X-Zp_x,Y-Zp_y)$ 的仿射直线。$p$ 不在母集时向量非零。每个经过仿射点的射影直线都有这样的仿射迹。rays 按相同迹的纤维大小恰为三计数。site_cap 用三次曲线的第三交点排除第四点。third_rep 也适用于未假定光滑的候选第四点。因此中心在曲线上但不在母集时没有这种纤维。affine_rays 给出仿射子集与原计数的等式。
* [RayLoss](RayLoss.lean) 中 deletion 证明删点不会生成母集中没有的三点线。同一中心损失的每个方向都能在该方向上找到一个空位，各方向使用不同空位。loss_union 把实际损失写成外点逐个对应的线集之并。overlap 依次加入中心，每次重复的线由新中心和某个旧中心唯一确定。由 incidence_loss，

$$
0\le I(B,E)-L\le er+\binom e2.
$$

Lean 中用两条自然数不等式表达，避开截断减法。即使四个或更多外点落在同一条线上，仍然只对实际损失记一次。

* [IncidenceLimit](IncidenceLimit.lean) 对规范模型证明，只要 $D=o(n^{3/2})$，

$$
\frac{2D}{n}-w(S)-2-\frac{6I(B,E)}n\longrightarrow0.
$$

此处使用 Theorem C 的推论 $w+1=o(\sqrt n)$，以及 [destruction_bound](LossCriterion.lean)。故在**指定序列**上，规范量子化等价于 $I=o(n)$。

## 2. 四个等价的全称命题

[quantization_criteria](SparseIncidence.lean) 无额外输入。这一步证明下列命题等价。各命题的无条件入口见 [Subcritical](Subcritical.lean)。

| 命题 | 量词与结论 |
| --- | --- |
| Scalar | 对所有 $n\to\infty,\ D=o(n^{3/2})$ 的序列，$\operatorname{dist}(2D/n,\mathbb Z)\to0$。距离用 round 定义，distanceZ_min 给出最小性。 |
| Weighted | 对所有同范围序列，$2D/n-w-2\to0$。 |
| SparseSum | 对所有完整母陪集 $M\to\infty$ 和仿射外点集 $e=o(\sqrt M)$，$I=o(M)$。不要求先由稳定性定理恢复出该母集。 |
| UniformTail | 对任意 $\varepsilon>0$，存在整数 $t,N$，对所有 $M\ge N$ 及**任意有限**外点集，若每个中心均有 $k>t\sqrt M$，则 $I\le\varepsilon M$。 |

**量词为何关键。** Weighted 推出 Scalar 可直接用距离最小性。[反方向](ScalarRecovery.lean) 要改变观测集。因此不能将全称等价直接套在单个给定序列上。

1. [SparsePencil](SparsePencil.lean) 对每个整数 $t\ge2$ 得到 $2tk\le M+6t+t^3$。固定 $t=48$，当 $M\ge111000$ 时 $48k\le M$。
2. [clip 与 sample](SparseSample.lean) 逐点选取 $F\subseteq E$，使 $I_F\le M/24$，且要么 $I_F=I$，要么 $I_F\ge M/48$。取 $S'$ 为全部可见母点并上 $F$。infinity_count 证明不可见点至多三个。最终 $4e\le M$，故 $3M\le4n'$，$n'\le2M$，$d(S',B)\le e+3$，重新解码确实得到 $B$。
3. 反向编辑界保证 $D'=o((n')^{3/2})$。由 $6I_F/n'\le1/3$，新观测的规范误差最终绝对值严格小于 $1/2$。应用 Scalar 便得规范误差趋零，进而 $I_F/n'\to0$。若 $I_F\ge M/48$，会有 $I_F/n'\ge1/96$。故最终保留原总量。这证明 Scalar 推出 SparseSum。
4. [canonical_sparse](SparseCriterion.lean) 将任意原序列送到满足 SparseSum 输入条件的母集和外点，故 SparseSum 推出 Weighted。
5. [PencilTail](PencilTail.lean) 将外点按阈值分开，低端贡献至多 $t e\sqrt M$。反之，若 UniformTail 失败，取 $t=i\to\infty$ 的违例并再次截取到 $I_F\le M/24$。此时 $|F|/\sqrt M\le1/i$，且 $I_F/M$ 有正常数下界，违反 SparseSum。

## 3. 已有间隔预算的能力和极限

真实投影的 [GridClosed.pencil](../../Orchard/PencilProjection.lean) 对任意阈值给出 GridTotal。这里计入含至少两个母点的方向，因而覆盖全部所需的三点方向。它来自 [分支计长](../../Orchard/PencilConnection.lean)、[每个有序跳跃的常数重数](../../Orchard/PencilGaps.lean) 和 [求和](../triples/orchard_pencil_rank.lean)。取最小 $t\ge2$ 使 $t^3\ge M$，则 $t^3\le8M$。由 incidence_cube，

$$
I^3 \le 4096 e^3 M^2.
$$

配合 $e\le1254\max(1,\lceil D/n\rceil)$ 即得开头的无条件结论。

[GridBarrier](GridBarrier.lean) 验证了一族仅针对 **GridTotal** 的反例。对任意整数 $q\ge1$，母集预算取 $M=5q^3$，每中心用一个终端标记，并将 $q+1,\ldots,2q$ 每一种间隔成本重复 $q$ 次。每档重数满足 $q\le3(j-1)$，总开销不超过 $4q^3+1$。同一列表适用于所有阈值。many_grid_barrier 验证 $q$ 份这样的列表可以一起求和。

$$
\frac e{\sqrt M}=\frac1{\sqrt{5q}}\longrightarrow0,\qquad
\frac{q(q^2+1)}{M}\longrightarrow\frac15.
$$

这里 $q^2+1$ 是容许的抽象标记数。没有构造真实线束、同步根轨道或母陪集。该例只排除了依赖这些汇总约束的推导。不能据此否定更强的有限几何方法。

## 4. 进一步的有限路线与缺口

下表给出推导尝试及停止位置。除所链接的 Lean 定理外，属于研究分析。

| 路线 | 能保留的信息 | 未解决的步骤 |
| --- | --- | --- |
| 多中心投影复合 | 在给定中心的每个三元组上取两个有向选择，得到部分对应。两个中心的同一条线至多一条。 | 复合需要在同一母点相遇。总量只是小常数倍 $M$ 时，不同中心涉及的母点集合可以在粗模型中互不相交。仅控制共享母点上的复合不能强迫大量相遇。 |
| 群网格与加法相容性 | 每条三元组的第三标签由前两个确定。它们的平移差分满足 $\Delta_1+\Delta_2+\Delta_3=0$。 | 第三差分不独立。即使每个有序差分对出现常数次，边长 $t$ 的区域仍有量级 $t^2$ 种。 |
| 平移差分与交点 | 即便每个非零平移与原对应的交叠有统一常数上界，代价至多 $t$ 的短间隔按两个坐标收费，长间隔至多 $O(M/t)$。 | 平衡 $t^2+M/t$ 仍给 $M^{2/3}$。必须保留相邻跳跃沿同一条低次曲线连续变化的信息，或得到真正跨中心的节省。 |
| 并发度尾部 | UniformTail 精确刻画充分且必要的目标，只需研究高并发方向。 | 两条母线决定一个中心的粗二阶计数最多给 $O(M^4)$ 个线对。对 $k>\sqrt M$ 的中心若能证明 $\sum k^2=O(M^{3/2})$，则尾部立即有 $O(M/t)$ 界。该二阶估计未证。 |

[PowerBound.sparse](SparseIncidence.lean) 接受正整数 $a,b$ 和统一上界
$(I/M)^b\le C(e/\sqrt M)^a$，只要求 $e\le\sqrt M$。取 $(a,b)=(1,2),(2,3),(1,1)$ 分别给出问题中的三个充分条件。当前没有对真实配置证明其中任一条件。UniformTail 不要求幂次衰减，故保留了更弱的证明目标。

## 核验

在仓库根目录运行以下命令。下游检查重新用原始三点线数表述缺陷，按齐次坐标重写方向与外点计数，检查全称量词及四舍五入结论。

~~~sh
lake build OrchardSpectrum
python -B scripts/verify_theorem_c.py
lake env lean --run scripts/replay_theorem_c.lean
~~~

本轮主目录完成 OrchardSpectrum 构建。另在此前重建 Theorem C 的独立源码目录编译本轮模块及缺失依赖。复用了锁定依赖和已有构建缓存。两份入口的 498 个本地依赖文件在统一换行后相同，其中 14 个仅换行不同。两个独立下游进程的声明和公理报告 691 行一致，292 个声明的公理均在 propext、Classical.choice、Quot.sound 白名单内。主目录的 Lean.Replay 以外部依赖为基础，重放 11869 个本地常量，跳过 9 个 unsafe 或 partial 编译辅助实现，核对 22 个定理入口。这些数字包含历史证明。核验保证等价定理及其显式条件，不会将 UniformTail 或 PowerBound 自动变为真命题。
