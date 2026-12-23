# 规范权重的次临界量子化

[定理入口](Subcritical.lean) · [已验证的临界反例](CriticalScale.lean) · [规范母陪集](CANONICAL.md) · [独立验收](../../scripts/verify_theorem_c.py)

## 结论及适用范围

设 $S_i$ 为任意实仿射平面有限点集序列，$n_i=|S_i|\to\infty$，
$D_i=\binom{n_i}2-3t_3(S_i)$，其中 $t_3$ 只数恰好通过三个点的直线。
以下省略下标。若 $D/(n\sqrt n)\to0$，则最终恰有一个完整封闭陪集 $B$ 满足 $3|S\triangle B|<n$。
这里按标准化射影点集判等。原点提升到 $(x:y:1)$，母陪集中位于无穷远的点也计入空位。

令 $w=|B\setminus S|+2|S\setminus B|$。在 Orchard.RealRows.TheoremC.Spectrum 命名空间中，
[subcritical](Subcritical.lean) 同时证明

$$
\frac{2D}n-w-2\longrightarrow0,\qquad
w=\operatorname{round}(2D/n)-2\quad\text{最终成立}.
$$

因此只要知道 $n$ 和 $t_3$ 就能在此范围内读出整数权重。它没有声称由这两个数恢复母点集或分别读出空位数、外点数。
[模型定义](CanonicalWeight.lean)及[权重定义](QuantizedEdits.lean)在无法唯一解码时有默认值。model_control 保证对这里的序列最终使用真实母陪集。

[critical](CriticalScale.lean) 对每个正整数 $c$ 给出任意大的纯删除例，满足
$cD^2\le n^3\le6cD^2$，且对每个整数 $z$ 都有 $|2D/n-z|\ge 1/(10c)$。
取 $c=1$ 时舍入后减二得到 $w-1$。这些构型仍可唯一解码。故半整数逼近有精确的临界量级，
而几何恢复由[定理 C](PComplete.lean)覆盖到 $D\le n^{1.5001}$。[临界谱带](CRITICAL_BAND.md)的完整极限集合与连续修正的精确阈值现已通过 Lean。

## 一致外点界

对大小 $M$ 的任意完整封闭陪集及任意外点 $p$，令 $k(p,B)$ 为通过该点的母陪集恰三点线数。
[ray_power](Subcritical.lean) 的量词次序为

$$
\exists C\in\mathbb N\quad \forall B\quad\forall p\notin B,\qquad
k(p,B)^{36}\le C M^{17}.
$$

$p$ 是原仿射图中的实点，$B$ 为射影点集。若 $p$ 在母曲线上但不在 $B$，经过三个母点的直线无法再通过第四个不同曲线点。
其余情形由 [rays_marks](ProjectiveRays.lean) 和 [grid_power](PencilPower.lean) 处理。指数 $17/36=1/2-1/36$ 足够。这里没有形式化[早期纸稿](PROJECTION_FIXED.md)中更精细的对数估计。

对每个正整数 $t$，当 $M\ge t^{36}C$ 时，$(tk)^2\le M$。逐点求和即得
$t\sum_{p\in E}k(p,B)\le |E|\sqrt M$，无外点数限制。参见 ray_saving、incidence_saving 与 linear_power_bound。
[critical_incidence](Subcritical.lean) 证明即使 $|E|=O(\sqrt M)$，也有 $\sum_{p\in E} k(p,B)=o(M)$，重复关联照计。因此在这个尺度上，外点破坏的旧三点线只贡献低阶项。临界反例中的偏差仅靠空位就能产生。
取 $t=1$，由 [canonical_sparse](SparseCriterion.lean) 最终有 $M\le 2n$ 且 $M\to\infty$。
[deletion](RayLoss.lean) 把每个外点经过的保留集三点线嵌入母陪集方向。
canonical_cap 取 $\lfloor\sqrt M\rfloor$ 为共同上界，再应用 [quantization_of_cap](QuantizationLimit.lean)。
[此前的等价定理](SparseIncidence.lean)中的四个命题均有独立声明，见 weighted、scalar、sparse_sum、uniform_tail 四个无条件入口。

## 从代数表达式到有限标记

以下定理位于 Orchard.ZeroCount。参数族的索引同时容纳曲线、投影中心、分支、原函数、归一化因子和辅助多项式系数。切点位置可以随参数变化，切点数量的上界先于参数选取。

1. [RootOrbit](RootOrbit.lean) 对三个有序根的表达式 $q$ 构造
   $H(t,Z)=\prod_{\sigma\in S_3}(Z-q_\sigma(t))$。各系数对称。
   [OrbitFamily](OrbitFamily.lean) 用初等对称多项式及韦达公式 $(0,-3P,-Q)$ 将它们写成参数函数环上的单变量多项式。任意特化的次数都有同一个上界。
2. [OrbitCuts](OrbitCuts.lean) 在特化后取最低非零系数 $c_j$，首一性保证 $j\le6$。切去它的实根。在余下的每段上，写 $H=Z^jR$。对每个连续根值 $f$，当 $f=0$ 时有 $R(t,f)=c_j(t)\ne0$，当 $f\ne0$ 时有 $R(t,f)=0$。于是 $f$ 的零集既开又闭。该论证允许若干换根乃至全部换根恒零。
3. [RootCalculus](RootCalculus.lean) 在判别式为正的区间内对根隐式求导。[RootFraction](RootFraction.lean) 要求每次除法的分母在实际分支上非零，再清分母。没有对其他换根的分母作假设。
4. [RolleTower](RolleTower.lean) 两次应用 Good.adjoin，依次加入两个导数已在前一层的原函数。若 $F=qx^{d+1}+r$，则 $G=qF'-q'F$ 在 $x$ 中的次数至多 $d$。
   [WeightedRolle](WeightedRolle.lean) 先合并 $q,G,r$ 的切点。若 $q$ 恒零就用 $r$；若 $q$ 无零点，$(F/q)'=G/q^2$。当 $G$ 恒零时商为常数，允许非零常数。其余情形每段最多再有一个零点。原切点中的孤立零点单独计费。合并前预算之和为 $s$ 时，递降一步至多用 $3s+1$ 个切点。
5. [UniformCubic](UniformCubic.lean) 与 [ArcPatch](ArcPatch.lean) 处理非零缩放和系数重建。对任意非零三次以下辅助多项式，在切点外的每段上，若代入结果处处非零就没有样本；若恒零才调用[区间刚性](ARC_RIGIDITY.md)的 770 界。由 [CutCells](CutCells.lean)，$s$ 个切点产生的样本预算为 $s+770(s+1)$。因此行列式只须产生有限样本上的关系。

## 导数预算与短区间覆盖

[InteriorBudget](InteriorBudget.lean) 在左右两个半径为 $r/2$ 的单侧区间各取一次中值点。
若 $|f|\le L$ 且 $f'$ 单调，夹在这两点之间的中心导数绝对值至多 $4L/r$。
归纳得 $|f^{(j)}(x)|\le(4096/r)^j$，其中 $0\le j\le9$，$r>0$ 不超过到任一端点的距离，
$|f|\le1$，一至九阶导数各自单调。后一条件由再高一阶的符号推出。

**阶数边界。** [Edge.tenth](BudgetEdge.lean) 证明对任意 $A$ 都存在 $(0,1)$ 上绝对值至多 1 的函数，
其一至十阶导数在内部严格为正，而 $f^{(10)}(1/2)>A$。构造从面积有界的连续尖峰开始，反复积分十次并归一化。
这是单独的反例，主定理不依赖它。

[GraphJets](GraphJets.lean) 直接对十个三次以下单项式应用上述引理。图坐标导数是 $(d/dt)/X'$，其中 $X'>0$ 且 $1/X'$ 属于底层有理表达式。对全部单项式及零至十阶导数合并有限切点。
[PhysicalMesh](PhysicalMesh.lean) 将两个积分坐标共同平移起点并按有符号公因子缩放，
使标记落入分母为 $m=M+1$ 的网格，两个坐标绝对值均至多 1。

取最小的 $Q$ 使 $m\le Q^{36}$。在每个符号区间的 $X$ 像中按左右端分开，令 $d$ 为距较近端点的距离。

- 若 $md<1$，同侧最多一个标记，来自 $1/m$ 网格间距。
- 否则取 $2^k\le md<2^{k+1}$，置 $r=2^k/m$。可取 $k\le36Q$。
  每侧每层用至多 $2W+1$ 个箱子，$W=4096(10!+1)Q^{16}$，箱宽至多 $r/W$。
  [ScaleCells](ScaleCells.lean) 和 [FiniteScales](FiniteScales.lean) 给出总数 $O(Q^{17})$。
- 因 $36\cdot20=16\cdot45$，有 $m^{20}10!((r/W)(4096/r))^{45}<1$。
  至少十个标记时，[GraphCubic](GraphCubic.lean) 应用[三次行列式](AuxiliaryCubic.lean)。
  [PatchBound](PatchBound.lean) 用统一标记界处理每个箱子，不足十个则直接计数。

[PencilPower](PencilPower.lean) 切去至多六个判别式实根。每段的首尾标记各计一次，内部使用以上界。
最后 $Q^{36}\le 2^{36}M$，得到 $k^{36}\le C M^{17}$。所有常数均为存在性常数，没有据此给出可用的数值起点。

## 重验

~~~sh
lake build OrchardSpectrum
python -B scripts/verify_theorem_c.py
lake env lean --run scripts/replay_theorem_c.lean
~~~

[验收脚本](../../scripts/verify_theorem_c.py) 在下游进程以原始三点线数、两个集合差及完整陪集的群表示重述结论。它在舍入条件之外检查解码唯一性，还以实际齐次坐标方向重述外点界。
[内核重放](../../scripts/replay_theorem_c.lean) 只从外部依赖创建起始环境，使用同一工具链的 Lean 内核。
