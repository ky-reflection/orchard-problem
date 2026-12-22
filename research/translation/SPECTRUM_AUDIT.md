# 从线性缺陷到近陪集的依赖审计

[单空位的第二极值](SECOND.md) · [参数化推导及后续缺陷谱](SPECTRUM.md)

**后续审计。** [平方根障碍](SQRT_BARRIER.md) 第 1 节逐项对照实际进入 Lean 的二次规模版本，分开分析小支撑排除与权重取整。

本表按实际数学调用关系整理。研究中有两条入口。较早的入口经过投票、闭包及大定义域平移。较宽预算的入口经过廉价中心、支撑与平移损失。它们在删补计数处汇合。源码中的数值前提不一定是数学机制的必要条件。

## 1. 已有入口的依赖

| 环节 | 仓库入口 | 对 $D$ 的依赖 | 放宽时的处理 |
| --- | --- | --- | --- |
| 对偶排列、条带覆盖、实几何代价 | [real_budget](VoteExistence.lean)、[charge_subset](../../Orchard/StripSystem.lean) | 仅需张成平面和最长直线加六小于 $n$。$J+288+90H+22X\le90D$ | 对 $D\le bn$ 原样成立。用 $L(L-1)\le2bn$ 控制长线 |
| 五列支撑、分解、十点拼接、局部相容 | [StripFactors](../../Orchard/StripFactors.lean)、[VoteClosure](VoteClosure.lean)、[VotePool](VotePool.lean) | 局部几何与非退化性，无全局系数 1 要求 | 保留。不可把退化支撑直接当成群模型 |
| 选长链与反向权重 | [sparse_bound、force_gap、parameters、linear_defect](VoteExistence.lean) | 原始带参分数估计一般成立。固定的强制矛盾及参数按 $D\le n$ 调整 | 不能直接将 $n$ 替换成 $bn$。分层证明可绕过这些参数 |
| 连续投影误差 | [ProjectionOrder](ProjectionOrder.lean)、[real_variation](ProjectionDisagreement.lean)、[row](ProjectionSync.lean) | $16\sum C_i\le45J$，共同置换误差另用 $n+2D$ | 对已有支撑条带自动为 $O(bn)$。存在长链仍需单独选取 |
| 十三点起点与闭包 | [active_step](VoteLocal.lean)、[cut、dichotomy、common_core](ProjectionCore.lean) | 起点票数 $n^2/224$ 和 107 点常数使用旧参数。闭包切割 $8s(n-s)\le9J$ 不依赖系数 1 | 若已有 $s\gg b$ 的支撑或闭包，直接用乘积估计升级。新路线无需 107 |
| 多数平移群、轨道与投票解码 | [TranslationGroup](TranslationGroup.lean)、[TranslationOrbit](TranslationOrbit.lean)、[TranslationDecode](TranslationDecode.lean) | Chart 的接口明写 $D\le n$。平均用到 $\sum d=2D$，其余多为有界损失 | 代表点成本与例外数可换成 $O(b)$，但代表度数和 $\le4$ 及各数值误差不能照搬。谱的计数不需要整套作用 |
| 已形式化的较宽入口 | [gap_geometry](GapGeometry.lean) | $D\le3n/2$ 时由 Melchior 得 $7H\le6n$，从而找到廉价且不在高重线上的中心 | 同样计算给 $7H\le4D$。当 $b\ge7/4$ 时，这条估计不能再保证有正比例的干净中心。见下节替代 |
| 缺失补全与陪集 | [few_missing、near_coset](GapCoset.lean)、[SmoothTranslation](../../Orchard/SmoothTranslation.lean)、[SmoothCoset](../../Orchard/SmoothCoset.lean) | 行缺失数至多 $1+k+d(x)$。矩形估计和小平移子群不要求 $D\le n$ | $k=O(b)$ 后，全部损失门槛可以按 $b$ 线性放大 |
| 陪集饱和与离群补偿 | [StarProjection](../../Orchard/StarProjection.lean)、[Restore](../../Orchard/Restore.lean)、[penalty](CosetRigidity.lean) | 只要求支撑、闭陪集、纤维界及外点的弦切线控制 | 对任意预算适用。必须用 $W=S\cap C_{\rm sm}$ 并在同一模型上计空位、离群点 |
| 消灭例外 | [no_edits](CosetRigidity.lean)、[reduce_edits](DefectGap.lean) | $D\le n$ 给右侧常数 6；$2D\le3n$ 给右侧 $n+6$ | 全部例外为零的结论依赖预算，临界主项是 $3n/2$。一般结论应为 $2e+r$ 的分层 |
| 分层后的精确计数 | [StrongOrchard](StrongOrchard.lean)、[one_hole_identity](DefectGap.lean) | 一旦母陪集给定，计数恒等式无规模门槛 | 可推广到任意删除集。见 [SECOND 第五节](SECOND.md) |

对固定 $b$，真正要更换的是**找到大支撑**的方式和**读出删补权重**的最后一步。投票证明有独立价值，但不必把所有中间常数推广后才研究谱。

## 2. 一条直接的参数化几何归约

下文保留原来的 $b^7$ 推导。[后续证明](QUANTIZATION.md) 在外部中心统计二次曲线上的有序配偶对，用 $n\ge10^7 b^2$ 得到同一权重结论，见 [Lean 证明](QuantitativeStability.lean)。

以下是纸面推导，尚未加入 Lean。为了使依赖透明，取整数 $b\ge1$，假设
$$
D\le bn,\qquad n\ge 2\cdot10^8 b^7 .
$$
这个充分条件非常保守，仅用于展示有效的多项式依赖。固定实数系数 $C\ge1$ 时可以取 $b=\lceil C\rceil$，最终代回实际的 $D$。

### 2.1 不需要干净中心的二次曲线估计

记 $L$ 为最长直线点数。由缺陷对计数，$L\le 2\sqrt{bn}$（$L\le3$ 时也成立）。集合张成平面且 $L+6<n$。由实排列预算，$J=\sum_v(8b_v+\ell_v)\le90bn$，其中 $b_v$ 为保留条带数，$\ell_v$ 为遗漏的伙伴数。

**关键引理。** 对任一没有直线分量的实二次曲线 $Q$，写 $q=|S\cap Q|$。则
$$
q(q-1)\le \max(1,L/4)\,J \le45(bn)^{3/2}.
$$

固定 $v\in S\cap Q$。以 $v$ 为中心的任一保留条带，其伙伴集中至多有 $\max(6,2L)$ 个点在 $Q$ 上。这一步用 [StripPath.classify](../../Orchard/StripFactors.lean) 的四个结构结论。

1. 无直线分量三次支撑与 $Q$ 至多交于六点。
2. 两条直线上至多有四个 $Q$ 点。
3. 伙伴都在另一条无直线分量二次曲线 $Q'$ 上且 $v\notin Q'$。因 $v\in Q$，两条二次曲线不同，公共点至多四个。
4. 每个伙伴对都命中同一条直线。由 [pair_bound](../../Orchard/StripPaths.lean)，整个伙伴集至多 $2L$ 点。

这只用到了 [ConicCover](../../Orchard/ConicCover.lean) 中的几何分类和交数，第四项直接保留最长直线的成本。于是
$$
q-1\le\ell_v+\max(6,2L)b_v\le\max(1,L/4)(8b_v+\ell_v).
$$
对 $Q$ 上所有原点求和即得。即使所有这些点都在某条高重线上，论证仍然成立。

### 2.2 从任意廉价中心取得三次支撑

选择 $8b_v+\ell_v\le90b$ 的中心。它至少覆盖 $n-1-90b$ 个伙伴，条带数至多 $90b/8$。有一条带的伙伴数 $t\ge n/(12b)$。否则总覆盖小于 $15n/16$，与规模条件矛盾。

因 $t>2L$，排除双直线及每个伙伴对都命中一条线的情形。若所有伙伴落在二次曲线上，有
$$
\frac{n^2}{288b^2}\le t(t-1)\le45(bn)^{3/2},
$$
推出 $n\le12960^2 b^7$，与假设矛盾。因此得到一条无直线分量三次曲线。

记其所有原点数为 $s\ge n/(12b)$。由 [exterior_product](../../Orchard/CoarseTail.lean)，$8s(n-s)\le810bn$。先得 $n-s\le1215 b^2$，故 $s\ge n/2$；再代回得 $n-s\le203b$。去掉至多一个奇点，光滑原点集 $W$ 的补集大小 $k\le204b$。

### 2.3 在全部光滑原点上选取陪集

令 $M$ 为 $W$ 的真实群标签集，$m=|M|\ge n-204b$。取拐点为原点，把第三交点写作 $-x-y$。设 $P$ 为 $M^2$ 中满足 $-x-y\notin M$ 的有序对数，包括对角线。由 [few_missing 的行估计](GapCoset.lean)，
$$
P\le(1+k)m+2D\le209bm.
$$
令 $l(h)=|\{x\in M:x+h\notin M\}|$。[矩形不等式](../../Orchard/SmoothTranslation.lean) 给 $l(m-l)\le P$。因为 $250b(m-250b)>209bm$，有 $l\le250b$ 或 $m-l\le250b$。小损失步长对加法封闭，因为 $l(h+h')\le l(h)+l(h')$ 且 $m>750b$。取负保持损失，且每个小损失步长是两个实有标签的差，故它们组成有限子群 $K$。

取缺失数至多 $209b$ 的行 $x$，令 $B=x+K$。若 $y\in M\setminus B$，由 $l(y-x)$ 不超过两行缺失数之和，$y$ 的行缺失数至少为 $m-459b$。于是
$$
u=|M\setminus B|\le \frac{209bm}{m-459b}\le250b.
$$
若 $B$ 不闭，两个 $M\cap B$ 标签的补全都落在与 $B$ 不交的同一个陪集里。固定一个标签，至多 $u$ 次补全回到 $M$。故 $P\ge(m-u)(m-2u)>209bm$，矛盾。

每个保留点和每个空位之差给出一项小平移损失，由 [card_holes](../../Orchard/SmoothCoset.lean)，
$$
(m-u)r\le250b(m-u+r),\qquad r=|B\setminus M|\le300b.
$$
至此 $e=k+u\le454b$。缺失的原点与群位置按同一个真实陪集计算，满足统一删补不等式的饱和要求。

### 2.4 权重分层

置 $a=n-e,\ w=2e+r$。展开 [penalty](CosetRigidity.lean) 得
$$
2D\ge (w+2)n-P_0(e,r),\qquad
P_0=r^2+7er+4e^2+12r+36e+6.
$$
在上述粗界下 $P_0<2\cdot10^6 b^2<n$。由 $2D\le2bn$ 得到整数结论 $w\le2b-2$。再用 $er\le w^2/8$ 得
$$
P_0=w^2+3er+12r+36e+6
\le \tfrac{11}8 w^2+18w+6 .
$$

对固定实数 $C\ge1$，若 $D\le Cn$，写 $\eta=\lfloor2(C-1)\rfloor+1-2(C-1)>0$。再要求 $n>2\cdot10^6 b^2/\eta$，即得 $2e+r\le\lfloor2(C-1)\rfloor$。当 $2C$ 为整数且 $C$ 非整数时，同样可直接由 $P_0<n$ 取整。

该推导给出单侧分层限制。若要证明每一层都只落在有界宽度的区间内，还必须计入外点破坏的旧三点线。[总谱研究稿](SPECTRUM.md) 单独处理这个问题。

## 3. 独立参考路线

若只需固定 $C$ 下的充分大结论，[Green–Tao 定理 1.5](https://arxiv.org/pdf/1208.4714#page=6) 已将少普通线点集归入三种模型的 $O(C)$ 次删补范围。$L=O(\sqrt{Cn})$ 排除近直线和 Böröczky 构型中的长直线，留下闭陪集。直接使用第 2.4 节即可。这条路线独立于多项式规模估计，不能据此把 $2\cdot10^8 b^7$ 称为文献已有界。
