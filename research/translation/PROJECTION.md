# 连续投影的真实分歧总量

[上一阶段的局部平移](GLUING.md) · [排列代价](ProjectionOrder.lean) · [分歧定理](ProjectionDisagreement.lean) · [共同置换](ProjectionSync.lean) · [所有长条带](ProjectionCore.lean)

## 结论

在 $n$ 点实平面集 $S$ 上，$D=\binom n2-3t_3$。只在整个 $S$ 的恰三点线上定义 $a*x$，返回第三个点。对于一条 $m$ 列有效条带，取其第一列点链 $q_0,\ldots,q_{m-1}$。令

$$
F_i(x)=q_{i+1}*(q_i*x),\qquad
C_i=|\{x\in S:F_i(x),F_{i+1}(x)\text{ 都定义且不同}\}|.
$$

所有输入和中间点均可在条带外。主结果如下。

1. 若 $n\ge500,\ D\le n$，则存在一条沿实际排列取出的条带，$m>n/56$，且
   $$
   16\sum_{i=0}^{m-3}C_i+12960\le4050D.
   $$
   见 [linear](ProjectionDisagreement.lean)。同一结论适用于任何已有局部光滑支撑的有效条带，不限长度，见同文件的 **real_variation**。
2. 上述存在性结论中的同一条链有一个置换 $T$，使 $Tq_{i+1}=q_i$。把未定义也算作一次错误，有
   $$
   16\sum_{i=0}^{m-2}|\{x:F_i(x)\text{ 未定义或 }F_i(x)\ne Tx\}|+7776
   \le 32n+2494D.
   $$
   因而总错误数小于 $158n$。上一阶段定义的连续原始票失败总数小于 $316n$，含弃权。见 [simultaneous_linear](ProjectionSync.lean)。
3. 若 $n\ge1800,\ D\le n$，则对**任意**有效条带都有 $16\sum_i C_i\le4050n$。若 $m\ge57$，同一条带内任意两个投影 $F_i,F_j$ 在共同定义域上至多有 535 个分歧输入，不要求相邻。见 [every_run 和 every_long_run](ProjectionCore.lean)。

三个结论均已在 Lean 核验。常数来自复用排列预算，在有限规模上可能比直接数全部输入还宽。第一项回答长链的渐近问题，第二项还排除了各列缓慢漂移的可能，第三项才用到已经覆盖大部分原点的闭包。

## 1. 把线束次序变成每个点的覆盖成本

取仓库现有的实射影排列。沿每个中心 $v$ 对应的对偶直线，交点具有循环次序。排列中的连续三角区域提供可认证的条带。记 $b_v$ 为保留的条带数，$\ell_v$ 为 $S\setminus\{v\}$ 中未被这些条带伙伴集覆盖的原点数。定义

$$
j_v=8b_v+\ell_v,\qquad J=\sum_{v\in S}j_v.
$$

[实排列预算](VoteExistence.lean) 由 [面与边计数](../../docs/formalization/RIMS.md) 得到。在点集张成平面且最长直线点数加六小于 $n$ 时，

$$
J+288+90H_4+22X\le90D.
$$

$H_4$ 是落在至少四点线上的原点数，$X$ 是至少五点线贡献的无序缺陷对数。$n\ge500,\ D\le n$ 已保证这里的非退化条件。取长链时，用已有反向分数预算选出一条有支撑的实际条带。总分大于 $M$，每人最多 $k$ 分，$kn\le28M$，故 $kn\le28M<56mk$。这一选择不调用大曲线或多数票定理。

给定任意非空已认证区域 $U$，记 $s=|U|$，定义

$$
E_s=\{v\in S:9j_v\ge 8s\}.
$$

则有两个简单事实。

- $8s|E_s|\le9J$。
- 每个 $v\notin E_s$ 要么已在 $U$，要么以它为中心的某条保留条带在伙伴中至少命中十个 $U$ 点。

第二点用反证法。若 $v\notin U$ 且没有这样的条带，每条最多贡献九个 $U$ 点，漏点最多 $\ell_v$，于是

$$
s\le9b_v+\ell_v,\qquad
8s\le72b_v+8\ell_v\le9j_v.
$$

这与 $v\notin E_s$ 矛盾。这里允许各条带重叠。几何次序的作用是给出总成本可控的覆盖，证明没有假设不同线束之间的第三点映射保序。见 [hit、cost_cap、contact](ProjectionOrder.lean)。

## 2. 一次真实分歧必须碰到高成本点

令 $U$ 为由一个有局部支撑的起点认证的区域。取已认证等步长的两条箭头 $ab\parallel de$，不要求共享端点。考虑

$$
t=a*x,\quad y=b*t,\qquad r=d*x,\quad z=e*r.
$$

假设都定义且 $y\ne z$。则

$$
\boxed{\{x,t,y,r,z\}\cap E_s\ne\varnothing.}
$$

否则至多分别给这五个点各取一条直接命中 $U$ 的条带。每条都能通过 [十点重合规则](VoteClosure.lean) 接入，并且可以在同一分支中重放。此时

$$
a*x=b*y=t,\qquad d*x=e*z=r
$$

给出 $yx\parallel ab\parallel de\parallel zx$。同一步长的已认证箭头是部分单射，从 $y,z$ 到达同一个 $x$ 迫使 $y=z$。

对这一份分歧证据，至多需要五次直接接入，均只需命中原来的 $U$。没有先求最大闭包或假设外部点已经落在一条大曲线上。几何可靠性仍使用局部三次支撑、Bézout 的十点转移和光滑点群律。起点的局部支撑可由 [Seed.of_clean](VoteClosure.lean) 的非退化条件给出。若已认证前五列，相邻五列窗口共享十一点，故也可逐段认证整条链。

固定两个投影，$x\mapsto x,t,y,r,z$ 中的每一个坐标映射都是部分单射，因为每个单步乘法是部分对合。每个高成本点在每个位置上至多影响一个输入。故

$$
|\{x:F_{ab}(x)\ne F_{de}(x)\text{ 且均定义}\}|
\le5|E_s|\le\frac{45J}{8s}.
$$

见 [witness、pair_bound、uniform](ProjectionDisagreement.lean)。这与上一阶段只允许前三次运算留在闭包内部的反对票界有不同的适用范围。

## 3. 沿整条链求和

令 $U$ 为这条条带的区域，含两列各 $m$ 个伙伴和三行，共 $2m+3$ 点。由中心行和相邻行的三点线，

$$
u*q_{i+1}=p*q_i=r_i,
$$

故 $q_i\to q_{i+1}$ 均与 $u\to p$ 等步长。所有相邻比较共用**同一个** $E_{2m+3}$。因此

$$
\sum_i C_i
\le5(m-2)|E_{2m+3}|
\le\frac{45(m-2)}{8(2m+3)}J
\le\frac{45}{16}J.
$$

并且

$$
16\sum_i C_i+12960+4050H_4+990X\le4050D.
$$

这里允许一个坏点沿整条链反复出现。它能影响 $O(m)$ 次比较，成为坏点本身就需要 $\Omega(m)$ 的排列代价。两者相消给出线性总量。这是 [GLUING 第五节](GLUING.md) 所缺的方向。上述式子也解释了为何无需逐个分析相邻顺序翻转。

## 4. 同一置换控制所有位置

仅有相邻分歧的线性界时，抽象置换序列仍可能在中途整体换一次值。为了获得一个固定的 $T$，同时接入 $S\setminus E_{2m+3}$ 中的所有点。已有的 $u\to p$ 平移可延拓为保持 $S$ 的置换 $R$，取 $T=R^{-1}$。于是 $Tp=u\ne p$ 且 $Tq_{i+1}=q_i$。

对一次定义好的 $F_i(x)=y$，只要 $x,q_i*x,y$ 都不在高成本集内，就有 $Ry=x$。三个位置合计至多损失 $3|E_{2m+3}|$ 个输入。若 $h(a)=1+\deg_D(a)$，两次乘法未定义合计至多另损失 $h(q_i)+h(q_{i+1})$，因为第一步是部分单射。锚点互异，$\sum_{a\in S}h(a)=n+2D$。故总错误数 $L$ 满足

$$
16L\le27J+32(n+2D).
$$

连续原始票只要两个相邻投影均等于 $Tx$ 就成功，因此总失败数至多 $2L$。见 [column、sync、row、lost_le](ProjectionSync.lean)。这里的 $T$ 控制整行，但在未认证部分仍可有多种补全。

## 5. 扩张的另一个推论

这一节单独使用大闭包。设 $H$ 是任意有局部支撑的起点的最大闭包，$s=|H|$。由第一节，$S\setminus H\subseteq E_s$，否则还有直接接入。故

$$
8s(n-s)\le8s|E_s|\le9J\le810n-2592.
$$

这与 [CoarseTail 的外部乘积估计](../../Orchard/CoarseTail.lean) 具有相同的计数来源。这里计数的对象是按几何规则可以接入的原点。即使某个外部点恰巧在支撑曲线上，只要尚未进入闭包，它也必须支付代价。

由前一阶段 [active_step](VoteLocal.lean)，存在十三点起始区域使 $s>n/15$。当 $n\ge1800$ 时，$s\ge108$。若 $|E_s|\ge108$，则

$$
s|E_s|\ge108(s+|E_s|-108)\ge108(n-108),
$$

与上述预算冲突。因此 $|E_s|\le107$，闭包外至多 107 点。

任何 $m\ge57$ 的有效条带有 $2m+3\ge117$ 个不同区域点，至少十个已在 $H$ 内，整片区域可以接入。于是它自动获得支撑，并可在同一个 $H$ 上使用第二节的五位置估计。对任何两个位置至多有 $5\cdot107=535$ 个真实分歧输入。长度不足 57 的条带直接使用 $(m-2)n\le54n$ 即可。见 [common_core、incoming、every_long_run、every_run](ProjectionCore.lean)。

上一阶段由大曲线定理也可推出某条长链的粗线性界。新证明把主界落到单次分歧的五个点上，并且给出闭包可达性和对全部有效长条带的一致结论。它没有证明纯次序系统本身强制群律，也没有排除所有离群点。

## 复核

从仓库根目录运行。假设已有 Orchard 和 [上一阶段](GLUING.md) 的研究模块编译产物。

~~~powershell
foreach ($name in @('ProjectionOrder','ProjectionDisagreement','ProjectionSync','ProjectionCore')) {
    lake env lean -o ".lake/build/lib/lean/research/translation/$name.olean" "research/translation/$name.lean"
    if ($LASTEXITCODE -ne 0) { throw $name }
}
~~~

命名空间为 Orchard.RealRows.Projection。四个文件独立于项目顶层导入。没有使用果园最大值上界或逐规模枚举。
