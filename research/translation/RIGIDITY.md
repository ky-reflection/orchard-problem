# 强果园稳定性与第一段缺陷间隙

[完整分类](StrongOrchard.lean) · [删补计数](CosetRigidity.lean) · [较宽预算的几何归约](GapGeometry.lean) · [陪集选择](GapCoset.lean) · [首个间隙](DefectGap.lean)

## 两个分类定理

对有限实平面点集 $S$，令 $n=|S|$，$D=\binom n2-3t_3(S)$。这里 $t_3$ 只统计恰三点线。仓库中 **defects** 的定义与此等价，见 [pair_equation](../../Orchard/Budget.lean)。

以下称一个陪集为**闭陪集**，当它位于一条无直线分量的实射影三次曲线的光滑实点群上，且对取第三交点封闭，重合输入按切线处理。若群律的原点为拐点，这等价于 $B=p+K$，其中 $K$ 为有限子群且 $3p\in K$。对一般原点，三点和为 $\kappa$，条件写成 $\kappa-3p\in K$。不可约三次曲线可以有奇点，构型中的每一点都必须光滑。所有等式都用射影中的点判断，所以空位可以在原仿射图的无穷远线上。

**定理一**（[classification、complete_coset、defect_values](StrongOrchard.lean)）。若 $n\ge1800$，则

$$
D\le n\quad\Longleftrightarrow\quad S\text{ 恰为完整闭陪集}.
$$

没有外点或空位。对左侧条件下的构型，若 $3\nmid n$ 则 $D=n-1$，若 $3\mid n$ 则 $D=n-3$ 或 $D=n$。完整闭陪集本身满足 $D=n-F$，其中 $F$ 是其中满足 $3x=\kappa$ 的点数。

**定理二**（[first_interval_iff、second_band、defect_gap](DefectGap.lean)）。若 $n\ge50000$，则

$$
\begin{aligned}
2D\le3n &\iff S\text{ 是完整闭陪集，或从完整闭陪集恰好删去一点},\\
n<D\le 3n/2 &\iff S\text{ 是从完整闭陪集恰好删去一点的构型},\\
D &\le n\quad\text{或}\quad 2D\ge 3n-19.
\end{aligned}
$$

两个规模界是充分条件，未优化。定理二最后的不等式在下文给出的无限族上达到等号。这里只分类了前两段结构，没有断言间隙之后的每个整数都可达到。

## 1. 几何陪集在哪里

[上一阶段](ACTION.md) 的统一接口把群抽象为有限阿贝尔群，不能仅从其中的互异三点等价式断定未占用位置也有射影实现。内部构造保留了更多信息。

先由 [common_core](ProjectionCore.lean) 和 [Seed.cover](VoteClosure.lean) 取出支撑十三点闭包的三次曲线 $C$。令

$$
W=S\cap C_{\rm sm}(\mathbb R),\qquad k=|S\setminus W|\le107.
$$

这一步把已认证闭包扩大到全部光滑原点。然后在 $W$ 上重新使用 [regular_orbit](TranslationOrbit.lean)。环境群取真实的射影光滑点群，标签 $g$ 就是原点的射影嵌入，[label_rep](../../Orchard/StarGroup.lean) 保证了这一点。

若该定理选出的子群为 $K$、基点为 $p$，令 $B=g(p)+K$。保留部分恰为 $A=g(W)\cap B$。因此 $B\setminus A$ 每一个位置都是确实存在的射影光滑点，且均未被 $S$ 占用。基点缺陷度至多 2，而 $A$ 很大，在 $A$ 内有一条经过基点的恰三点线。这给出 $\kappa-3g(p)\in K$，使得整个陪集对第三交点封闭。形式化见 [saturated](CosetRigidity.lean)。

## 2. 一个同时消除两种例外的不等式

用 $a=|A|$、$e=n-a$、$r=|B\setminus A|$。$e$ 包括曲线上不属于陪集的光滑原点与曲线光滑部分之外的 $k$ 个点。

- 完整模型中的切线伴随点是 $\kappa-2x$，每个位置至多有四个原像，拐点至多三个。删去 $r$ 个位置后，仍有至少 $a-3-4r$ 对切线缺陷。每个空位还产生至少 $(a-r-4)/2$ 对互异的缺失补全。对应的六倍三点线计数界见 [card_completionPairs_deleted_le](../../Orchard/CosetDeletion.lean)。
- 对一个曲线光滑部分之外的点，经过它的非切割线由第三交点唯一确定。因此每个空位至多支持一条这种修复线。切线另计至多六条，见 [exterior_control](../../Orchard/StarProjection.lean) 与 [tangent_card_le_six](../../Orchard/Polar.lean)。这些引理已经处理了无穷远点与奇点。曲线上属于其他陪集的光滑原点不能补全两个保留点。
- 至少使用两个例外点的新三点线按例外点对支付。合并后的 [GroupModel.capacity](../../Orchard/Restore.lean) 只对 $k$ 收取弦与切线费用。将 $k$ 放宽到 $e$ 仍得到

$$
\boxed{2(D-n+3)\ge r(a-r-12)+2e(a-3r-e-18).}
$$

这是附件式 (3) 的整数形式，见 [penalty](CosetRigidity.lean)。当 $n\ge1800$，上述选取保证 $a\ge1691,\ e\le109,\ r\le252$。于是

$$
1427r+1616e\le 2(D-n+3)\le6,
$$

只能有 $e=r=0$。封闭性通过 [recenter](../../Orchard/ClosedCoset.lean) 转化成实际射影群中的有限子群陪集。证明没有调用果园阈值定理，也不需要新的仿射延拓定理。

## 3. 为什么较宽预算也能分类

不能把上一阶段依赖 $D\le n$ 的闭包估计直接用在 $2D\le3n$ 上。这里重新建立了两个粗估计。

1. [GapGeometry](GapGeometry.lean)。Melchior 不等式和高重线代价保证至少 $n/7$ 个点不在四点或更高重直线上。结合排列预算，可选到一个这样的中心，其代价至多 405。它的保留条带不超过 50 条，且至少一条有 $n/60$ 个伙伴。最长直线点数小于 $n/120$，所以这条带存在一条不含直线分量的三次支撑。由外部乘积估计，某条无直线分量三次曲线的光滑部分至多漏 200 个原点。
2. [GapCoset](GapCoset.lean)。令 $M=g(W)$，$m=|M|\ge49800$。有序缺失补全数不超过 $205m$。若平移在 $M$ 上丢失 $l$ 个点，[矩形计数](../../Orchard/SmoothTranslation.lean) 给出 $l(m-l)\le205m$。因此 $l\le250$ 或 $m-l\le250$。小损失平移组成有限子群，选择一个低缺失度的基点后得到闭陪集，满足 $|M\setminus B|\le250$、$|B\setminus M|\le300$。

这些界给出 $e\le450,\ r\le300$。代回同一条删补不等式，在 $2D\le3n$ 下先得 $e=0$，再得 $r\le1$。当 $r=1$，直接代回便有 $2D\ge3n-19$。

## 4. 单空位恒等式与常数 19

设 $A=B\setminus\{h\}$，此处 $|A|=n$。令 $q$ 为 $3h\ne\kappa$ 的指示数，$t$ 为满足 $\kappa-2x=h$ 的保留点数，$f$ 为保留拐点数。精确恒等式是

$$
2D=3n-q-3t-2f,\qquad q\le1,\quad t\le4,\quad f\le3.
$$

Lean 的 [one_hole_identity](DefectGap.lean) 用空位单点集上的缺失补全数表示 $q$，用失去切线伴随点的保留点数表示 $t$。这也给出了单空位构型必有 $2D\le3n$ 的逆向证明。

**等号构造。** 取有两个实连通分支的椭圆曲线，例如 $y^2=x^3-x$，以无穷远拐点为零元。实点群同构于 $\mathbb R/\mathbb Z\times\mathbb Z/2$，见 [Green–Tao，定理 2.5](https://arxiv.org/pdf/1208.4714#page=16)。取其中的子群

$$
B\simeq\mathbb Z/(6m)\times\mathbb Z/2,\qquad m\ge2,
$$

删去 $h=(2,0)$。有 $3h=(6,0)\ne0$，三个拐点都保留。方程 $-2x=h$ 在第一分量有两个解，在第二分量任意，故有四个保留解。得到 $q=1,t=4,f=3$。选择一条避开有限构型的无穷远线转入仿射平面，不改变共线关系。于是

$$
n=12m-1,\qquad 2D=3n-19.
$$

所以常数 19 不能在对所有充分大规模成立的统一界中缩小。Lean 证明见 [sharp_nineteen](SpectrumResults.lean)。形式化中从实弧上的加法公式直接构造有限子群，未调用实点群的拓扑分类。

## 5. 与既有工作的关系

[Green–Tao 第 9 节](https://arxiv.org/pdf/1208.4714#page=59) 已在充分大规模的果园证明中使用小缺陷、接近陪集、再消除例外点的路线。这里不主张首次发现渐近完整陪集分类。此次结果的具体内容是两个显式规模的形式化分类、统一删补不等式与第一段间隙。并未完成针对常数 19 或单空位分类的文献优先权检索。

## 复核

在已编译前序研究依赖的仓库根目录运行。定理命名空间为 Orchard.RealRows.Rigidity。

~~~powershell
foreach ($name in @('CosetRigidity','StrongOrchard','GapGeometry','GapCoset','DefectGap')) {
    lake env lean -o ".lake/build/lib/lean/research/translation/$name.olean" "research/translation/$name.lean"
    if ($LASTEXITCODE -ne 0) { throw $name }
}
~~~
