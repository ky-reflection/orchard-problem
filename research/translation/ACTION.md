# 从局部箭头恢复有限阿贝尔群与近似作用

[主定理](OrchardAction.lean) · [群的构造](TranslationGroup.lean) · [主轨道](TranslationOrbit.lean) · [交换与复合](TranslationAction.lean) · [投票读出加法](TranslationDecode.lean) · [起点相容性](TranslationCanonical.lean) · [上一阶段](PROJECTION.md)

## 结论与适用范围

设 $S$ 为实仿射平面上 $n$ 个互异点，$D=\binom n2-3t_3$。对只在恰三点线上定义的运算 $x*y$，所有三点线都相对于整个 $S$ 判断。记 $d_S(F,G)$ 为 $S$ 上使 $F(x)\ne G(x)$ 的输入数。

**主定理**（Lean 的 Orchard.RealRows.Translations.orchard_action）。若 $n\ge1800,\ D\le n$，有一个十三点起始区域，其关联闭包 $W$ 至多漏掉 107 点。存在一个有限阿贝尔群 $K$，一族保持 $S$ 的置换 $T_h$，以及每个群元素的一对代表点 $R_h$。这些对象一次选定，对所有 $h,k\in K$ 同时满足

$$
\begin{aligned}
n-109&\le |K|\le n+252,\qquad T_0=\mathrm{id},\\
d_S(T_k\circ T_h,T_{h+k})&\le440,\\
d_S(T_k\circ T_h,T_h\circ T_k)&\le660,\\
h\ne k\quad&\Longrightarrow\quad d_S(T_h,T_k)\ge n-547.
\end{aligned}
$$

因此在归一化 Hamming 距离下，乘法误差和交换误差都是一致的 $O(1/n)$，不同元素的距离趋于 1。误差界逐对成立，出错的输入集合可以随步长改变。

还有更具体的结构。存在 $A\subseteq S$、单射 $f:A\to K$ 和 $c\in K$，满足

$$
|S\setminus A|\le109,\qquad |K\setminus f(A)|\le252.
$$

- 对 $x,y\in A$，若 $f(y)=f(x)+h$，就有 $T_hx=y$。
- 对 $A$ 中互异的 $x,y,z$，有 $\mathrm{Collinear}(x,y,z)\iff f(x)+f(y)+f(z)=c$。

从而可以在删去至多 109 个点、补入至多 252 个抽象位置后，以 $K$ 对自身的正规平移作用精确延拓所有保留端点间的平移。补入的位置没有指定新的实平面坐标。共线判据没有假设所在直线不含 $A$ 外的原点。$T_h$ 在整个原点集上只保证近似乘法，不能据此断言原集合上已有精确作用。

## 1. 从大定义域到封闭的步长集合

[上一阶段的共同闭包](ProjectionCore.lean) 提供 $W$。局部支撑及十点转移赋予 $W$ 一个注入的群标签 $g:W\to G$，共线条件为三标签之和等于 $\kappa$。证明允许 $G$ 无限。这里用到此前的实几何闭包结果，没有假定输入已附带标签。记 $m=|W|$，$d(a)$ 为原点 $a$ 的缺陷度。

对 $\delta\in G$ 定义

$$
U_\delta=\{x\in W:g(x)+\delta\in g(W)\},\qquad
K=\{\delta:2|U_\delta|>n\}.
$$

判据里的分母是全部 $n$ 个原点。要证明这个门槛给出群，关键在于大定义域会自动扩大。

若 $g(b)-g(a)=\delta$，两次恰三点运算 $a*(b*x)$ 在内部完成时给出 $g(x)+\delta$。固定一个锚点，至多有 $1+d(a)+107$ 个内部输入因对角、缺陷或第三点在外而损失。用部分对合的单射性得到

$$
m-|U_\delta|\le216+d(a)+d(b).
$$

另一方面，沿所有实现 $\delta$ 的有向点对对两端缺陷度求和，每点在每一侧至多出现一次，故总和至多 $4D\le4n$。于是

1. 若 $|U_\delta|>n/2$，可先选到 $d(a)+d(b)\le7$，故 $|U_\delta|\ge n-330$。
2. 因 $5(n-330)>4n$，再选一次可得到 $d(a)+d(b)\le4$。于是 $m-|U_\delta|\le220$。

反过来，$W$ 内每一对缺陷度之和至多 4 的点也给出 $K$ 中的步长。下文称这样的有向点对为合格代表，允许两端相同。

若 $h,k\in K$，把 $U_h$ 平移到 $W$ 内，与 $U_k$ 求交。至少有 $m-440>n/2$ 个起点可以连走这两步，故 $h+k\in K$。反向和零步显然成立。每个群元素来自有限个点对之一，故群有限。见 [cheap、dense、add_popular 和 finite](TranslationGroup.lean)。

## 2. 为什么近似交换

在所有实际存在的箭头 $x\mapsto y$ 上要求 $T_hx=y$。这些箭头组成部分单射，任意补成 $W$ 上置换，固定 $W$ 外的点。设 $B_h=W\setminus U_h$，则 $|B_h|\le220$。

只要 $x\in W$ 同时避开 $B_h$ 和 $B_{h+k}$，$g(x)+h$ 与 $g(x)+h+k$ 都已出现。它们之间的第二步必定被 $T_k$ 保留，故

$$
T_kT_h x=T_{h+k}x.
$$

两种执行顺序共享终点条件，所以交换失败只可能出现在

$$
B_h\cup B_k\cup B_{h+k}.
$$

这给出 $440$ 和 $660$。若 $h\ne k$，在 $U_h\cap U_k$ 上两者一定不同，故分离下界为 $n-107-440$。见 [path、product、commute 和 separated](TranslationAction.lean)。

## 3. 为什么几乎是一个正规轨道

取缺陷度至多 2 的原点 $p\in W$，它可用零步的合格代表得到。令 $A=\{x\in W:g(x)-g(p)\in K\}$。

定义域还可再作一次提升。若 $33|U_\delta|>4n$，可选缺陷度之和至多 32 的代表，从而 $|U_\delta|\ge n-355>n/2$。若 $x\in W\setminus A$，则对 $\delta=g(x)-g(p)$，有

$$
n-325-d(x)\le |U_\delta|\le4n/33.
$$

在适用范围内，这迫使 $3d(x)>2n$。由 $\sum d\le2n$ 得 $|W\setminus A|\le2$。

写 $f(x)=g(x)-g(p)$，$r=|K\setminus f(A)|$。每个已出现的位置与一个空位之间有唯一平移。对给定 $h$，这样的起点一定属于 $B_h$。因此

$$
|A|r\le220|K|=220(|A|+r).
$$

由 $|A|\ge1691$ 得 $r\le252$。这一步使用了仓库 [SmoothCoset](../../Orchard/SmoothCoset.lean) 中按平移数空位的思想。见 [regular_orbit](TranslationOrbit.lean)。

$A$ 内存在经过 $p$ 的恰三点线，因为 $p$ 的缺陷度至多 2，而 $S\setminus A$ 至多 109 点。该线三个点的坐标之和给出 $c=\kappa-3g(p)\in K$，由此所有保留点上的共线判据都能写在有限群 $K$ 内。详见 [coordinates](OrchardAction.lean)。

还有一个局部判据。若一个步长已在 $W$ 中认证至少五个不同输入，就有一条箭头的两端都在 $A$ 中，因为至多两个起点和两个终点能落在 $W\setminus A$。故该步长属于 $K$，其所有已认证箭头同时由某个 $T_h$ 延拓。这里计数的是不同输入，不能把同一输入的五张票作五个输入。

## 4. 不读取标签的加法判据

对合格代表 $P=(a,b)$，规定

$$
L_P(x)=a*(b*x).
$$

这里先用第二个锚点。方向是 $g(b)-g(a)$。投票人 $x\in S$ 支持 $P+Q=R$，当且仅当三次复合所需的乘法全部有定义，且

$$
L_Q(L_P(x))=L_R(x).
$$

计算这个谓词时只读取原始恰三点线。票源和中间点无须先通过 $W$ 的筛选。分母为 $n$，弃权不计支持。记支持数为 $N(P,Q,R)$。若 $\delta(P)=g(b)-g(a)$，则

$$
\begin{aligned}
\delta(P)+\delta(Q)=\delta(R)&\Longrightarrow N\ge n-767,\\
\delta(P)+\delta(Q)\ne\delta(R)&\Longrightarrow N\le767.
\end{aligned}
$$

**证明。** 一条合格代表的两次乘法都留在 $W$ 内的输入至少有 $m-220$ 个。在 $W$ 上取第一步的置换补全，将第二步的失败集拉回，仍至多 220 个。三步合计至多损失 660 个，另有至多 107 个外部输入。在其余点上，群标签单射保证投票结果与加法关系等价。原始乘法的唯一性排除了同一输入在外部另选结果的可能。见 [decode 和 majority_sum](TranslationDecode.lean)。

由 $n\ge1800$，严格多数恰好恢复加法。可以取任意合格对角代表 $O=(p,p)$，用 $P+O=Q$ 的多数测试判等。两个合格代表相等也等价于此前的可推导关系 $P\parallel Q$，见 **same_step**。这样得到的合格代表等价类及其加法表完全由关联数据决定。这里给出的是结构定理和判定方法，未逐项生成群表。

对每个合格代表 $P=(a,b)$，旧的单目标投票 $(b*(a*x))*(x*z)$ 也仍然适用。在至少 $n-368$ 个目标 $z$ 上，超过全体 $n$ 人一半的票支持 $T_{\delta(P)}z$。这个断言与上面的群加法投票使用不同的测试，见 **ballot_support** 与 [amplify](VoteMajority.lean)。

## 5. 换一个起点会发生什么

存在一个共同的原点集 $B$，$|S\setminus B|\le107$，包含在每个已经扩张到至少 108 点的合格闭包中。固定同一份实排列预算，令 $j_x$ 为原点的条带代价，取

$$
B=\{x\in S:9j_x<8(n-107)\}.
$$

由 [上一阶段的闭包二分](ProjectionCore.lean)，这些闭包均至少有 $n-107$ 点。若 $x\in B$ 在某个这样的闭包外，十点接入规则立即给出矛盾。由总代价界可得 $B$ 的补集至多 107 点。见 [universal_base](TranslationCanonical.lean)。

将任意一个闭包的群模型限制到 $B$。原来的每个多数步长在限制时至多丢掉 $2\cdot107$ 个箭头，故在 $B$ 中仍有至少 $n-541$ 个输入可实现。由提升引理，在 $B$ 中仍存在同一步长的合格代表。反过来，每个这样的共同代表在两个模型里都给出群元素。

因此，用共同代表配对产生唯一保持这些代表的群同构。判等可用共同的 $B$ 上的平行关系，加法由同一份原始多数票检验。对应置换无论怎样补全，都在至少 $n-327$ 个输入上一致。见 [canonical 和 compatible](TranslationCanonical.lean)。唯一性以保持共同代表为限定，群本身当然可能有别的自同构。

## 复核

入口为 Orchard.RealRows.Translations.orchard_action，完整断言见同文件中的 Recovery。仓库已有 [前一阶段](PROJECTION.md) 的编译产物时，在仓库根目录按顺序运行以下 PowerShell 命令。

~~~powershell
foreach ($name in @('TranslationGroup','TranslationOrbit','TranslationAction','TranslationDecode','TranslationCanonical','OrchardAction')) {
    lake env lean -o ".lake/build/lib/lean/research/translation/$name.olean" "research/translation/$name.lean"
    if ($LASTEXITCODE -ne 0) { throw $name }
}
~~~

本轮只在研究目录中增加模块。没有枚举点集、逐规模搜索或修改果园上界的正式阈值。几何前提依赖之前的实排列预算、局部三次支撑和闭包转移。当前并未证明对没有实几何支撑的任意部分 Steiner 三元系也能恢复这样的作用。
