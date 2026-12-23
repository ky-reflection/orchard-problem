# 整数碰撞与任意计数解码器的精确阈值

[有限碰撞](CollisionPair.lean) · [临界序列](CollisionLimit.lean) · [任意函数失败](CollisionDecoder.lean) · [全部正尺度](ExactCollision.lean) · [上一阶段的谱带](CRITICAL_BAND.md)

对有限实平面点集 $S$，令 $n=|S|$，$t_3$ 只计恰好含三个点的直线，$D=\binom n2-3t_3$。规范母陪集为 $B$，权重为 $|B\setminus S|+2|S\setminus B|$。母点集按标准化射影坐标比较，包含无穷远点。[解码半径](SharpRecovery.lean) 使用严格不等式 $3|S\triangle B|<n$。本页 Lean 名称位于 Orchard.RealRows.TheoremC.Spectrum.Collision。

## 主结论

固定 $\lambda>0$。要求一个函数 $F:\mathbb N^2\to\mathbb Z$ 在每一列 $n\to\infty,\ 2D/n^{3/2}\to\lambda$ 的实点集上，最终满足 $F(n,t_3)=w(S)$。则

$$
\boxed{\text{存在这样的 }F\quad\Longleftrightarrow\quad\lambda<1.}
$$

[decoder_threshold](ExactCollision.lean) 对 $F$ 没有连续性、可计算性或公式形式的要求。正方向由[中心修正公式](BandReadout.lean)给出，负方向使用同样两个整数输入上的不同正确答案。即使允许每个尺度单独选择函数也无法绕过该结论。这里的失败指无法对所有序列保证最终正确，单个构型仍有唯一的几何模型。

## 两列纯删除构型

给定整数 $k\ge3$，设

$$
w=6k,\quad n=w(w+1),\quad j=k+1,\quad a=2j+1.
$$

在循环群 $G$ 中用 $-(x+y)$ 补全一对标签。写 $R$ 为空位，$X=G\setminus R$。下列四项均可在 [Counts](CollisionKernel.lean) 中直接核对。

| 项目 | 定义 | 第一组 | 第二组 |
| --- | --- | ---: | ---: |
| $r$ | 空位数 | $w$ | $w+1$ |
| $q$ | $R^2$ 内补点不在 $R$ 的有序对数，包含对角 | $0$ | $(w+1)^2-6j$ |
| $t$ | $X$ 内满足 $-2x\in R$ 的点数 | $w$ | $w+1$ |
| $f$ | $X$ 中满足 $3x=0$ 的拐点数 | $0$ | $1$ |

[transport 与 realize](CollisionChart.lean) 将这三项修正量传到真实曲线，使用 [retained_identity](QuantizedEdits.lean) 的零外点情形得到

$$
2D+q+3t+2f=(r+2)n.
$$

### 第一组

$G_1=\mathbb Z/(w(w+2))$，$R_1$ 是向模 $w+2$ 的投影的核。每条纤维有 $w$ 个元素。核封闭，所以 $q_1=0$。在商群中，恰有一个非零标签 $(w+2)/2$ 倍二为零，故 $t_1=w$。因 $3\nmid w+2$，所有三阶挠点都在核内，$f_1=0$。见 [subgroup](CollisionKernel.lean)。

### 第二组

$G_2=\mathbb Z/((w+1)^2)$，令 $r=w+1$，$b=-a$，并取

$$
P=\{1,\ldots,r\}\setminus\{2a\},\qquad R_2=P\cup\{b\}.
$$

$k\ge3$ 保证 $2a\le r$，同时 $3r<|G_2|$。所以 $b$ 与所有正标签不同，零元留在 $X$。三个正标签之和不可能模群阶为零。两个 $b$ 需要补点 $2a$，已被移出空位集；三个 $b$ 也不可能求和为零。余下的内部零和关系恰为

$$
b+x+y=0,\qquad x,y\in P,\qquad x+y=a.
$$

这里的最后一个等式是普通整数等式。$a$ 为奇数，故 $x\ne y$。两个正标签都小于 $a$，不会命中移去的 $2a$。[pattern](CollisionPattern.lean) 同时排除了所有自切向补全。

按第一坐标统计成功的有序对。第一坐标为 $b$ 的一行有 $a-1$ 项；第一坐标为 $x\in\{1,\dots,a-1\}$ 时恰有两个选择 $b,a-x$。其余行为空。于是成功总数为 $3(a-1)=6j$，见 [successes](CollisionRows.lean)。

由于群阶为奇数，$x\mapsto-2x$ 是双射，且空位没有内部切向补全。因此每个空位都有唯一的保留点指向它。又因群阶与 3 互素，唯一拐点是零元，确实被保留。这给出 $t_2=r$ 和 $f_2=1$。

### 同一实仿射图与精确计数

两组都使用已有的实三次曲线 Lemniscate.curve 和同一个仿射图。第一组用 [arc_embedding](RealSubgroups.lean)，映到无穷远点的零标签已经删除。第二组必须保留零标签，因而使用 [Nested.shifted](NestedCosets.lean) 的第二坐标为零的层。这是以群外拐点平移的循环陪集，仍保持补全运算，全部母点都在仿射图内。

第一组的总修正量为 $3w$。第二组利用 $6j=w+6$ 得到

$$
(w+1)^2-6j+3(w+1)+2=n+3w.
$$

两组保留点数都是 $n$，且 $3(w+1)<n$。唯一恢复半径给出真实规范权重 $w,w+1$。[exact_pair](CollisionPair.lean) 对每个 $k\ge3$ 证明

$$
2D_1=2D_2=(w+2)n-3w,\qquad t_3(S)=t_3(T).
$$

例如 $k=3$ 给出 $n=342,\ D=3393,\ t_3=18306$，权重分别为 18 和 19。这是该族的首项，没有断言它是最小碰撞。

## 从碰撞到不可恢复性

因为 $w/\sqrt{w(w+1)}\to1$，上式给出 $D/n^{3/2}\to1/2$。[collisions](CollisionLimit.lean) 在选择解码器之前就给出两列点集。对给定 $F$，若其输出等于第一列的权重就选择第二列，否则选择第一列。每项的观测完全相同，规范权重相差一。所以 [always_wrong](CollisionDecoder.lean) 在临界点给出逐项都错的纯删除序列。

对任意更大的固定 $\lambda$，在两列中分别添加同样数量的外点

$$
m=\left\lfloor\frac{\lambda-1}{2}\sqrt n\right\rfloor.
$$

[fresh 与 extend](CollisionExtend.lean) 逐点避开母点集和已有点对的全部连线。取一条避开已有点和仿射母点的竖线，其上只需排除有限个高度。每次插入都保持 $t_3$，使模型代价增加 2。由于 $m=O(\sqrt n)$，最终两个模型都仍在唯一解码半径内。新点数为 $n+m$，两个规范权重为 $w+2m$ 和 $w+1+2m$。

[all_scales](ExactCollision.lean) 证明新权重除以 $\sqrt{n+m}$ 趋于 $\lambda$，再由[临界带外侧界](BandOffsets.lean)得到 $2D'/(n+m)^{3/2}\to\lambda$。两个输入整数在每一项都仍然相同。结论只要求存在这些碰撞序列，没有断言任意指定的点数序列都存在精确碰撞。

## 完整直线重数分布

[profile_pairs](MultiplicityCollision.lean#L61) 证明，对每个固定 $\lambda\ge1$，存在两列真实构型，点数逐项相同并趋于无穷，$2D/n^{3/2}\to\lambda$。每一项中两组都无四点共线，所有 $k\ge2$ 的 $t_k$ 相同，权重相差一。有限前缀在构造两列时已经移去。

纯删除构型的母曲线没有直线分量，每条直线至多含三个保留点。安全插入避开已有点对连线，因而不会产生四点线。此时 $t_2+3t_3=\binom n2$，所以两组的普通线数量也相同。首例的完整分布见 [example_342](MultiplicityCollision.lean#L123)。

[profile_failure](MultiplicityCollision.lean#L86) 允许任意函数读取 $n$ 和定义域为 $\{k\in\mathbb N:k\ge2\}$ 的整个重数分布函数。对每个这样的解码器，都能逐项选出使其每次答错的构型。[profile_threshold](MultiplicityCollision.lean#L111) 给出的普遍最终正确条件仍是 $\lambda<1$。完整重数分布不包含标号点线关联数据。

## 复核

~~~lean
import research.translation.ExactCollision
open Orchard.RealRows.TheoremC.Spectrum.Collision
#check @exact_pair
#check @collisions
#check @always_wrong
#check @decoder_threshold
#print axioms exact_pair
#print axioms no_decoder
#print axioms decoder_threshold
~~~

[下游审计](../../scripts/verify_theorem_c.py) 用原始的实点、恰三点线数、射影母点集和开球解码重新检查输入与结论。[复现指南](../../docs/REPRODUCIBILITY.md) 说明如何构建和重放内核检查。
