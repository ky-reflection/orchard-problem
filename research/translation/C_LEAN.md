# 候选 C 的 Lean 验收记录

**尚无无条件的 C。** 如果没有一个无额外前提、类型直接是 Statement 的证明项，就不能把 C 列为已证明。所有纸面推导，包括此前的 AI 复核，均按候选论证处理。下列进度只认 Lean 实际验证的声明。

[精确目标](TheoremCTail.lean) · [第二种表述及等价证明](CStatementAudit.lean) · [条件性主定理](TheoremC.lean) · [分支次序路线](CBranches.lean) · [验证脚本](../../scripts/verify_theorem_c.py)

## 如何复核

在仓库根目录使用锁定的 Lean 和 Mathlib 依赖运行

~~~sh
lake build OrchardSpectrum
python -B scripts/verify_theorem_c.py
python -B scripts/audit_formalization.py
~~~

第二条命令单独构建 C 的依赖树，检查本仓库源码闭包，再启动新的 Lean 进程打印目标、检查条件性入口的类型、查询关键声明的公理依赖。脚本会拒绝缺失的报告或白名单外的公理。最后一项通过也只说明条件性证明可信。普通命题参数不会出现在公理列表中，必须同时读类型。

**本轮实测。** 在 9554c9b 上开发，主工作区的 OrchardSpectrum 构建通过。另建无本仓库构建产物的源码目录，复用锁定的外部包及 Mathlib 缓存，从头构建 C 入口。两边的 331 个本地依赖源码逐字节一致。两边独立导入检查均通过 30 项声明，公理依赖只见 propext、Classical.choice、Quot.sound。大指数触发 Lean 的常量求值阈值警告，幂次关系仍由内核检查。没有在干净目录重新编译整个 Mathlib。

~~~lean
import research.translation.CStatementAudit
open Orchard.RealRows.TheoremC

#print Statement
#print Direct
#check statement_iff_direct
#check conditional_C
#check conditional_via_branches
#print axioms conditional_via_branches
~~~

## 1. 最终目标的语义

[Statement](TheoremCTail.lean) 是一个命题定义。它要求存在统一自然数 $N$，对每个至少含 $N$ 个点的实平面有限点集 $S$，令 $n=|S|$，若
$$
D^{10000}\le n^{15001},
$$
则存在完整封闭陪集 $B$，满足
$$
|S\triangle B|\le1254\max(1,\lceil D/n\rceil).
$$
非负数上取一万次幂保持次序，$15001/10000=3/2+1/10000$。Lean 入口全程用整数幂，未用浮点近似。另一个独立表达式 [Direct](CStatementAudit.lean) 由以下几项给出。

| 核对点 | 已完成的形式化检查 |
| --- | --- |
| 缺陷 | defect_exact 证明 $\binom n2=3t_3+D$，其中 $t_3$ 直接计恰有三点的直线。自然数减法不会截掉负误差 |
| 预算 | ceiling 对正 $n$、正整数 $b$ 证明 budget $\le b$ 当且仅当 $D\le bn$。Direct 对每个这样的 $b$ 要求误差界 |
| 陪集 | parent_iff 把非空群补全封闭等价地改写为对任意两点的弦切补全封闭，包含重复点。群实现见 [StarGroup](../../Orchard/StarGroup.lean)，有限闭集是陪集见 [recenter](../../Orchard/ClosedCoset.lean) |
| 比较对象 | 原点用 $(x,y,1)$，陪集用规范化光滑射影点。原点集与陪集均比较完整集合，曲线外点、奇点和无穷远空位没有被丢弃 |
| 对称差 | 两个差集不交，difference 证明并集基数等于两个差集基数之和 |
| 全称量词 | statement_iff_direct 双向证明两种表述等价。正规模的要求通过把起点增大一处理，起点始终独立于 $S$ |

两种陈述共享仓库的点、直线、三次曲线和弦切运算定义。这个等价证明不能代替对这些基础定义的审查。Direct 同样使用整数幂，分数指数只在上面的语义说明中出现。

## 2. 已经编译的证明

| 对象 | Lean 实际给出的保证 |
| --- | --- |
| [FiniteAdditive](FiniteAdditive.lean) | obstruction 对 $N\ge200$ 的互异正实标签证明 $N^2<50000$ 乘以有序漏配数。无序漏配严格超过 $N^2/100000$。用全排列对称、第三点唯一、加法关系描述已选三元组 |
| [AxisSync](AxisSync.lean) | split_axes 从 Valid 和 TwoLines 得整串分轴。View.row_bases 确定偏移中心对。synchronize 对三个各自独立的内列见证给出唯一的三轴和整带对齐 |
| [SparseGrid](SparseGrid.lean) | extract 在简单二分图上证明 $Z^4\le P^6 Z_2$。输入边数正，两侧基数均至多 $P$。$Z_2$ 是第一次保留的列与第二次保留的行之间的真实边数 |
| [TheoremCTail](TheoremCTail.lean) | size 从原指数得到 $30000b\le n$，input 取原排列见证。recover 在一条合格三次曲线覆盖至少一半原点后，证明完整的 $1254b$ 界。未调用要求 $10^7b^2\le n$ 的支撑恢复定理 |
| [CPrune](CPrune.lean) | small、Interior.reduce、clean_loss、short_cost、scale 计入曲线分类、重叠、全组删除、短带、端列和整数幂。对同一覆盖对不重复乘中心数 |
| [VerticalSteps](VerticalSteps.lean) | 在同一坐标图中给定每点一个正步长，邻列共线推出归一化向量的带符号关系 |
| [VectorGap](VectorGap.lean) | 利用 exists_chart 同时避开向量及两向量和差的零点，转为互异正实标签。label_gap 将原点集上的恰三点组送进加法引理，保持漏配上界 |
| [TheoremC](TheoremC.lean) | coordinate、trimmed、big_grid 和 conditional_C 串起上述结果，保留四个显式参数 |

**有限加法证明的区别。** Lean 直接保留最大值 $v$，用 $5x<2v$、$5x>3v$ 分段。清除漏配过多的行后，将对角线也计入每行的损失。取低段中最大的 $\lfloor |H|/2\rfloor$ 个标签组成上段差值集，用该集的秩和统一限制高段实际匹配容量。最小高段点对应的差恰等于当前标签时另加一个名额。这个证明不依赖旧文中的弱极限分析。

## 3. 四项剩余证明义务

当前主入口类型为

~~~lean
conditional_C :
  ConicGoal → IncidenceGoal → PencilGoal → GridGoal → Statement

conditional_via_branches :
  ConicGoal → BranchGoal → PencilGoal → GridGoal → Statement
~~~

第二个入口只替换第一个入口的关联前提。两个入口都需要四个证明。原始四项均在充分大、原缺陷范围、原排列见证以及尚无半数三次支撑的条件下使用，具体量词见 [EventuallyOn](TheoremC.lean)。替换用的 BranchGoal 是独立的普遍几何命题。

1. **ConicGoal** 要证每个无直线分量二次支撑至多含 $n/4$ 个原点。已有乘积界不能排除大分支。尚缺投影对合的实参数化、循环次序计数与非恒等乘积的表示重数界。
2. **IncidenceGoal** 只要求指定窗口内的富支撑所覆盖的有序点对并集大小至多 $n^2/2000000$，对角项也计入。下节给出已形式化的替代归约。
3. **PencilGoal** 从几乎满配且已同步的系统得到跨束重叠证书或一个全局竖直模型。尚需从真实三角室推出方向连续、用固定点控制非并发与小线束、在同束内统一邻点，再构造跨束交点图或全局步长。Overlap 要求给出由一行一列的邻居得到的实际格点表示。仅有一张大二分图无法自动给出射影换图。
4. **GridGoal** 排除实际可逆射影换图下，$K^{5000}\le n^{2502}$ 的格框内出现 $M^{10000}\ge n^{9745}$ 个原点。需证明覆盖角块、直线远近分离和非线性格点界。这里允许格框略大、点数略少以吸收原稿隐常数。原稿本身的严格幂节省仍须在新窗口下复核。

**损失接口。** 计数单位为原始有序点对。trimmed 给 $200000\,u(T)\le n^2$，其中 $u$ 计漏配。PencilGoal 的竖直分支要满足 $100000\,u(U)\le100000\,u(T)+n^2$。这给 $50000\,u(U)\le 3n^2/4$，与 vector_gap 矛盾。主入口没有把待证的图形排除或全局步长唯一性写进最终结论的定义。

## 4. 不调用一般 Pach–Sharir 定理的条件性路线

主证明实际消费的关联输入是 [RichPair](CPrune.lean) 的并集估计。它仅涉及满足
$$
n^{2499}\le |X|^{5000},\qquad |X|\le203b
$$
的不同无直线分量二次或三次支撑在 $S$ 上的迹 $X$。不要求给出任意点数、曲线数下的最优关联公式。以下是分层的充分条件，无须同时证明每个接口。

| 从上游到下游 | 已由 Lean 检查的内容 |
| --- | --- |
| [Branches → Orders](CBranches.lean) | 用 [Wiring.rank_lt](../../Orchard/WiringEnumeration.lean) 和固定分支编号处理同高点。一次读取的分支在严格排名中形成一个区间。覆盖每个真实关联，并按每条分支的实际命中数限制总读取量 |
| [Orders → Ranking](COrders.lean) | 累计每对轨迹的次序翻转数。单条轨迹的名次变化不超过涉及它的累计翻转数 |
| [Ranking → Sweep](CRanking.lean) | 以 $q^{510}$ 为排名带宽和累计移动分段宽度，按带号、时间重排事件，保留真正发生的覆盖。原始事件总数至多 $q^{1001}$，拆分后至多 $q^{1002}$ |
| [Sweep → Schedule](CSweep.lean) | 同一移动分段内至多跨一个带宽。按轨迹、移动分段、带号奇偶编码区间，区间条数至多 $q^{1474}$，任一时刻最多 $q^{511}$ 条活动区间 |
| [Schedule → Blocks](CIntervals.lean) | 把事件每 $q^{30}$ 个一组，每块只需考虑块首活动的区间及在块内开始的区间 |
| [Blocks → IncidenceGoal](CIncidence.lean) | 支撑两两交至多九点。一个块中访问十点或更多的每条曲线可注入不同十元子集。其余访问每条至多九点。通过块总数、总访问量和整数幂比较，得到所需点对预算 |

最后一段取整数 $q$ 使 $q^{1000}\le n\le q^{1001}$。若合格迹至少有 $q^{990}$ 个，只选其中恰好 $q^{990}$ 个。每个迹含 $[q^{499},q^{503}]$ 个点，故总关联至少 $q^{1489}$。区间计数给总关联至多 $9q^{1485}+q^{1303}$。Lean 已证明两者冲突，并将剩余迹的有序点对并集估计接入主定理。整个过程没有枚举真实构型。

### 仍待证明的分支接口

BranchGoal 需要为任意有限的真实支撑迹族构造 Branches。总分支数至多为迹数的 1000 倍，任意两条分支按固定编号打破同高平局后，相对次序在任意有限前缀内至多改变 1000 次。每个采样点最多使用一次，命中必须真实，所有点曲线关联都要被命中。不预设所需关联估计。

**下述仅为构造计划。** 选一次通用仿射换图，使原点横坐标互异，各非常数方程关于纵坐标的最高项系数非零。把每条曲线按竖直临界值分段，在普通区间按实根顺序分支，在临界值单独建立单点分支。非活动分支放在所有采样值之外。不同支撑的连续根分支交换次序需要交点，另计进入和离开活动域、经过等高点、同一支撑多支的代价。最后一个时刻之后必须冻结次序，因为 crossings 量化到任意前缀。

需要逐项核验次数下降、空迹、实孤立点、重根、临界纤维以及同高时的两次翻转。仓库已有低次交点上界与有限排序，尚无上述分支构造的 Lean 证明。仅凭任意两条迹共点至多九个，不能推断它们在样本之间没有换序。这里最重要的剩余信息是支撑在整个实平面上的交数和根的连续性。

## 5. 验收边界与后续工作量

以下估计按需要独立构建的引理组划分，不是完成日期。

| 剩余项 | 预估工作量 | 可以单独验收的里程碑 |
| --- | --- | --- |
| ConicGoal | 大，约 3–4 组 | 弦对合参数化、保序三点窗、迹零矩阵与重数、预算拼接 |
| BranchGoal | 大，约 4–5 组 | 通用换图、临界纤维、根序连续、全平面交数到翻转、拼装 Branches |
| PencilGoal | 最大，约 6–9 组 | 相邻性、轴上射影变换、固定点图、并发化、等差段、重叠提取、单束步长及损失 |
| GridGoal | 大，约 4–6 组 | 支撑换图、方向分块、非线性格点、远近直线、参数合并 |

格框窗口调整后的指数复算仅作后续形式化提示。用 $K\le n^{0.5004}$ 和 $M\ge n^{0.9745}$，便宜中心代价至多 $90n^{0.5256}$。原候选格点估计的三项指数为 $0.92592,0.90072,0.80064$，均小于 $0.9745$。Overlap 所需的子图规模下界留有从 $0.9746$ 到 $0.9745$ 的吸收空间。这些比较不证明格点引理或线束引理。

最终通过的条件是得到一个没有未决参数的 Statement 证明，并从干净源码导入该证明检查公理。当前入口没有这样的声明。
