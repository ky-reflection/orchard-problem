# 候选 C 的 Lean 验收记录

**C 尚未无条件通过。** 当前最短入口 [conditional_two](CConic.lean) 只需 PencilGoal 和 GridGoal。Lean 已证明 [incidence](CRealBranches.lean) 和 [conic_goal](CConic.lean)，两者都没有未决参数。 如果没有一个无额外前提、类型直接是 Statement 的证明项，就不能把 C 列为已证明。所有纸面推导，包括此前的 AI 复核，均按候选论证处理。下列进度只认 Lean 实际验证的声明。

[精确目标](TheoremCTail.lean) · [第二种表述及等价证明](CStatementAudit.lean) · [条件性主定理](TheoremC.lean) · [分支次序路线](CBranches.lean) · [验证脚本](../../scripts/verify_theorem_c.py)

## 如何复核

在仓库根目录使用锁定的 Lean 和 Mathlib 依赖运行

~~~sh
lake build OrchardSpectrum
python -B scripts/verify_theorem_c.py
python -B scripts/audit_formalization.py
~~~

第二条命令单独构建 C 的依赖树，检查本仓库源码闭包，再启动新的 Lean 进程打印目标、检查条件性入口的类型、查询关键声明的公理依赖。脚本会拒绝缺失的报告或白名单外的公理。最后一项通过也只说明条件性证明可信。普通命题参数不会出现在公理列表中，必须同时读类型。

**本轮实测。** 以 965bfc0 为起点，主工作区的 OrchardSpectrum 构建通过。另建无本仓库构建产物的源码目录，复用锁定的外部包及 Mathlib 缓存，从头构建 C 入口。两边的 342 个本地依赖源码逐字节一致。两边独立导入检查均通过 57 项声明，公理依赖只见 propext、Classical.choice、Quot.sound。大指数触发 Lean 的常量求值阈值警告，幂次关系仍由内核检查。没有在干净目录重新编译整个 Mathlib。

~~~lean
import research.translation.CStatementAudit
open Orchard.RealRows.TheoremC

#print Statement
#print Direct
#check statement_iff_direct
#check branch_goal
#check incidence
#check conic_goal
#check conditional_two
#print axioms conditional_two
#print axioms Support.lattice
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
| [TheoremC](TheoremC.lean) | coordinate、trimmed、big_grid 和 conditional_C 串起上述结果，为带四个参数的底层接口。见下文的两参数入口 |

**有限加法证明的区别。** Lean 直接保留最大值 $v$，用 $5x<2v$、$5x>3v$ 分段。清除漏配过多的行后，将对角线也计入每行的损失。取低段中最大的 $\lfloor |H|/2\rfloor$ 个标签组成上段差值集，用该集的秩和统一限制高段实际匹配容量。最小高段点对应的差恰等于当前标签时另加一个名额。这个证明不依赖旧文中的弱极限分析。

## 3. 当前的两项证明义务

[Conditional_two 的声明](CConic.lean)在命名空间 Orchard.RealRows.TheoremC 下。依赖关系可在新 Lean 进程独立检查。

~~~lean
example : IncidenceGoal := incidence
example : ConicGoal := conic_goal
example : PencilGoal → GridGoal → Statement := conditional_two
~~~

两个目标的具体量词见 [EventuallyOn](TheoremC.lean)。它们使用原始点集的排列见证和缺陷预算，并且只须在不存在半数三次支撑的反设下成立。两个输入都是普通命题，不能通过只看公理列表判断它们是否已经消除。

1. **PencilGoal** 从几乎满配且已同步的系统得到跨束重叠证书或一个全局竖直模型。尚需从真实三角室推出方向连续、用固定点控制非并发与小线束、在同束内统一邻点，再构造跨束交点图或全局步长。Overlap 要求给出由一行一列的邻居得到的实际格点表示。仅有一张大二分图无法自动给出射影换图。
2. **GridGoal** 排除实际可逆射影换图下，$K^{5000}\le n^{2502}$ 的格框内出现 $M^{10000}\ge n^{9745}$ 个原点。非线性格点界已在指定坐标图里证明，仍需接入换图后的支撑分类、覆盖角块及直线远近分离。这里允许格框略大、点数略少以吸收原稿隐常数。原稿本身的严格幂节省仍须在新窗口下复核。

**损失接口。** 计数单位为原始有序点对。trimmed 给 $200000\,u(T)\le n^2$，其中 $u$ 计漏配。PencilGoal 的竖直分支要满足 $100000\,u(U)\le100000\,u(T)+n^2$。这给 $50000\,u(U)\le 3n^2/4$，与 vector_gap 矛盾。主入口没有把待证的图形排除或全局步长唯一性写进最终结论的定义。

## 4. 已完成的关联界

主证明实际消费的关联输入是 [RichPair](CPrune.lean) 的并集估计。它仅涉及满足
$$
n^{2499}\le |X|^{5000},\qquad |X|\le203b
$$
的不同无直线分量二次或三次支撑在 $S$ 上的迹 $X$。不要求给出任意点数、曲线数下的最优关联公式。下面所有归约都已接入实际的实曲线分支构造，不依赖外部关联定理。

| 从上游到下游 | 已由 Lean 检查的内容 |
| --- | --- |
| [Branches → Orders](CBranches.lean) | 用 [Wiring.rank_lt](../../Orchard/WiringEnumeration.lean) 和固定分支编号处理同高点。一次读取的分支在严格排名中形成一个区间。覆盖每个真实关联，并按每条分支的实际命中数限制总读取量 |
| [Orders → Ranking](COrders.lean) | 累计每对轨迹的次序翻转数。单条轨迹的名次变化不超过涉及它的累计翻转数 |
| [Ranking → Sweep](CRanking.lean) | 以 $q^{510}$ 为排名带宽和累计移动分段宽度，按带号、时间重排事件，保留真正发生的覆盖。原始事件总数至多 $q^{1001}$，拆分后至多 $q^{1002}$ |
| [Sweep → Schedule](CSweep.lean) | 同一移动分段内至多跨一个带宽。按轨迹、移动分段、带号奇偶编码区间，区间条数至多 $q^{1474}$，任一时刻最多 $q^{511}$ 条活动区间 |
| [Schedule → Blocks](CIntervals.lean) | 把事件每 $q^{30}$ 个一组，每块只需考虑块首活动的区间及在块内开始的区间 |
| [Blocks → IncidenceGoal](CIncidence.lean) | 支撑两两交至多九点。一个块中访问十点或更多的每条曲线可注入不同十元子集。其余访问每条至多九点。通过块总数、总访问量和整数幂比较，得到所需点对预算 |

最后一段取整数 $q$ 使 $q^{1000}\le n\le q^{1001}$。若合格迹至少有 $q^{990}$ 个，只选其中恰好 $q^{990}$ 个。每个迹含 $[q^{499},q^{503}]$ 个点，故总关联至少 $q^{1489}$。区间计数给总关联至多 $9q^{1485}+q^{1303}$。Lean 已证明两者冲突，并将剩余迹的有序点对并集估计接入主定理。整个过程没有枚举真实构型。

### 真实分支构造

[branch_goal](CRealBranches.lean) 用三个按大小编号的根表示每条支撑，不要求一次换图让所有横坐标互异。每条支撑只有三条轨迹，每对轨迹最多改变次序 66 次。原接口的两个上限均为 1000。

1. [CFibres](CFibres.lean) 在固定纵区间 $[a,b]$ 内计不同的实根。在端点无根且所有区间内根均为单根的位置，根数局部不变。证明使用连续差商。无根情形用紧性排除新根，单根情形在乘积紧集上排除根的分裂，并由介值定理保证根持续存在。多根情形在两个不同根之间找非根分割，再对根数归纳。
2. [CSlots](CSlots.lean) 为缺失的根编号统一赋值 $b+1$。用子区间根数判定某个编号的根是否低于给定高度。通过实区间连通性证明在安全区间内任意两编号的比较恒定，包含缺根平局及同曲线比较。
3. [CRealGraphs](CRealGraphs.lean) 证明每条曲线的竖直临界点至多六个，每条水平边界至多命中三点。不同支撑的公共点至多九个。这里把任意待测有限集与原集合取并后调用 Support.nine，确保交数控制整个实平面。故每对曲线至多有 $12+12+9=33$ 个例外横坐标。
4. [CRealBranches](CRealBranches.lean) 按横坐标、纵坐标依次排序原点，末项之后冻结。横坐标相等不会产生换序。每个例外横坐标至多在进入和离开时各被计一次，得到 $2\cdot33=66$。再用上表中的归约得 incidence。

这里的结论是 C 所需的特殊关联预算。没有声称已经形式化一般 Pach–Sharir 定理。

## 5. 已完成的大二次曲线排除

[conic_goal](CConic.lean) 证明每个无直线分量的合格二次支撑至多含 $n/4$ 个原点。其核心 Chords.exclude 只要求原排列输入、$n\ge10^9$ 和 $10^9D\le n^2$，不依赖缺少大三次支撑的反设。原始指数在充分大时满足这些条件。

- [CChordChart](CChordChart.lean) 在二次曲线上去掉一个基点，利用梯度和切向坐标给余点赋互异的实参数。每个外部中心给出对称弦方程 $a s t-b(s+t)+c=0$，满足 $b^2-ac\ne0$。关于三个系数的非零齐次线性约束把中心限制在一条真实直线上。
- [CChordOrder](CChordOrder.lean) 以一个内点和参数次序中的两邻点构成窗口。若源与像窗口都已配对，用分离关系证明两邻点必须映到两邻点，允许次序反转。证明只对实际配对使用非零分母。
- [CChordProduct](CChordProduct.lean) 三个不同参数的像确定复合射影映射到比例。非恒等乘积对第一个中心给出非零线性约束。
- [CChordEdges](CChordEdges.lean) 记 $T$ 为去掉基点的二次支撑，$L$ 为最长线点数，$I$ 为窗口图边数。两个不同的源窗口至多有 $2L$ 个共同目标窗口，两种方向各对应一条直线。二次平均给 $I^2\le |T|^3(2L+1)$。
- [CConic](CConic.lean) 用内部点对得到足够多的外部中心。若原支撑超过 $n/4$，外部漏配预算给 $n|T|\le8I$，最长线预算给 $1000(2L+1)\le n$，与前一上界矛盾。

## 6. 网格排除的已证中间结果

[Graph.cells](CCells.lean) 对任意有限实数切值集 $D_0$ 同时切分横纵坐标，使用弱不等号固定边界归属。合格曲线上的任意有限点集至多占 $75+24|D_0|$ 个格块。该估计复用了第 4 节的截面根数与排序。

[Shape.shift_nine、Graph.lattice、Support.lattice](CLattice.lean) 给出另一条无需曲率的格点证明。每个非空格块选一个代表。对任意非零整数位移，对应点同时落在原曲线与平移曲线上，最多九个。若非零位移保持整条曲线，重复平移一个点产生四个共线点，违反直线交数界。

令 $A$ 是合格二次或三次支撑内的点集，所有坐标为 $0,\dots,K-1$ 中的整数，$K\ge1$。对每个正整数 $L$，Lean 给出
$$
|A|\le99+24\lfloor K/L\rfloor+36L^2.
$$
取最小的 $L$ 使 $K\le L^3$，得到精确整数命题
$$
|A|^3\le257259456\,K^2.
$$
这解决指定坐标图中的非线性成分，不控制直线成分，也尚未证明换图后所有支撑都满足相应分类。

## 7. 验收边界与后续工作量

以下估计按需要独立构建的引理组划分，不是完成日期。

| 剩余项 | 预估工作量 | 可以单独验收的里程碑 |
| --- | --- | --- |
| PencilGoal | 最大，约 6–9 组 | 相邻性、轴上射影变换、固定点图、并发化、等差段、重叠提取、单束步长及损失 |
| GridGoal | 大，约 4–5 组 | 支撑换图及分解、方向分块、近远直线、参数合并 |

格框窗口调整后的指数复算仅作后续形式化提示。用 $K\le n^{0.5004}$ 和 $M\ge n^{0.9745}$，便宜中心代价至多 $90n^{0.5256}$。原候选格点估计的三项指数为 $0.92592,0.90072,0.80064$，均小于 $0.9745$。Overlap 所需的子图规模下界留有从 $0.9746$ 到 $0.9745$ 的吸收空间。这些比较不证明格点引理或线束引理。

最终通过的条件是得到一个没有未决参数的 Statement 证明，并从干净源码导入该证明检查公理。当前入口没有这样的声明。
