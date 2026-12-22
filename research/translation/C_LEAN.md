# 定理 C 的 Lean 验收记录

**定理 C 已有无额外数学前提的 Lean 证明。** [PComplete.lean](PComplete.lean) 先证明 pencil_goal，再以 conditional_one pencil_goal 给出 theorem_C。此前的条件性接口仍可单独复核。旧纸稿中未被这条证明使用的论证不随之获得验证。

[精确目标](TheoremCTail.lean) · [弦切表述](CStatementAudit.lean) · [实数幂与有限子群表述](CSemantics.lean) · [底层组合](TheoremC.lean) · [验证脚本](../../scripts/verify_theorem_c.py)

[规范稳定性加强版](CANONICAL.md)进一步给出母陪集唯一性和双向编辑距离估计，保留以下原始声明。

## 如何复核

在仓库根目录使用锁定的 Lean 和 Mathlib 依赖运行

~~~sh
lake build OrchardSpectrum
python -B scripts/verify_theorem_c.py
python -B scripts/audit_formalization.py
~~~

第二条命令单独构建 C 的依赖树，检查本仓库源码闭包，再启动新的 Lean 进程打印目标、检查无参数入口及中间归约的类型、查询关键声明的公理依赖。脚本会拒绝缺失的报告或白名单外的公理。普通命题参数不会出现在公理列表中，因此脚本用 @theorem_C 等显式项核对类型，防止未提供的隐式前提被自动补入。脚本还在导入模块之外重新写出实数版的完整目标，让 Lean 直接检查 @real_C。

**原定理 C 的历史验证记录。** 以 3eeac7c 为起点，主工作区的 OrchardSpectrum 构建通过。另建无本仓库构建产物的源码目录，复用锁定的外部包及 Mathlib 缓存，从头构建 C 入口。两边的 370 个本地依赖源码逐字节一致。两边独立导入检查均通过 149 项声明，公理依赖只见 propext、Classical.choice、Quot.sound。大指数触发 Lean 的常量求值阈值警告，幂次关系仍由内核检查。没有在干净目录重新编译整个 Mathlib。

**原定理 C 的历史内核重验。** [重验工具](../../scripts/replay_theorem_c.lean) 使用同一工具链的 Lean.Replay。它读取 C 依赖树的本地模块数据，只将外部依赖导入初始环境，再重放本地声明。370 个模块给出 9531 个常量，剔除编译器产生的 7 个 _unsafe_rec 和 1 个 ctorIdx._impl 后，9523 个常量进入重验。重验后检查 pencil_goal、theorem_C、direct_C、real_C 均存在且为定理。此项检查复用 Lean 内核。在 Windows 上另行尝试的多模块 leanchecker 进程异常退出，不计为通过的检查。

~~~sh
lake env lean --run scripts/replay_theorem_c.lean
~~~

~~~lean
import research.translation.CSemantics
open Orchard.RealRows.TheoremC

#print Statement
#print Direct
#print RealStatement
example : Statement := @theorem_C
example : PencilGoal := @pencil_goal
example : Statement ↔ RealStatement := @statement_iff_real
example : RealStatement := @real_C
#check statement_iff_direct
#check branch_goal
#check incidence
#check conic_goal
#check grid_goal
#check conditional_one
#print axioms grid_goal
#print axioms pencil_goal
#print axioms theorem_C
#print axioms real_C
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

[CSemantics](CSemantics.lean) 进一步证明 Statement ↔ RealStatement。后者以 Finset (ℝ × ℝ) 为输入，直接使用实数幂 $1.5001$、实数除法的自然数上取整和有限子群的平移。real_exponent 利用非负实数幂的严格单调性和 $1.5001\cdot10000=15001$，对所有自然数 $d,n$ 双向证明整数幂化的正确性。real_ceiling 在 $n>0$ 下用上取整的序性质，translate 用 CompletionClosed.recenter 给出实际有限子群。

三个表述共享几何基础。核对 [Basic](../../Orchard/Basic.lean) 可见 lines 用原点集不同点的有序对生成直线集合，按直线去重，linesOfSize 在整个原点集内计数。[Curve 与 Pt](../../Orchard/CubicStar.lean) 要求真正三次、无直线分量和规范化光滑射影点。三次曲线自身允许有奇点。Triple 对相异点采用行列式共线条件，重复参数使用切线与拐点条件，star_eq_iff 证明其与 star 等价。比较对象允许包含无穷远点。原集合用 lift 映入同一空间，全部空位和外点均计入。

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
| [TheoremC](TheoremC.lean) | coordinate、trimmed、big_grid 和 conditional_C 串起上述结果，为带四个参数的底层接口。见第 3 节的无参数入口 |

**有限加法证明的区别。** Lean 直接保留最大值 $v$，用 $5x<2v$、$5x>3v$ 分段。清除漏配过多的行后，将对角线也计入每行的损失。取低段中最大的 $\lfloor |H|/2\rfloor$ 个标签组成上段差值集，用该集的秩和统一限制高段实际匹配容量。最小高段点对应的差恰等于当前标签时另加一个名额。这个证明不依赖旧文中的弱极限分析。

## 3. 从实平面点集到最终定理

下面每个箭头都表示当前 Lean 证明使用的推论，省略类型转换。网格排除在两处复用。

~~~text
Finset (ℝ × ℝ) + 充分大 + InRange
  ├─ size → input → 原始排列与代价预算
  └─ 假设 ¬Large
       ├─ conic_goal → small
       ├─ branch_goal → incidence
       ├─ trimmed + coordinate → 几乎满配的 Coordinated 系统
       ├─ grid_goal → 排除 BigGrid
       │    └─ join_bound + ap + APcover.overlap → cut_bound
       └─ pencil_goal
            ├─ Window.unique + Walk.marks → reach_bound
            ├─ reach_bound + cut_bound → expenses
            ├─ resolve → 真实并发与同图内列见证
            └─ keep_loss + concentrate + Live.vertical → Vertical
                 └─ vertical_vectors + vector_gap → 矛盾
  Large → recover → Parent + 对称差界 → theorem_C
  theorem_C + statement_iff_direct → direct_C
  theorem_C + statement_iff_real → 实数幂、上取整与子群表述 real_C
~~~

[底层归约](TheoremC.lean) 对四个输入取统一起点。原始 EventuallyOn 要求对充分大、满足原缺陷预算及排列输入且没有半数三次支撑的点集成立。PencilGoal 对每个已协调的线性三元关系 $T$ 要求给出 Overlap，或在漏配预算内保留具有 Vertical 模型的子关系。现在 [pencil_goal](PComplete.lean) 直接使用 grid_goal 排除大规模重叠，给出第二支。grid_goal 自身不依赖 pencil_goal。

~~~lean
example : IncidenceGoal := incidence
example : ConicGoal := conic_goal
example : GridGoal := grid_goal
example : PencilGoal := pencil_goal
example : Statement := conditional_one pencil_goal
~~~

**损失接口。** 计数单位为原始有序点对。trimmed 给 $200000\,u(T)\le n^2$，其中 $u$ 计漏配。PencilGoal 的竖直分支要满足 $100000\,u(U)\le100000\,u(T)+n^2$。这给 $50000\,u(U)\le 3n^2/4$，与 vector_gap 矛盾。第 8 节给出线束支的完整预算。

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

## 6. 已完成的网格排除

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
### 从真实排列到有限斜率区间

1. [GOrder](GOrder.lean) 从 IsBase 的真实三角室证明相邻方向的四因子符号，再用 Valid、Traced 和三点线的完整成员关系，得到整条带与外点不交替。比较对象包括原排列中的所有其他点。固定中心 $p$ 后，在斜率有定义的方向上，循环次序的符号因子为 $(\det(g)\,c(p))^3$，其中 $c$ 是换图分母。符号可整体反转，四方向的分离关系保持。这里不声称度量角度保持。
2. [GTransform](GTransform.lean) 用伴随矩阵把支撑方程改写到新图，验证其非零，允许降次。每个支撑分解为至多三个直线或合格非线性成分。
3. [GPartition](GPartition.lean) 给有限条带族 $F$ 构造单调的整数编号，值在 $0,\ldots,2|F|$ 中。任意同编号的两个方向对每条带的归属相同。这给出可复用的不交区间分解。
4. 主估计直接用 [GBins](GBins.lean) 的等宽分箱。交换坐标得到两张斜率绝对值至多一的方向图。每图用 $\lfloor B(s+1)\rfloor$ 编号，至多 $2B+1$ 箱。同一条带至多有两个同时含内外点的箱，每种进出次序至多一个。每箱至少四点时称为拥挤。若条带删去集合 $E$ 后每箱至多三点，则它在所有拥挤箱内合计至多 $4|E|+6$ 点。这个估计不要求不同条带不交，也不需要对角度积分。

### 远近分离与总预算

下文用 $H$ 表示行列式容差，与 BigGrid 中的格点数下界 $M$ 区分。

- [GNear](GNear.lean) 将存在非零整数向量 $v$ 满足 $\|v\|_\infty\le L$、$|\det(x-p,v)|\le H$ 的格点 $x$ 归为近点。固定向量和整数行列式值给出一条至多含 $K$ 个格点的直线，故总量至多 $(2L+1)^2(2H+1)K$。若 $K^2\le BH$，同箱远点对满足 $|\det(x-p,y-p)|\le H$。
- [GLine](GLine.lean) 在同一直线上若有两个同箱远点，任何两个不同远点的位移都不能是短向量，否则由平行性及整数格距得到近点。沿主坐标分段，$K\le RL$ 时该线至多含 $R$ 个远点。因此超过 $R$ 点的直线每箱至多一点。非线性成分用上述格点界及 $257259456 K^2\le R^3$。每支撑删至多 $3R$ 点后每箱至多三点。
- [GTotal](GTotal.lean) 对格点原像集 $U$ 及中心 $p\in U$，只对拥挤箱内的远点调用排列计费。令 $C_p$ 为该中心的代价，两个方向图合计给出
$$
|U|\le1+2\big[(12R+6)C_p+3(2B+1)+(2L+1)^2(2H+1)K\big].
$$
- [GExclude](GExclude.lean) 取 $q^{1000}\le n\le q^{1001}$，其中 $q\ge\max(2^{1000},257259456)$。BigGrid 和原缺陷预算给 $K\le q^{502}$、$|U|\ge q^{974}$、$D\le q^{1502}$，并存在 $C_p\le90q^{528}$ 的中心。取 $(L,H,B,R)=(q^{100},q^{94},q^{910},q^{402})$，得到 $|U|\le3313q^{930}<q^{974}$。这些幂次比较均由 Lean 验证。

## 7. 线束部分的已证结论与边界

- [PTranslation](PTranslation.lean) 在给定 Upright 见证时，三轴平行且互异，中心和偏移中心横坐标同为 $a$，另两轴为 $b,c$。两次投影满足 $(c-a)(y'-y)=(c-b)(Y_u-Y_p)$。用前两列互异证明步长非零。由真实相邻性和额外一列排除相邻纵坐标间的所有有限原点。内列的步长绝对值因而等于同轴最近不同纵坐标的距离。
- [PCommon](PCommon.lean) 中的 vertical 要求**先**固定一张图，再给每个保留三元组提供正反两个方向的 Upright 内列见证。步长函数只依赖点、原集合及这张图。图外未使用的点可单射补入。transport 证明保持旧轴无穷远方向且轴上有有限锚点时，轴坐标按非零比例仿射变化，比例可随轴改变。
- [PCrossing](PCrossing.lean) 中 APcover 允许同族等差段重叠，两族可使用各自的坐标图。对避开两束心连线的公共点集 $U$，assign 为每点任选行列各一段。unique_site 证明不同点不能选到同一对，边数恰为 $|U|$。Crossing.common 用两束心和任一条边的原点构造共同图，再由 [PSegments](PSegments.lean) 对每条边的邻居独立缩放两轴，得到真实 Lattice。
- APcover.overlap 在两侧段数至多 $P$、$U$ 非空、段长至多 $K$、$K^{5000}\le n^{2502}$、$n^{9745}P^{60000}\le |U|^{40000}$ 时给出原定义 Overlap。crossing_limit 则在 EventuallyOn 的范围内对任何合格的正边数交叠图给出严格反向界。

## 8. 线束义务的闭合

### 8.1 四点窗与固定点覆盖总量

[PMarks](PMarks.lean) 用规范齐次代表处理两轴交点，允许平行线。对一个以 $p$ 为中心、偏移中心为 $u$、源轴为 $B$、目标轴为 $C$ 的条带，记 $A$ 为 $p,u$ 所在轴，以 $C(X)$ 表示目标轴的线性方程。省略仿射点的齐次提升。[PFixed](PFixed.lean) 使用双线性关系
$$
F(X,Y)=C(p)\det(u,Y,X)-C(X)\det(u,Y,p).
$$
真实连续两列满足 $F(q_i,q_{i+1})=0$。在源轴上，$F(X,X)=0$ 恰表示 $X$ 在 $C$ 或 $A$ 上。因此固定点集为 $B\cap C$ 与 $B\cap A$，并发时两点合一。内列原点不在另两轴上，故对角值非零。这里只需比较固定点集。

对连续窗 $x,y,z,w$，第一变量用 $x,y$ 作基，第二变量用 $y,z$ 作基。$F(x,y)=F(y,z)=0$ 后只剩两个系数。$F(z,w)=0$ 确定它们的比例，因为 $F(y,y)\ne0$ 且各相邻三点互异。Window.unique 证明满足这些条件的任意两个双线性关系在该轴上的对角零点相同。

[PArc](PArc.lean) 将三角室相邻关系移至整条轴。若某点有三个不同邻点，三条分离不等式相乘会得到一个非零实数的平方小于等于零，矛盾。故从一点出发至多两种选择，选定方向后无回头的后继唯一。[PTickets](PTickets.lean) 由此给每个窗口起点至多四个固定点标记。[PWalk](PWalk.lean) 对真实长带使用前 $t$ 个四点窗，条件为 $t+3\le d.m$。

给定全部富轴交点的有限集 $M$。若轴 $A$ 上至少有 $t$ 个不同起点为 $O$ 提供标记，就把该轴上的**所有**原点计入 $F_O$，代码中记为 reach。设 $s_A=|S\cap A|$，求和只涉及 $s_A\ge5$ 的轴。由每轴的标记预算和高重线缺陷，
$$
t\sum_{O\in M}|F_O|\le4\sum_A s_A^2
\le 8\sum_A s_A(s_A-1)\le16D.
$$
同一原点可以属于多个 $F_O$，估计允许这些重复。轴的长度没有统一上限假设。

### 8.2 从小集合、两束交叠到并发

令 $H=\{O\in M:|F_O|\ge L\}$。对小集合，将同属一个 $F_O$ 的有序点对标成例外，它们的并集大小至多 $L\sum_O |F_O|$。另有 $|H|L\le\sum_O |F_O|$。这是 [PCharge](PCharge.lean) 的两项计数。

[PPole](PPole.lean) 为每个规范点 $O$ 构造一个以它为竖直无穷远点的图 $G_O$，同时避开 $S$ 内除 $O$ 以外的全部点。[PLive](PLive.lean) 从同步并发三轴得到同一图中正反两个 Upright 见证。active 记录曾经作为第二个点出现在这类内列中的原点。

[PPack](PPack.lean) 对每个有效点取同轴、同全局步长、沿步长至多相距 $t$ 个位置的邻域。内列和步长定理保证其至少含 $t$ 个原点。取极大不交子族。每个有效点的邻域都与选中的某个邻域相交，共同原点保证步长相同。因此每个有效点在某个所选中心左右 $2t$ 个位置内。[PCover](PCover.lean) 得到至多 $n/t$ 段、每段长度至多 $4t+1$ 的 APcover。段中未实际出现的位置不要求是原点。不同局部见证、不同步长和重叠端点都已计入。

[PCut](PCut.lean) 对每对不同大束心 $O,P$ 删去连线 $OP$ 上的全部原点和同时在两图中有效的原点。若 $J\ge4,\ 4D\le J^2$，连线上至多 $J$ 点。余下交叠超过 $J$ 时，由 APcover.overlap 与 grid_goal 得矛盾，其中两侧各至多 $K$ 段，要求
$$
(4t+1)^{5000}\le n^{2502},\qquad n^{9745} K^{60000}\le J^{40000}.
$$
对所有有序束心对取并得到删点集 $X$，满足 $|X|\le 2J|H|^2$。

[关键归约 resolve](PResolve.lean) 只取三元组对应的两个交点 $O=A\cap B,\ P=B\cap C$。由四点窗，$x,y\in F_O$ 且 $y,z\in F_P$。如果没有小集合例外，这两个交点都大。如果 $O\ne P$，则中间原点 $y$ 在它们的连线上，已被删除。因此 $O=P$，三轴并发。这样直接按原点和有序点对收费，旧稿中固定点图的三角形数及其承载重数均未用到。

### 8.3 主束集中与精确损失

定义有向例外关系 $E(x,y)$ 为同属某个小集合或 $x\in X$。删除含任一方向例外对的三元组，得 $T'$。[PConcentrate](PConcentrate.lean) 的 keep_loss 用第三点唯一性把三种位置、两个方向的损失控制在 $6|E|$。保留下来的每个三元组在同一束中，且不同束的有效点集去掉 $X$ 后两两不交。

抽象引理 concentrate 取 $T'$ 中漏配数最少的原点 $p$。当 $n\ge3$ 且 $4u(T')\le n^2$ 时，它至少有一个伙伴。取其所属束，所有束外点必在该行漏配。束外点数乘以 $n$ 至多 $u(T')$。保留该束的关系 $U$ 于是满足 $u(U)\le2u(T')$。这里无需对束的数量作常数上界。先取定该束的图，再用每一组的局部见证和 disjoint_core 证明统一的 Vertical。

[PScale](PScale.lean) 对充分大的 $n$ 选 $q\ge\max(2^{10000},2000000000)$，使 $q^{10000}\le n\le q^{10001}$。令
$$
t=q^{4997},\qquad L=q^{9990},\qquad K=q^{5004},\qquad J=q^{9950}.
$$
Long 给 $d.m\ge q^{4998}\ge t+3$，缺陷上界给 $D\le q^{15003}$。于是
$$
\sum |F_O|\le16q^{10006},\qquad |H|\le16q^{16},\qquad
|X|\le512q^{9982}.
$$
段数满足 $K\le n^{0.5004}$，小于临界指数 $0.50425$ 所允许的规模。跨束的整数幂比较为 $10001\cdot9745+5004\cdot60000=397699745<398000000=9950\cdot40000$。
例外关系满足
$$
|E|\le16q^{19996}+512q^{19983}\le528q^{19996},
\qquad 2400000|E|\le n^2.
$$
结合 $200000u(T)\le n^2$，
$$
100000u(U)\le200000u(T)+1200000|E|\le100000u(T)+n^2.
$$
这正是原 PencilConclusion 的第二支。[PComplete](PComplete.lean) 把所有量词合并，给出 pencil_goal 和 theorem_C。所有尺度只用于存在某个统一起点，未给出实用的小规模阈值。
