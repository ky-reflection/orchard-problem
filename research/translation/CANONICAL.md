# 规范定量稳定性

[原定理 C](C_LEAN.md) · [英文导读](../../docs/formalization/STABILITY.md) · [内部定理](CanonicalStability.lean) · [实数陈述](CanonicalSemantics.lean)

## 结论与量词

令 $S\subset\mathbb R^2$ 为有 $n$ 个点的有限集，$t_3$ 只数恰含三个原点的直线，$D=\binom n2-3t_3$。把仿射原点提升为 $(x,y,1)$，记为 $\widehat S$。对规范化的射影点集 $H$，定义

$$
d(S,H)=|\widehat S\triangle H|.
$$

完整陪集是无直线分量的实射影三次曲线上，光滑实点群中非空的有限子群平移，并且对弦切补全封闭，包括重复参数。三次曲线可以有奇点。距离计入所有外点与所有空位，包含无穷远空位。

**规范恢复。** 对充分大的 $n$，若 $D\le n^{1.5001}$，令 $b=\max(1,\lceil D/n\rceil)$。恰有一个完整陪集 $H$ 满足 $d(S,H)\le1254b$。唯一性对象是规范化坐标的点集。曲线方程、原点、子群及平移见证都在唯一量词内部作存在量化。任何其他完整陪集 $K\ne H$ 都满足
$$
n<10d(S,K)+20.
$$

**精确分离与恢复半径。** [SharpRecovery](SharpRecovery.lean) 进一步证明，对任意 $n\ge27$ 的观测集，只要 $3d(S,H)\le n$，其他完整陪集 $K$ 都满足 $2d(S,K)+d(S,H)\ge n$。于是严格小于 $n/3$ 的恢复半径内至多有一个模型，规范稳定性范围内竞争者距离至少为 $n/2-627b$。

[HalfOverlap](HalfOverlap.lean) 只使用两模型在观测集中共同保留的仿射点。在两个非对称预算 $d_1+2d_2<n$ 和 $2d_1+d_2<n$ 下，共同保留点超过 $n/3$，故至少十个且在每个模型中占严格多数。十个点确定三次方程至比例。对任意模型点 $z$，对合 $x\mapsto z*x$ 将某个共同点送到共同点。两者的补全在两个模型中相同，切线重合时也成立。由此得到双向包含，无需先统一群原点。

[Nested.sharp_examples](NestedCosets.lean) 在真实曲线 $y^2=x^3-x$ 上给出任意大规模的两个仿射嵌套陪集，大小为 $m$ 和 $2m$，其中 $m=6k+2$。观测大陪集本身时竞争距离恰为 $n/2$。观测小陪集加一半差集时到两个模型的距离均为 $n/3$，说明严格不等号不可去掉。后一个例子用于任意观测集，未要求低缺陷。

**反向界。** 对任意有限集 $S$ 和任意完整陪集 $K$，均有
$$
D(S)\le n+2n\,d(S,K).
$$
这个结论包括 $n=0,1$，不需要缺陷、距离或规模假设。

**最小编辑距离。** 令 $\delta(S)=\inf_K d(S,K)$，其中 $K$ 遍历所有完整陪集。在规范恢复的范围内，上述 $H$ 唯一达到最小值。Lean 用实际见证证明自然数下确界取到，从而不依赖空集下确界的约定。并且
$$
\delta(S)\le1254b,\qquad
\frac{1+D/n}{2}\le1+\delta(S)\le1255(1+D/n).
$$
后一式的加一处理完整陪集本身可能有正缺陷的情形。1255 来自 $1+1254b\le1255(1+D/n)$，原编辑半径仍为 $1254b$。

## 证明链

~~~text
原始点集与恰三点线
  ├─ raw_defect + real_exponent + real_ceiling → 输入语义
  ├─ 原 theorem_C → 完整陪集及 1254b 半径
  │    └─ weight_identity + model_nonempty_iff
  │         └─ parent_model + Model.unique + canonical_size → 唯一性
  └─ 任意完整陪集
       ├─ complementary + card_missingPairs_identity + GroupModel.count
       │    └─ retained_defect → 交集缺陷
       └─ triples_insert + card_partners → insertion_cost → extension_cost
            └─ weighted_edit_bound → edit_bound → real_edit_bound

存在性 + 唯一性 + 反向界 → theorem_C_plus ↔ 实数陈述 real_C_plus
唯一性 + 下确界取到 + 反向界 → canonical_distance
~~~

### 射影点集与旧模型的精确桥接

[CanonicalModel](CanonicalModel.lean) 先取 $A=\{x\in S:\widehat x\in H\}$。若 $H$ 由曲线 $C$ 上的群点集 $B$ 表示，$A$ 必在 $C$ 的仿射光滑部分。记 $W$ 为 $S$ 的全体光滑曲线内点的标签像，则
$$
\operatorname{label}(A)=W\cap B,\quad
|B\setminus W|=|H\setminus\widehat S|,\quad
n-|W\cap B|=|\widehat S\setminus H|.
$$
因此曲线外点和奇点不会因标签的默认值被误算为陪集内点。令 $r=|H\setminus\widehat S|,\ e=|\widehat S\setminus H|$。对任意自然数 $k$，有精确等价
$$
(\mathrm{Model}(S,k,H)\land H\ne\varnothing)
\quad\Longleftrightarrow\quad
(\mathrm{Parent}(H)\land r+2e+2\le2k).
$$
当 $k\le n$ 时，空集将给 $2n+2\le2k$，可去掉左边的非空条件。

若 $d(S,H)\le R$，则 $r+2e+2\le2(R+1)$。于是只要 $10(R+1)+10\le n$，半径 $R$ 内的任意两个完整陪集都由 [Model.unique](QuantitativeStability.lean) 判为相同点集。取 $R=1254b$，用原 [size](TheoremCTail.lean) 的 $30000b\le n$ 与 $b\ge1$ 即可。此处只调用旧模型的唯一性引理，不调用需要 $10^7b^2\le n$ 的存在性定理。

对竞争陪集 $K$ 取更大的半径 $\max(R,d(S,K))$，同一引理给出分离界。因此最近点集唯一。这里没有推出曲线方程或群原点唯一。

### 删点与加点的不同代价

[EditDefect](EditDefect.lean) 完全独立于定理 C 的存在性证明。设 $a=|A|$。在保留的标签集上记有序补全失败数为 $m$，切向补全仍在集合内的点数为 $u$，拐点数为 $f$。由[互补失败恒等式](../../Orchard/SmallHoles.lean)，$m$ 加上空位集自身的补全失败数等于 $ar$，故 $m\le ar$。由[补全计数](../../Orchard/SmoothCount.lean)和[实直线精确计数](../../Orchard/GroupModel.lean)，
$$
m+6t_3(A)+3u=a^2+2f,\qquad
2D(A)=m+3u-a-2f\le ar+2a.
$$

向有 $m_0$ 个点的任意集合加一个新点时，所有经过它且原来恰有三点的直线使用互不相交的三点组。由 [card_partners](../../Orchard/Degrees.lean) 和 [triples_insert](../../Orchard/EditPoints.lean)，缺陷增量至多 $2m_0$。保留每步的实际规模，逐步求和得
$$
D(S)+a^2+n\le D(A)+n^2+a.
$$
代入 $n=a+e$ 即得
$$
2D(S)+2e(e+2)\le2n+ar+4ne.
$$
再用 $a\le n$ 和 $r+e=d(S,H)$ 得到无条件反向界。该证明不使用投影并发估计。

## 复核

~~~sh
lake build OrchardSpectrum
python -B scripts/verify_theorem_c.py
lake env lean --run scripts/replay_theorem_c.lean
python -B scripts/audit_formalization.py
~~~

~~~lean
import research.translation.NestedCosets
open Orchard.RealRows.TheoremC
example : Statement ↔ StatementPlus := @statement_iff_plus
example : StatementPlus ↔ RealStatementPlus := @statement_plus_iff_real
example : RealStatementPlus := @real_C_plus
#print RealStatementPlus
#check @real_edit_bound
#check @canonical_distance
#print axioms theorem_C_plus
#print axioms real_C_plus
#print axioms canonical_distance
~~~

[独立入口](../../scripts/verify_theorem_c.py) 在新进程重写原始点对计数、恰三点线、子群平移、编辑费用和下确界。raw_defect 同时核对自然数减法与有序缺陷点对数。real_exponent 和 real_ceiling 把自然数幂与预算转换到实数版本。statement_iff_plus 与 statement_plus_iff_real 均逐方向归约，不通过把两个已证命题直接拼成等价来完成审计。重验脚本使用 Lean 自身内核。

### 4.5 阶段验收记录

基于 df5848c，主工作区构建 Orchard、OrchardSpectrum 和 OrchardExtensions 通过。另建独立源码目录，只复用锁定的外部包与 Mathlib 缓存，先重建原定理 C，再构建规范稳定性入口。两边 374 个本地 Lean 依赖文件逐字节一致。两个新 Lean 进程的声明与公理报告一致，192 项声明的公理均在 propext、Classical.choice、Quot.sound 白名单内。大指数触发求值阈值警告，未取消内核检查。

额外的 Lean.Replay 检查在仅含外部导入的环境中重验 9595 个本地常量。排除编译器生成的 8 个辅助实现后，原定理与加强版共 8 个入口均在重建环境中查到并确认为定理。该检查与普通构建使用同一个 Lean 内核。原始定理 C、对应语义审计和加权模型的定义与证明文件保持不变。
