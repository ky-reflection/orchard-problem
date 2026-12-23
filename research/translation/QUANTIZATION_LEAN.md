# 规范权重与缺陷量子化的 Lean 证明边界

[规范稳定性](CANONICAL.md) · [英文概览](../../docs/formalization/STABILITY.md) · [早期计数草稿](QUANTIZATION_AUDIT.md)

对实平面有限点集 $S$，记 $n=|S|,\ D=\binom n2-3t_3(S)$。本页所有完整陪集都使用规范化射影点集表示。原始点按 $(x,y,1)$ 提升。

**后续进展。** [稀疏外点关联](SPARSE_INCIDENCE.md) 给出 $D=o(n^{4/3})$ 下的无条件量子化，以及完整次临界范围的四个等价命题。

**本页结论。** 一般删补恒等式、次临界量子化与总损失的等价、附外点上界的最近整数读出，以及临界尺度反例已在 Lean 中证明。[次临界量子化](SUBCRITICAL.md)现已在 Lean 中以一致投影界消除外点假设。[临界谱带](CRITICAL_BAND.md)的完整极限集合与连续修正的精确阈值现已通过 Lean。

## 规范权重

[QuantizedEdits](QuantizedEdits.lean) 和 [CanonicalWeight](CanonicalWeight.lean) 定义了只依赖 $S$ 的母点集及权重。若恰有一个完整陪集 $B$ 满足 $3d(S,B)<n$，取它为模型，令
$$
A=S\cap B,\quad r=|B\setminus S|,\quad e=|S\setminus B|,\quad w(S)=r+2e.
$$
这里 $A$ 作为仿射点集使用。定义在解码条件外分别取空集和零作默认值，没有对默认值作几何断言。对 $n\ge27$，只要给出任何一个半径内见证，model_eq 和 read_model 就能识别该点集和该权重。定理 C 的范围内，充分大时总能解码，且 $w\le2508\max(1,\lceil D/n\rceil)$。

## 5.1 直接对集合差计数

设 $L$ 为 $A$ 中恰三点线在加入外点之后消失的数量，$G$ 为 $S$ 中新增的恰三点线数量。定义使用两组三点线的差集，每条线只数一次。$R$ 是陪集中的空位标签集。记 $q$ 为 $R^2$ 中补全不在 $R$ 的有序对数，含对角。$t$ 为保留点中切向补全不在保留集的点数，$f$ 为保留拐点数。

[retained_identity](QuantizedEdits.lean) 对任意给定完整陪集成立。以该模型的 $w=r+2e$ 记，有
$$
(w+2)n+6L=2D+q+3t+2f+e(e+r+3)+6G.
$$
证明使用互补缺失对恒等式和精确的群标签三点线计数。纯删除情形自动给出 $2D+q+3t+2f=(r+2)n$。无穷远空位在 $R$ 中，所有外点均在 $e$ 中。

## 5.2 次临界量子化

[QuantizationBound](QuantizationBound.lean) 将外点条件 Cap 写为每个实际外点至多位于 $k$ 条保留集的恰三点线上。对可解码的构型，
$$
|2D-(w+2)n|\le20(w+1)^2+6ek.
$$
若右端严格小于 $n/2$，则 $w=\operatorname{round}(2D/n)-2$。严格不等式排除了平局。

[LossCriterion](LossCriterion.lean) 给出无须 Cap 的更精细结论
$$
0\le(w+2)n+6L-2D\le 50(w+1)^2.
$$
其中，新增三点线由一个外点和一条普通线，或一对外点控制。完整陪集的群几何把每个外点经过的保留集普通线数量限制在 $6+r$ 以内，得到 $G\le e(6+r+e)$。

[QuantizationLimit](QuantizationLimit.lean) 以点集序列、实数平方根和 Tendsto 表述。只要求 $n\to\infty,\ D/(n\sqrt n)\to0$，就有
$$
\frac{2D}{n}-w(S)-2-\frac{6L}{n}\longrightarrow0.
$$
因此
$$
\frac{2D}{n}-w(S)-2\to0\quad\Longleftrightarrow\quad L/n\to0.
$$
这是对规范权重的等价判据。单看 $2D/n$ 到某个整数的距离不能自动识别该整数。quantization_of_cap 在额外假设最终 $k\le C\sqrt n$ 下证明逼近和最终精确取整。这里 $C$ 固定。未将该假设作为公理。直接控制被破坏线的并集也足够。

## 5.3 临界反例

[CriticalHoles](CriticalHoles.lean) 在 $y^2=x^3-x$ 的实点群中使用一个避开无穷远点的平移，标签来自 $\mathbb Z/m\times\mathbb Z/2$。只从第二坐标为一的层删除点。任意两个空位的补全都在另一层，故 $q=r^2$。得到
$$
r^2\le(r+2)n-2D\le r^2+12r+6.
$$
[CriticalScale](CriticalScale.lean) 取任意整数 $c\ge1$，令 $m=3ck^2+1,\ r=2k,\ n=2m-r$。对任意要求的最小规模，都可实现
$$
cD^2\le n^3\le6cD^2,\qquad
\forall z\in\mathbb Z,\quad |2D/n-z|\ge1/(10c).
$$
取 $c=1$ 时，最近整数是 $w+1$，用它减二将把权重低估一。每个例子仍有可解码的唯一母陪集。增大固定 $c$ 可使缺陷处于任意小的固定正倍数 $n^{3/2}$ 以内。这个反例说明临界尺度的障碍，独立于投影估计。它没有声称实现草稿中的所有连续极限参数。

## 独立检查

~~~lean
import research.translation.QuantizationLimit
import research.translation.CriticalScale
open Orchard.RealRows.TheoremC.Spectrum
#check @retained_identity
#check @quantization_iff
#check @quantization_of_cap
#check @critical
#print axioms quantization_iff
#print axioms quantization_of_cap
#print axioms critical
~~~

运行 [验证脚本](../../scripts/verify_theorem_c.py) 可同时检查两条依赖链，另见[重验说明](../../docs/REPRODUCIBILITY.md)。有条件定理的适用范围需要检查其类型，公理报告本身不显示作为输入传递的投影假设。

### 截至 37eb6c3 的验收记录

本轮在主工作区和此前独立重建定理 C 的源码目录各自构建新增模块。391 个本地 Lean 依赖文件按文本比对一致，其中 7 个仅行尾编码不同。两个下游进程的声明与公理报告一致，236 项声明均只使用标准公理白名单。额外的 Lean.Replay 从只含外部依赖的环境重验 9971 个本地常量，排除 9 个编译器辅助实现，核对了 15 个定理入口。上述检查不会消除 quantization_of_cap 的显式前提。
