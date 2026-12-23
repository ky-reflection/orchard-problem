# 定量稳定性、低缺陷谱与纯删除极值的 Lean 证明

**当前验收状态。** [定理 C 的 Lean 记录](C_LEAN.md)给出无额外前提的证明和复核步骤。旧稿中不同的中间论证仍按候选处理。

从仓库根目录运行 `lake build OrchardSpectrum`。该目标由 [lakefile.toml](../../lakefile.toml) 单独注册，默认的 `Orchard` 目标保持原样。构建入口为 [research/translation.lean](../translation.lean)。下游 Lean 文件可用

~~~lean
import research.translation
open Orchard.RealRows.Second

#check noncomplete_maximum
#check defect_spectrum
#check unique_hole
#check deletion_maximum
#print axioms defect_spectrum

open Orchard.RealRows.Quantization
#check real_conic_product
#check conic_bound
#check quadratic_support
#print Model
#check quantitative_stability
#print axioms quantitative_stability
~~~

## 定量稳定性

[QuantitativeStability](QuantitativeStability.lean) 的命名空间是 `Orchard.RealRows.Quantization`。设 $S$ 为任意实平面有限点集，$n=|S|$，整数 $b\ge1$。若 $D\le bn$ 且 $n\ge10^7b^2$，则存在唯一的标准化射影点集 $B$，它是某条无直线分量实三次曲线光滑群中的完整封闭陪集，且
$$
|B\setminus S|+2|S\setminus B|+2\le 2b.
$$
代码以 $A$ 表示该曲线上全部光滑原点的标签，空位数用 $|B\setminus A|$，外点数用 $n-|A\cap B|$。唯一性针对母点集，允许使用不同方程与群原点。

| 模块 | 结论 |
| --- | --- |
| [ConicPairs](ConicPairs.lean) | 记 $q$ 为二次曲线上的原点数，仅由排列前提即可推出 $q(n-2q+1)\le90D$。 |
| [QuadraticSupport](QuadraticSupport.lean) | 在上述规模和缺陷假设下，$q\le180b$，存在至多漏掉 $200b$ 个原点的光滑三次支撑。 |
| [QuantitativeStability](QuantitativeStability.lean) | 有限标签的平移损失恢复闭陪集，再由真实外点代价得到加权误差界，并证明唯一性。 |

[次临界量子化](SUBCRITICAL.md) 已给出外点并发界、最终舍入和临界反例的 Lean 入口。[临界谱带](CRITICAL_BAND.md)的完整极限集合与连续修正的精确阈值现已通过 Lean。

## 对实平面点集的结论

$S$ 是实平面有限点集，$n=|S|$，$t_3$ 只算恰含三点的直线，$D=\binom n2-3t_3$。记
$$
b(n)=1+2\gcd(3,n+1)+3\gcd(4,n+1),\qquad
M(n)=\frac{n^2-4n+b(n)}6.
$$

| Lean 声明 | 结论与条件 |
| --- | --- |
| [noncomplete_maximum](SecondExamples.lean) | $n\ge50000$ 时，非完整构型的最大 $t_3$ 为 $M(n)$。包含存在性、上界和取等充要条件。 |
| [Optimal](SecondUpper.lean) | 在实际的实射影三次曲线光滑点群里，母陪集的拐点数、所删点的倍乘纤维大小均取满，所删点不是拐点。 |
| [above_second](SpectrumResults.lean) | $n\ge50000$ 且 $t_3>M(n)$ 推出构型完整。 |
| [complete_spectrum](SecondSpectrum.lean) | $n\ge1800$ 时，$D\le n$ 的所有可达值是 $n-\gcd(3,n)$，以及 $3\mid n$ 时的 $n$。 |
| [second_spectrum](SecondSpectrum.lean) | $n\ge50000$ 时，$n<D\le3n/2$ 对应的恰三点线数为满足 $n^2\le6t_3+4n$ 且 $t_3\le M(n)$ 的全部整数。 |
| [defect_spectrum](SpectrumResults.lean) | $n\ge50000$ 时，给定自然数 $d$，判定是否存在 $D=d$ 且 $2d\le3n$ 的构型。 |
| [sharp_nineteen](SpectrumResults.lean) | $n\ge14$ 且 $12\mid n+1$ 时存在 $2D=3n-19$ 的构型。 |
| [unique_hole](SpectrumResults.lean) | $n\ge50000$ 且 $n<D\le3n/2$ 时，唯一恢复缺失点的标准化齐次坐标。 |

[Noncomplete](SecondUpper.lean) 排除所有曲线及所有群原点所给出的完整封闭陪集。判据中的第二段可直接写成
$$
n<d,\quad 2d\le3n,\quad 3n\le2d+b(n),\quad
6\mid n^2-n-2d.
$$
在该范围内最后的被除数非负。[scaled](SecondUpper.lean) 保证 $n\ge4$ 时 $M(n)$ 是整值，Lean 中的自然数除法没有引入取整误差。

## 实构型如何得到

1. [Lemniscate](Lemniscate.lean) 取 $y^2=x^3-x$，用 $[s:a:s^3]$ 和 $a^2+s^4=1$ 参数化一段实弧。加法公式分别验证弦、切线和曲线方程。
2. [RealDivision](RealDivision.lean) 递推实弧坐标，用连续性取首次到达指定二阶点的参数。对每个 $m>0$ 得到精确阶为 $2m$ 的点。
3. [RealSubgroups](RealSubgroups.lean) 用另一个二阶点构造所需直积。选取公共仿射图后，用群标签证明真实点集中的恰三点线计数。
4. [SecondCount](SecondCount.lean) 计算单点删除的损失。[SecondExamples](SecondExamples.lean) 同时取满两个挠点界。[SecondSpectrum](SecondSpectrum.lean) 还使用 $3m$ 阶点平移子群，构造不含拐点的闭陪集。

这条构造只用具体曲线上的有限子群，未形式化实椭圆曲线实点群的一般拓扑分类。

## 母陪集的唯一性

[HoleUnique](HoleUnique.lean) 的 `parent_unique` 允许两个候选母陪集使用不同方程和群原点。若保留点集相同、$n\ge10$，且两边各自的空位数 $r$ 均满足 $n>r+4$，则方程成比例，母陪集与空位集的标准化齐次坐标分别相同。

固定母陪集中的 $z$。在所有保留点 $x$ 中，至多 $r$ 个使第三交点 $x*z$ 落入空位，至多 4 个使 $x*z=x$。余下任取一个 $x$，令 $y=x*z$，便有 $x\ne y$ 且 $x*y=z$。十个公共点决定方程至标量倍，割线剩余交点的标准化坐标在缩放下不变。

## 任意固定删除数

[ManyCount](ManyCount.lean) 的 `erase_many` 是一般交换群中的准确恒等式。设母陪集 $B$、保留集 $A$、删除集 $R=B\setminus A$，$n=|A|,r=|R|$。相对上界的损失包含删除集内部的切线和三点线。[FreeDeletion](FreeDeletion.lean) 在倍点像中逐次选择空位，排除含重复元素的三项零和。已有 $j$ 个空位时，至多排除 $\binom j2+6j+3$ 个位置。

[DeletionMaximum](DeletionMaximum.lean) 的 `FromCoset` 要求从实射影三次曲线的封闭陪集中删点，再将全部保留点放入同一仿射图。记 $N=n+r$，$u=\gcd(4,N)$。若 $r\ge1$ 且
$$
\binom{r-1}{2}+6(r-1)+3<N/u,
$$
则 `deletion_maximum` 给出该类的精确最大值
$$
\frac{n^2-(r+3)n+r^2+2\gcd(3,N)+3ru}{6}.
$$
其中 `deletion_upper` 无需规模条件，`deletion_attain` 给出未作除法的取等式。这里 $u\mid N$。外点构型的精确极值与更高谱段仍见 [研究稿](SPECTRUM.md)，本目标未涵盖这些命题。
