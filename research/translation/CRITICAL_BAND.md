# 临界缺陷谱带与规范权重读出

[固定点数和权重](CriticalBand.lean) · [只指定缺陷尺度](CriticalSpectrum.lean) · [舍入阈值](BandReadout.lean) · [次临界结果](SUBCRITICAL.md)

设 $S$ 为 $n$ 个不同实仿射点，$D=\binom n2-3t_3(S)$，$t_3$ 只计恰三点线。母点集 $B$ 为射影三次曲线光滑实点群中对第三交点运算封闭的非空有限陪集。以标准化齐次坐标比较集合。写

$$
r=|B\setminus S|,\quad e=|S\setminus B|,\quad w=r+2e,\quad
J=(w+2)n-2D,\quad b=\frac{D}{n\sqrt n}.
$$

唯一满足 $3|S\triangle B|<n$ 的母点集给出规范权重 $w(S)$。在未解码时 [weight](QuantizedEdits.lean) 的默认值为零。以下所有临界结论都证明或蕴含最终能唯一解码。定理位于 Orchard.RealRows.TheoremC.Spectrum.Band。

## 1. 给定任意点数和整数权重

对任意自然数序列 $n_i\to\infty$ 和 $w_i/\sqrt{n_i}\to\lambda>0$，定义

$$
\mathcal J_{n,w}
=\left\{ \frac{(w+2)n-2D(S)}{w^2}
          \ \middle|\ |S|=n,\ w(S)=w \right\}.
$$

[critical_band](CriticalBand.lean) 证明这些集合最终非空，且

$$
d_{\rm H}(\mathcal J_{n_i,w_i},[0,1])\longrightarrow0.
$$

每个有限规模的谱集是有限集，见 finite。把条件改成“存在某个权重为 $w$ 的完整母陪集模型”也给出最终相同的集合，见 [canonical](BandModels.lean) 和 model_band。两种表述等价使用 $w>0$、$3w<n$ 和 $n\ge27$，在这里最终同时成立。

证明保留两个方向的显式邻域覆盖。对任意 $\varepsilon>0$，充分大时谱集中每个点到 $[0,1]$ 的距离小于 $\varepsilon$，且 $[0,1]$ 上每个点在 $\varepsilon$ 内都能找到谱值。这里的起点对目标点统一。[track](CriticalBand.lean) 还允许指定任意移动目标 $z_i\in[0,1]$，得到最终点数和权重精确等于 $n_i,w_i$ 且 $J_i/w_i^2-z_i\to0$ 的真实构型。

## 2. 只给定观测缺陷

若 $n\to\infty$ 且 $b\to\lambda/2$，$\lambda>0$，则

$$
\frac{w(S)}{\sqrt n}\to\lambda,\qquad
-\lambda^2-o(1)\le\frac{2D}{n}-w(S)-2\le o(1).
$$

[controlled 和 weight_limit](BandInverse.lean) 从定理 C 得到模型，将规范误差控制为有界量，再除以 $\sqrt n$。上面的区间约束见 [bounds](BandOffsets.lean)，不需要假设偏移收敛。

[offset_spectrum](CriticalSpectrum.lean) 对任意预先选定的 $n_i\to\infty$ 和任意实数 $x$，证明

$$
\exists S_i,\quad |S_i|=n_i,\quad b_i\to\lambda/2,\quad
2D_i/n_i-w(S_i)-2\to x
\quad\Longleftrightarrow\quad
x\in[-\lambda^2,0].
$$

[attained](BandOffsets.lean) 允许额外指定满足第一节比例条件的整数权重序列。证明只对有限前缀按需补入任意正确点数的构型。

[adjacent_iff](CriticalSpectrum.lean) 表明在第一节给定的 $n_i,w_i$ 上，存在点数相同、最终权重分别为 $w_i,w_i+1$ 的两列构型，使两列 $2D_i/n_i$ 的差趋于零，当且仅当 $\lambda\ge1$。接触点为 $\lambda=1$。后续[整数碰撞](EXACT_COLLISION.md)已构造无穷多组点数相同且整数缺陷完全相等的实例。

## 3. 两个精确舍入阈值

令 $R_f=\operatorname{round}(2D/n+f(b))-2$。固定 $\lambda>0$，要求对每一列 $n\to\infty,\ b\to\lambda/2$ 的点集，$R_f$ 最终等于规范权重。下表中每一行都是充要条件。

| 修正函数 | 普遍读出成立条件 | Lean 定理 |
| --- | --- | --- |
| $f=0$ | $\lambda^2<1/2$ | ordinary_readout |
| $f(b)=c b^2$，固定 $c\le2$ | $(4-c)(\lambda/2)^2<1/2$ | reads_iff |
| $f(b)=2b^2$ | $\lambda<1$ | centered_readout |
| 存在某个连续的 $f:\mathbb R\to\mathbb R$ | $\lambda<1$ | continuous_readout |

[BandReadout](BandReadout.lean) 中的二次修正给出只需点数和恰三点线数的公式

$$
w(S)=\operatorname{round}\left(\frac{2D}n+\frac{2D^2}{n^3}\right)-2.
$$

原始误差的极限区间为 $[-\lambda^2,0]$。修正量趋于 $\lambda^2/2$，把它平移到以零为中心的区间。若 $\lambda<1$，整个区间严格落在舍入半径内。

反方向在等号处也成立。对固定 $b'>0$，两端的实现要求连续修正满足
$4(b')^2-1/2\le f(b')\le1/2$，否则可在任意大规模实现严格的舍入错误。若在 $\lambda/2$ 右侧每一点都违反此约束，取 $b'_i=\lambda/2+1/(i+1)$ 并逐项选取失败例即可。这样不需要指定半整数平局如何打破。这一阶段只讨论连续加性修正。后续 [decoder_threshold](ExactCollision.lean) 利用精确碰撞证明了任意计数解码器的相同阈值。

## 4. 有限外侧界

取 $M=|B|$，令 $R$ 为空位集，$m$ 为 $R^2$ 中第三交点落在 $R$ 外的有序对数，包含对角线。由 [5.4C 的投影界](PencilPower.lean)，可选 $k^{36}\le C M^{17}$ 同时控制每个外点的母陪集割线方向数。这里用到全部有至少两个母点的方向，所以新产生的三点线也受控。

[window](BandFinite.lean) 证明

$$
m-6wk\le J\le m+4e(w-e)+12w+6+6wk.
$$

具体地，保留集的修正项介于 $m$ 和 $m+12r+6$ 之间，来自倍二纤维至多四点及拐点至多三个。外点最多破坏 $ek$ 条旧线，新增线按保留集二点线或外点对计费，上界为 $ek+\binom e2$。投影中心在曲线上及母点在无穷远的情况也计入。

关键消去为

$$
0\le m\le r^2,\qquad r^2+4e(w-e)=w^2.
$$

故无需假设 $e=o(w)$ 即可得到外侧界。[BandScale](BandScale.lean) 和 [BandLimits](BandLimits.lean) 以 $(n+w)/w^2\to\beta=1/\lambda^2$ 推出 $k/w\to0$，对全部模型统一成立。

## 5. 内侧构造

### 完整子群与一个剩余类

[BandHoles](BandHoles.lean) 在 $M=4\ell d$ 阶实循环母群中取模 $4\ell$ 投影的核 $U$。它有 $d$ 个点。再从模 4 等于 1 的层任选 $r-d$ 个点组成 $W$，删除 $R=U\cup W$。只需 $d\le r\le\ell d$。

群中第三标签为 $-(x+y)$。模 4 考察即可知，两点都在 $U$ 时补点仍属于 $U$。一旦有点属于 $W$，补点的标签模 4 为 2 或 3，落在 $R$ 外。因此

$$
m=r^2-d^2
$$

精确成立。取 [实曲线嵌入](RealSubgroups.lean)，零元已经删掉，余下的点都在仿射图内。[BandModels](BandModels.lean) 加入任意 $e$ 个不同外点，只要求避开母点集。无需为外点逐条避开割线。

### 固定有理斜率与首次越界

令 $N=n+w$。先固定正整数 $p,q$，使 $0<\beta q/(4p)<1$。置

$$
s=\left\lfloor\sqrt{\frac{N}{36pq}}\right\rfloor+1,\quad a=N\bmod 3,\quad
d_j=3q(s+j)+1,\quad \ell_j=3p(s-j)+a.
$$

[BandProduct](BandProduct.lean) 证明当 $s\ge8$ 时，$4\ell_0d_0>N$，$4\ell_s d_s\le N$。取首次不超过 $N$ 的下标 $j=t+1$。这些乘积与 $N$ 模 3 同余。由相邻两步的展开得到

$$
4\ell_jd_j+3e=N,\qquad t^2\le4s,\qquad 0\le e\le72pq(t+1).
$$

设 $d=d_j,\ell=\ell_j,r=w-2e$，则 $4\ell d-r+e=n$。当 $p,q$ 固定时，[BandRatios](BandRatios.lean) 证明 $e/w\to0$，$(d/w)^2\to\beta q/(4p)$，因而上述构造最终可用。由有限窗口得到

$$
J/w^2\to 1-\frac{\beta q}{4p}.
$$

这些目标在单位区间稠密。[BandCover](BandCover.lean) 通过紧致性提取有限子覆盖，包括两端。这避免了要求 $n+w$ 本身有接近 $w$ 的因子，也省去了逐点交换插值。形式化结论为 Hausdorff 收敛，未给出原纸稿提出的统一幂次速率。

## 复核入口

~~~lean
import research.translation.BandReadout
open Orchard.RealRows.TheoremC.Spectrum.Band
#check @critical_band
#check @offset_spectrum
#check @adjacent_iff
#print axioms critical_band
#print axioms continuous_readout
~~~

见[独立声明审计](../../scripts/verify_theorem_c.py)、[内核重放](../../scripts/replay_theorem_c.lean)与[复现说明](../../docs/REPRODUCIBILITY.md)。
