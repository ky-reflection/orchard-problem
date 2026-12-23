# 主论文的定理清单与证明依赖

**当前验收状态。** [定理 C 的 Lean 记录](C_LEAN.md)给出无额外前提的证明和复核步骤。旧稿中不同的中间论证仍按候选处理。

建议题目：**Quantitative stability and defect quantization for the real orchard problem**。

本清单以低于临界尺度的量子化为主线。写 $D=\binom n2-3t_3$。完整模型 $B$ 是实不可约三次曲线光滑点群上的闭陪集。空位 $r=|B\setminus S|$，外点 $e=|S\setminus B|$，权重 $w=r+2e$，偏移 $J=(w+2)n-2D$。这里的“纸面”表示本轮给出推导供审查，尚无独立外部复核。“候选”表示有重大新接口需要先反查。只有带 Lean 来源的声明已由内核验证。

## 已验证的稳定性定理 C

[英文导读](../../docs/formalization/STABILITY.md) · [Lean 证明](PComplete.lean) · [实数幂与有限子群表述](CSemantics.lean) · [验收记录与依赖图](C_LEAN.md)

对充分大的 $n$，所有满足 $D\le n^{1.5001}$ 的实平面构型都存在完整封闭陪集 $B$，满足 $|S\triangle B|\le1254\max(1,\lceil D/n\rceil)$。所以对任意固定 $C_0>0$，当 $D\le C_0n^{3/2}$ 时存在 $O_{C_0}(\sqrt n)$ 删补模型。[规范定量稳定性](CANONICAL.md)在同一尺度上证明了规范化射影点集唯一、最近距离双向界和竞争陪集分离。[规范权重与最近整数读出](SUBCRITICAL.md)已通过 Lean。[临界谱带和读出阈值](CRITICAL_BAND.md)也已通过 Lean。

实际证明以实根分支次序和分块得到专用关联界，再以四点窗控制固定点的总覆盖量。删去小集合点对及大固定点连线上的原点，直接得到并发。等差段覆盖、跨束网格排除和最少漏配行给出主束，有限加法障碍迫使大三次支撑出现。早期[纸稿](SQRT_BARRIER.md)采用的外部关联定理及固定点图三角形计数均未进入最终证明。

## 1. 量子化主线

[规范权重与量子化验收记录](QUANTIZATION_LEAN.md) 区分实际形式化结论和下表中更强的纸面目标。对 $D=o(n^{3/2})$，规范权重读出误差趋零等价于被外点破坏的不同旧三点线总数 $L=o(n)$。这里的 $L$ 是线数，与表中谱带命题 L 的编号无关。

| 编号 | 拟陈述 | 范围和证据 | 必要输入 |
| --- | --- | --- | --- |
| S | 若 $D\le bn,\ n\ge10^7b^2$，则存在唯一 $w\le2b-2$ 的母点集 | 所有实点集，正整数 $b$。[Lean](QuantitativeStability.lean) | 排列预算、[配偶对](ConicPairs.lean)、[大支撑](QuadraticSupport.lean)、平移损失、删补代价、[恢复唯一性](HoleUnique.lean) |
| A | $k(p,B)\ll M^{4/9}(1+\log M)$ | 左列为[纸面指数](PROJECTION_FIXED.md)。[Lean](Subcritical.lean) 证明 $k^{36}\le C M^{17}$，足够用于 Q | 弦对合、圆周期、三次根、十列行列式 |
| B | $-5r-6eK\le J\le w^2-3er+6e\min(r,K)+6+12r+36e$ | 已验证[一般恒等式](QuantizedEdits.lean)与[充分误差界](QuantizationBound.lean)。更细常数见[组合复算](QUANTIZATION_AUDIT.md) | [纯删除 Lean 恒等式](ManyCount.lean)或容斥、六切线界、抽象外点上界 $K$ |
| Q | $D=o(n^{3/2})$ 时，$2D/n=w+2+o(1)$，最终 $w=\operatorname{round}(2D/n)-2$ | 全体实点集的[无条件定理](Subcritical.lean) | Lean 使用规范定理 C、删补界及 ray_power |
| T | 对任意 $0<c<1$，存在 $D\sim cn^{3/2}/2$ 且 $2D/n=r+2-c^2+o(1)$ 的实构型 | 已验证[临界反例族](CriticalScale.lean)，任意连续参数的纯删除版本仍属纸面。规范权重版见 L | 实循环子群、纯删除式。不依赖 A 或 C |
| L | $w/\sqrt n\to\lambda>0$ 时，$J/w^2$ 的可达集合按 Hausdorff 距离趋于 $[0,1]$ | [固定权重](CriticalBand.lean)与[观测极限](CriticalSpectrum.lean)均通过 Lean | 有限窗口、模 4 空位构造、固定有理斜率、紧致性 |
| 整数碰撞 | 对每个 $k\ge3$，令 $w=6k,n=w(w+1)$，有同点数、同三点线数、规范权重相差一的纯删除构型 | [有限构造](CollisionPair.lean) | 临界循环母群、删补恒等式、唯一恢复半径 |
| 完整重数分布 | 即使给出所有 $t_k$，$k\ge2$，普遍恢复的固定正尺度阈值仍是 $\lambda<1$ | [Lean](MultiplicityCollision.lean#L111) | 无四点线、普通线恒等式、精确碰撞 |
| 任意计数解码 | 对固定 $\lambda>0$，存在仅用 $(n,t_3)$ 的普遍最终正确解码器当且仅当 $\lambda<1$ | [Lean](ExactCollision.lean) | 二次修正、精确整数碰撞、外点扩张 |
| 连续修正 | 当 $D/n^{3/2}\to\lambda/2>0$，存在普遍有效的连续加性舍入修正当且仅当 $\lambda<1$ | [Lean](BandReadout.lean) | L 的两端、从右逼近的对角序列 |

S、Q、T、L 适合列为主结果。A、B 各自承担一个独立引理。Q 与 T 确定的是**半整数逼近**的临界量级，不能据此推断几何稳定性也在该量级失效。L 不保证每个有限 $n$ 上所有整点可达。

### 证明依赖

| 结论 | 实际使用的输入 | 状态 |
| --- | --- | --- |
| Q | 规范定理 C 给出模型与删补规模。有限平移刚性、带权 Rolle 递降与三次行列式给出 $K^{36}\le C M^{17}$。删补误差界与外点界合成 [subcritical](Subcritical.lean)。 | Lean |
| T 的分离例 | 循环母群、纯删除计数与开球内的唯一解码。独立于外点界。 | Lean |
| L 的外侧控制 | [有限窗口](BandFinite.lean) 同时对新增和损失的线使用 grid_power。修正项和 $4e(w-e)$ 相加后至多 $w^2+O(w)$。 | Lean |
| L 的内侧逼近 | [模 4 空位](BandHoles.lean)、[乘积调整](BandProduct.lean)与[有限覆盖](BandCover.lean)。 | Lean |

上表中 Q 的形式化证明使用定理 C。早期纸面路线以显式稳定性 S 代替定理 C，所需的投影估计仅为 $K=O(\sqrt M)$。两条路线都无需变次数多对数界。

## 2. 扩展与候选

| 编号 | 内容 | 依赖及边界 |
| --- | --- | --- |
| R | 对称差严格小于观测规模 $1/3$ 时的模型唯一性及边界例 | [原稿第 5 节](QUANTIZATION.md)，[唯一性和边界例已在 Lean 中证明](SharpRecovery.lean)，见[嵌套构造](NestedCosets.lean)。显式割线恢复用 $K=o(M)$，固定低于 $1/3$ 的误差比例 |
| E | 当 $J/w^2\to0$ 时出现嵌套子陪集 | [原稿第 5 节](QUANTIZATION.md)，要求 $w\to\infty,\ w=o(n),\ K=o(w)$。A 可处理临界尺度 |
| F | $D=O(n)$ 时常数宽度的双侧谱带 | 要求 $K=O(1)$ 或别的全局补偿，保留 [一致 Mordell–Lang 路线](SPECTRUM.md)，不作为固定次数证明的推论 |

## 3. 复核顺序

- **投影独立复核**。先按 [A](PROJECTION_FIXED.md) 逐个验证特殊投影、奇异点、前缀 Wronskian 和十列差商，不要求复核原稿的可变次数。
- **计数独立复核**。在 [B](QUANTIZATION_AUDIT.md) 中将 $K$ 当作符号，不引用任何投影定理。核对破坏按线去重、近乘积余差被 3 整除以及内外速率区别。
- **稳定性复核**。运行 [专用检查脚本](../../scripts/verify_theorem_c.py) 检查定理 C。旧稿的[分步审计](C_AUDIT.md)保留作历史记录。
- **机械复核**。仓库根目录运行 `lake build OrchardSpectrum` 与 `python -B scripts/audit_formalization.py`。详见 [Lean 入口](SPECTRUM_LEAN.md)。这两项不检查三份新纸面论证的数学正确性。

本清单保留了尚待复核的研究草稿。尚未完成优先权检索、独立审稿或正式论文排版，不建议把当前草稿当作定稿发布。
