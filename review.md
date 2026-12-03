# 新版 `main.tex` 与 Lean 证明复审

**结论（2026-12-03）：通过。** 本次核对的是新增第 2 节 *Preliminaries* 的五节稿。正文共有 **10 个编号结果**。逐项核对后，未发现主定理、上下界或新增预备定理存在假设变强、结论变弱或证明缺口的情况。新增两项中，Harris 不等式已有项目声明，Hall 定理由锁定版本的 mathlib 提供。两者在新版论文中采用的确切形式均已另行通过 Lean 检查。[新版正文](main.tex#L174) · [本轮构建与审计日志](.lake/review-034e3e4a.log)

**版本辨识。** 本次 `main.tex` 的 SHA-256 为 `034e3e4ac4ac22cf6b98e0dc8c82e79a83ed5f996e4bd33f0b5cecf2f9e13b53`，旧稿以 `9d4250d2` 开头。项目根目录的 `main.pdf` 仍与旧 PDF 的摘要相同。`goal.md`、`STATUS.md` 和 `paper_mapping.md` 也沿用旧稿的范围或编号。下表的编号和行号均按本次 TeX 正文给出。[旧版摘要](goal.md#L3) · [旧版验证范围](STATUS.md#L3) · [旧版对照表](paper_mapping.md)

## 新增第 2 节及两处修订

1. **Harris 不等式（引理 2.1）。** 对任意 $k\ge0$ 及两个上闭事件 $C,D$，`harris_cube` 给出 $|C||D|\le 2^k|C\cap D|$。整个符号立方体有 $2^k$ 个带标签的元素，按其基数归一化两次，正好得到 $\Pr(C)\Pr(D)\le\Pr(C\cap D)$。附录在 Lean 中以概率形式验证了这一推导，包含 $k=0$。新版中按维数归纳的证明是 TeX 注释；正文引用 Harris，Lean 使用 mathlib 的 Harris–Kleitman 不等式。[论文](main.tex#L228) · [计数形式](ReverseLittlewoodOfford/Matching.lean#L89) · [均匀概率](ReverseLittlewoodOfford/Plane.lean#L40)
2. **Hall 定理（定理 2.2）。** 对任意等势有限两部 $X,Y$ 和邻接关系 $r$，mathlib 从所有 $S\subseteq X$ 满足 $|S|\le|N(S)|$ 推出沿边的单射 $X\to Y$。有限等势使它成为双射，其边集恰好覆盖每个顶点一次。附录验证了完整的一般陈述。项目在 `match_upper_half` 中对每个 $S$ 证明邻域条件，又显式用等势得到双射。因此，新版引理 4.1 对两项预备定理的调用均有依据。[论文](main.tex#L262) · [项目中的 Hall 条件与应用](ReverseLittlewoodOfford/Matching.lean#L12) · [正文中的调用](main.tex#L614)
3. **平面变换与标签。** 新版把重排、逐个取反、整体旋转的计数不变性集中到第 2 节。Lean 用单位复数乘法表示绕原点的旋转，用布尔符号表示逐个取反；附录检查了三种变换同时作用时的 $G(V')=G(V)$。`sorted_representatives` 仍用原标签的置换排序，重合方向可分别计数。[论文](main.tex#L193) · [三个不变性声明](ReverseLittlewoodOfford/Angles.lean#L12) · [带标签的排序](ReverseLittlewoodOfford/Angles.lean#L70)
4. **两项建议均已进入正文。** 式 (3.4) 后已区分偶性、零点值、内点二阶导数和闭区间凸性的依据，后续 $2t_i=1$ 的边界值也适用。引理 4.1 已改为在 $W=0$ 时按末位符号分半。Lean 选任意一个固定坐标；即便所有权重都是零，上半部仍上闭，整体取反仍交换上下两半。这正是后续匹配所需的性质。[新版凸性说明](main.tex#L383) · [闭区间凸性](ReverseLittlewoodOfford/Geometry.lean#L24) · [二阶导数](ReverseLittlewoodOfford/GapDeriv.lean#L21) · [新版平局规则](main.tex#L603) · [Lean 平局规则](ReverseLittlewoodOfford/Matching.lean#L108)

## 十个编号结果的对应关系

| 新稿结果 | 核实的命题与证明要点 | Lean 依据 |
|---|---|---|
| [定理 1.1](main.tex#L97) | 每个奇数 $n=2m+1\ge5$ 的最小计数为 $2^{m-1}$，概率为 $2^{-(n+3)/2}$。同一个有理单位向量族达到最小值，且对所有符号和排除边界。 | [`main_theorem`](ReverseLittlewoodOfford/Main.lean#L24) · [`odd_minimum`](ReverseLittlewoodOfford/Main.lean#L52) |
| [引理 2.1](main.tex#L228) | 任意维数的均匀符号立方体上，两个上闭事件正相关。 | [`harris_cube`](ReverseLittlewoodOfford/Matching.lean#L89) 和附录 `harrisProbability` |
| [定理 2.2](main.tex#L262) | 任意等势有限二部图满足 Hall 邻域条件时存在完美匹配。项目通过库定理取得沿边单射，再用等势得到满射。 | [库接口清单](scripts/LibraryTypes.lean#L13) · [实际应用](ReverseLittlewoodOfford/Matching.lean#L54) 和附录 `hallPerfect` |
| [引理 3.1](main.tex#L306) | 从任意输入选出最小费用锚点；配对区间的前缀、后缀长度至多为 $s/2$，非负单调不增 $C^1$ 核的积分上界对原集合和反射集合都成立。 | [锚点构造](ReverseLittlewoodOfford/Prefix.lean#L69) · [`length_and_weighted_bounds`](ReverseLittlewoodOfford/Prefix.lean#L233) |
| [引理 3.2](main.tex#L391) | 每个配对和距锚点线段至多 1；同时得到两个坐标界和“可补全当且仅当 $f(B)\le\lvert A\rvert$”。等号计入闭盘。 | [`location`](ReverseLittlewoodOfford/Location.lean#L125) · [`location_segment`](ReverseLittlewoodOfford/Location.lean#L167) |
| [引理 3.3](main.tex#L521) | 正类或负类中任意子族均满足 $0\le b(J)\le1/2$ 和 $f(2b(J))\le2a(J)$；弱符号条件允许零竖分量。 | [`subfamily_displacement`](ReverseLittlewoodOfford/Subfamily.lean#L148) |
| [引理 4.1](main.tex#L589) | $k\ge1$ 且权重非负时，整个立方体可分成逐坐标有序、加权和夹住零的二元组。等价映射保证每个符号选择恰好出现一次。 | [`monotone_matching`](ReverseLittlewoodOfford/Matching.lean#L108) · [`matching_partition`](ReverseLittlewoodOfford/ClassPairs.lean#L21) |
| [命题 4.2](main.tex#L647) | 每个四元块中至少两个有标号选择可补全。从每对第二个端点可恢复原符号，即使弦长为零仍为单射。因此对每个 $m\ge1$ 和每个原始向量族都有 $G(V)\ge2^{m-1}$。 | [`two_of_four`](ReverseLittlewoodOfford/Blocks.lean#L20) · [`paired_lower`](ReverseLittlewoodOfford/Counting.lean#L22) · [单射与一般下界](ReverseLittlewoodOfford/Lower.lean#L40) |
| [引理 5.1](main.tex#L783) | 五元组 $(-4,-3,0,3,4)$ 在总符号为 1 的层上恰有一个负值。设 $T=\sum_i\lvert\lambda_i\rvert$，追加两个 $3T$ 使负值数翻倍并保持非零；归纳得到 $2^{(n-5)/2}$ 个负值。 | [五元基例](ReverseLittlewoodOfford/Integer.lean#L81) · [翻倍递推](ReverseLittlewoodOfford/Integer.lean#L108) · [`integer_parameters`](ReverseLittlewoodOfford/Integer.lean#L156) |
| [引理 5.2](main.tex#L849) | 对任意满足假设的整数族，取 $K=\max_i\lvert\lambda_i\rvert$ 和 $\tau=1/(4nK^2)$。总符号为 1 时归一化误差至多 $1/4$，故保留非零整数 $Q$ 的符号；取反处理 $-1$ 层，绝对值至少 3 的层严格在盘外。于是无边界，且总计数为负值数的两倍。 | [误差界](ReverseLittlewoodOfford/Rational.lean#L107) · [分层与取反](ReverseLittlewoodOfford/Rational.lean#L239) · [精确最大值版本](ReverseLittlewoodOfford/Rational.lean#L287) |

主定理中的 $G(V)$ 始终按**带标签的符号选择**计数，条件是范数 $\le1$。Lean 将任意向量族的下界与一个极值见证的上界合并，再除以 $2^n$；有理性、避开边界和方向两两不同都属于该见证。其余结论也已核实：$p_1(1)=1$、$p_3(1)=1/4$、正偶数时 $p_n(1)=0$，沿奇数的 $p_n(1)^{1/n}$ 趋于 $1/\sqrt2$。[计数定义](ReverseLittlewoodOfford/Plane.lean#L16) · [上下界合并](ReverseLittlewoodOfford/Main.lean#L9) · [有理摄动](ReverseLittlewoodOfford/Attainment.lean#L48) · [一元](ReverseLittlewoodOfford/Plane.lean#L79) · [三元](ReverseLittlewoodOfford/Three.lean#L113) · [正偶数](ReverseLittlewoodOfford/Plane.lean#L133) · [奇数极限](ReverseLittlewoodOfford/Main.lean#L60)

## 证明路线中的局部差别

- **核积分和凸性。** 论文用分部积分推得加权界；Lean 对核的超水平集分层积分，只需连续性即可推出论文的 $C^1$ 版本。论文用二阶导数和端点连续性推出凸性；Lean 直接在闭区间证明凸性，并单独验证内点导数公式。[论文核估计](main.tex#L353) · [分层积分](ReverseLittlewoodOfford/Kernel.lean#L10) · [凸性证明](ReverseLittlewoodOfford/Geometry.lean#L24)
- **空类与计数重数。** 论文给空类加一个零权重符号；Lean 把两类分别扩到完整的 $m$ 维立方体，类外坐标权重取零。`shuffle` 是双射，每个真实选择有恰好 $2^m$ 个表示，消去这个共同因子即可得到同一下界。[论文处理](main.tex#L642) · [双射与计数](ReverseLittlewoodOfford/Counting.lean#L11)
- **有理见证的尺度。** 引理 5.2 对论文指定的最大值 $K$ 成立。主定理构造见证时调用更一般的上界版本，取 $K=\sum_i\lvert\lambda_i\rvert$；这可改变见证坐标，保留所需误差界、计数和无边界性质。[论文构造](main.tex#L849) · [Lean 的尺度选择](ReverseLittlewoodOfford/Attainment.lean#L100)
- **三元下界。** 论文以命题 4.2 取 $m=1$ 得到一个成功符号，Lean 用平面中三个向量的 Gram 行列式为零独立证明这一步。二者随后都用整体取反得到至少两个成功符号，并用等边构型达到等号。[论文末段](main.tex#L967) · [Lean 的三元证明](ReverseLittlewoodOfford/Three.lean#L25)

## 机器验证与复现

| 本次检查 | 结果 |
|---|---|
| 版本及构建 | Lean 4.19.0（`6caaee842e94`），mathlib v4.19.0（`c44e0c8ee63ca166450922a373c7409c5d26b00b`）。核对了 9 个依赖的锁定提交。将 28 个验证输入逐文件比对后，在新的临时目录复用依赖缓存、从源码构建项目。 |
| 完整项目检查 | `lake build` 成功；20 个子模块和 1 个顶层模块逐文件以 `-DwarningAsError=true` 检查通过。39 个库接口及 119 个项目声明检查通过。 |
| 传递公理 | `Audit.lean` 对 281 个项目数学声明及其依赖进行审计，通过。白名单为 `propext`、`Classical.choice`、`Quot.sound`；未发现 `sorryAx` 或白名单外公理依赖。附录的三个新陈述也各自通过类型检查和公理检查。 |
| TeX 内部引用 | 跳过注释后，29 个有效标签均唯一，45 处 `\ref` 或 `\eqref` 均能解析。 |

28 个 Lean 源码、配置及检查脚本的合并 SHA-256 为 `cf74fb464973d766184fa1049eeaaa82ed069a7a0e7b8f0cbd40957e7b1cc100`，与上一轮相同。在项目根目录、使用锁定工具链并备好依赖缓存后，运行 `bash scripts/check.sh` 可复现项目检查。[构建脚本](scripts/check.sh) · [审计范围与白名单](scripts/Audit.lean) · [本轮日志](.lake/review-034e3e4a.log)

<details>
<summary>附录 · 可复现的新版第 2 节补充检查（Lean）</summary>

将下面代码保存为临时 Lean 文件，在项目根目录执行 `lake env lean -DwarningAsError=true 文件路径`。三个声明分别检查 Harris 的概率形式、Hall 的一般完美匹配形式和组合变换的计数不变性。

```lean
import ReverseLittlewoodOfford
open ReverseLittlewoodOfford
namespace PaperRecheck

theorem harrisProbability {k : ℕ} (C D : Finset (Signing k))
    (hc : IsUpperSet (C : Set (Signing k))) (hd : IsUpperSet (D : Set (Signing k))) :
    uniformProbability C * uniformProbability D ≤ uniformProbability (C ∩ D) := by
  have h : (C.card : ℝ) * D.card ≤ (2 : ℝ)^k * (C ∩ D).card := by
    exact_mod_cast harris_cube C D hc hd
  have hp : (0 : ℝ) < 2^k := by positivity
  simp only [uniformProbability, cube_card, Nat.cast_pow, Nat.cast_ofNat]
  rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hp hp) hp]
  nlinarith only [mul_le_mul_of_nonneg_right h hp.le]

open Classical in
theorem hallPerfect {X Y : Type*} [Fintype X] [Fintype Y]
    (r : X → Y → Prop) (same : Fintype.card X = Fintype.card Y)
    (hall : ∀ S : Finset X, S.card ≤ (Finset.univ.filter (fun y => ∃ x ∈ S, r x y)).card) :
    ∃ e : X ≃ Y, ∀ x, r x (e x) := by
  classical
  obtain ⟨f, hf, hrel⟩ := (Fintype.all_card_le_filter_rel_iff_exists_injective r).mp hall
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2 ⟨hf,same⟩),hrel⟩

theorem simultaneousInvariance {n : ℕ} (V W : UnitFamily n) (p : Equiv.Perm (Fin n))
    (b : Signing n) (u : ℂ) (hu : ‖u‖ = 1)
    (hW : ∀ i, (W i).val = if b i then u*(V (p i)).val else -(u*(V (p i)).val)) :
    count W = count V := by
  let U : UnitFamily n := fun i => ⟨u*(V (p i)).val, by rw [norm_mul,hu,(V (p i)).property,one_mul]⟩
  exact (count_negations U W b hW).trans ((count_rotation (V ∘ p) U u hu (fun _ => rfl)).trans (count_reindex V p))

#print axioms harrisProbability
#print axioms hallPerfect
#print axioms simultaneousInvariance
end PaperRecheck
```

</details>
