import ReverseLittlewoodOfford.Rational
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecificLimits.Basic

namespace ReverseLittlewoodOfford

noncomputable section
open Filter Topology

theorem continuous_parameterPoint : Continuous parameterPoint := by
  have h (t : ℝ) : 1+t^2 ≠ 0 := by positivity
  have he : parameterPoint = fun t : ℝ =>
      (((1-t^2)/(1+t^2) : ℝ) : ℂ) + ((2*t/(1+t^2) : ℝ) : ℂ)*Complex.I := by
    funext t
    exact (Complex.re_add_im (parameterPoint t)).symm
  rw [he]
  fun_prop (disch := assumption)

theorem strict_comparisons_open {n : ℕ} (q : Fin n → ℝ)
    (hq : ∀ e, ‖signedSum (fun i => parameterPoint (q i)) e‖ ≠ 1) :
    ∀ᶠ r : Fin n → ℝ in 𝓝 q, ∀ e,
      (‖signedSum (fun i => parameterPoint (r i)) e‖ < 1 ↔
        ‖signedSum (fun i => parameterPoint (q i)) e‖ < 1) ∧
      (1 < ‖signedSum (fun i => parameterPoint (r i)) e‖ ↔
        1 < ‖signedSum (fun i => parameterPoint (q i)) e‖) := by
  apply eventually_all.mpr
  intro e
  let f (r : Fin n → ℝ) := ‖signedSum (fun i => parameterPoint (r i)) e‖
  have hf : Continuous f := by
    unfold f signedSum
    exact (continuous_finset_sum _ fun i _ =>
      continuous_const.mul (continuous_parameterPoint.comp (continuous_apply i))).norm
  rcases lt_or_gt_of_ne (hq e) with h | h
  · filter_upwards [(hf.tendsto q).eventually_lt_const h] with r hr
    exact ⟨iff_of_true hr h,iff_of_false (not_lt.mpr hr.le) (not_lt.mpr h.le)⟩
  · filter_upwards [(hf.tendsto q).eventually_const_lt h] with r hr
    exact ⟨iff_of_false (not_lt.mpr hr.le) (not_lt.mpr h.le),iff_of_true hr h⟩

def pointFamily {n : ℕ} (q : Fin n → ℚ) : UnitFamily n :=
  fun i => ⟨parameterPoint (q i), parameterPoint_unit _⟩

def boundaryFree {n : ℕ} (V : UnitFamily n) : Prop :=
  ∀ e, ‖signedSum (fun i => (V i).val) e‖ ≠ 1

def distinctDirections {n : ℕ} (V : UnitFamily n) : Prop :=
  ∀ i j, i ≠ j → (V i).val ≠ (V j).val ∧ (V i).val ≠ -(V j).val

theorem perturb_rational {n : ℕ} (q : Fin n → ℚ) (hq : ∀ i, |(q i : ℝ)| < 1)
    (hb : boundaryFree (pointFamily q)) :
    ∃ r : Fin n → ℚ, distinctDirections (pointFamily r) ∧ boundaryFree (pointFamily r) ∧
      successful (pointFamily r) = successful (pointFamily q) := by
  classical
  let r (k : ℕ) (i : Fin n) : ℚ := q i + (i.val : ℚ)*(1/(k+1))
  have lim (i : Fin n) : Tendsto (fun k => (r k i : ℝ)) atTop (𝓝 (q i : ℝ)) := by
    simpa [r] using (tendsto_const_nhds (x := (q i : ℝ))).add
      (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (i.val : ℝ))
  have hright : ∀ᶠ k in atTop, ∀ i, |(r k i : ℝ)| < 1 :=
    eventually_all.mpr fun i => (lim i).abs.eventually_lt_const (hq i)
  have hinj : ∀ᶠ k in atTop, Function.Injective (r k) := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases he : q i = q j
    · apply Eventually.of_forall
      intro k hh
      have hp : (1/(k+1) : ℚ) ≠ 0 := by positivity
      simp only [r, he, add_right_inj, mul_left_inj' hp] at hh
      apply Fin.ext
      exact_mod_cast hh
    · have hd : (q i : ℝ) ≠ (q j : ℝ) := by exact_mod_cast he
      filter_upwards [((lim i).sub (lim j)).eventually_ne (sub_ne_zero.mpr hd)] with k hk h
      exact False.elim (hk (by rw [h, sub_self]))
  let length (p : Fin n → ℚ) (e : Signing n) := ‖signedSum (fun i => (pointFamily p i).val) e‖
  have hlength (e : Signing n) : Tendsto (fun k => length (r k) e) atTop (𝓝 (length q e)) := by
    apply Tendsto.norm
    apply tendsto_finset_sum
    intro i _
    exact tendsto_const_nhds.mul ((continuous_parameterPoint.tendsto (q i)).comp (lim i))
  have hsign : ∀ᶠ k in atTop, ∀ e, length (r k) e ≠ 1 ∧ (length (r k) e ≤ 1 ↔ length q e ≤ 1) := by
    apply eventually_all.mpr
    intro e
    rcases lt_or_gt_of_ne (hb e) with h | h
    · filter_upwards [(hlength e).eventually_lt_const h] with k hk
      exact ⟨hk.ne, iff_of_true hk.le h.le⟩
    · filter_upwards [(hlength e).eventually_const_lt h] with k hk
      exact ⟨hk.ne', iff_of_false (not_le.mpr hk) (not_le.mpr h)⟩
  obtain ⟨k,hr,hi,hs⟩ := (hright.and (hinj.and hsign)).exists
  refine ⟨r k, ?_, fun e => (hs e).1, ?_⟩
  · intro i j hij
    refine ⟨fun he => hij (hi (by exact_mod_cast parameterPoint_injective he)), ?_⟩
    intro ha
    have hh := congrArg Complex.re ha
    change (parameterPoint (r k i)).re = -(parameterPoint (r k j)).re at hh
    linarith [parameterPoint_right (hr i), parameterPoint_right (hr j)]
  · ext e
    simp only [successful, Finset.mem_filter, Finset.mem_univ, true_and]
    exact (hs e).2

theorem rational_upper_bound {m : ℕ} (hm : 2 ≤ m) :
    ∃ V : UnitFamily (2*m+1), (∀ i, RationalPoint (V i).val) ∧ boundaryFree V ∧
      distinctDirections V ∧ count V = 2^(m-1) := by
  let n := 2*m+1
  have ho : Odd n := ⟨m,rfl⟩
  have hn : 5 ≤ n := by dsimp [n]; omega
  obtain ⟨v,ht,hz,hc⟩ := integer_parameters ho hn
  let K := mass v
  have hk : 1 ≤ K := ht
  have hb (i) : |v i| ≤ K := Finset.single_le_sum (fun j _ => abs_nonneg (v j)) (Finset.mem_univ i)
  let q (i : Fin n) : ℚ := 1/(4*(n:ℚ)*(K:ℚ)^2) * v i
  have hq (i) : (q i : ℝ) = scale n K * v i := by simp [q, scale]
  have hf : pointFamily q = realization v K := by
    ext i : 2
    simp [pointFamily, realization, hq]
  obtain ⟨_,hfree,hcount⟩ := rational_realization_bound ho v K hk hb hz
  have hr (i) : |(q i : ℝ)| < 1 := by
    have hk' : (1:ℝ) ≤ K := by exact_mod_cast hk
    have hn' : (5:ℝ) ≤ n := by exact_mod_cast hn
    have hk0 : (0:ℝ) < K := by linarith
    have hbd : |(v i : ℝ)| ≤ K := by exact_mod_cast hb i
    rw [hq,abs_mul,abs_of_pos (scale_pos (by omega) hk)]
    calc
      _ ≤ scale n K * K := mul_le_mul_of_nonneg_left hbd (scale_pos (by omega) hk).le
      _ = 1/(4*(n:ℝ)*K) := by dsimp [scale]; field_simp; ring
      _ < 1 := by rw [div_lt_one (by positivity)]; nlinarith [mul_le_mul hn' hk' (by norm_num) (by positivity)]
  obtain ⟨r,hd,hb',hs⟩ := perturb_rational q hr (hf ▸ hfree)
  refine ⟨pointFamily r, fun i => parameterPoint_rational _, hb', hd, ?_⟩
  change (successful (pointFamily r)).card = _
  rw [hs, hf, ← count, hcount, hc]
  have he : m-1 = (n-5)/2 + 1 := by dsimp [n]; omega
  rw [he, pow_succ, Nat.mul_comm]

end
end ReverseLittlewoodOfford
