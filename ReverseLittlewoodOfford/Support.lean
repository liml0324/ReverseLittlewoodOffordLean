import ReverseLittlewoodOfford.Geometry
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Algebra.Order.Round

namespace ReverseLittlewoodOfford

open Real Set MeasureTheory
noncomputable section

def excess (g x : ℝ) := max (|cos (x-g)|-|cos x|) 0

theorem continuous_excess (g : ℝ) : Continuous (excess g) := by unfold excess; fun_prop

private theorem cosine_difference (x g : ℝ) :
    cos (x-g)^2-cos x^2 = sin g * sin (2*x-g) := by
  rw [cos_sub,sin_sub,sin_two_mul,cos_two_mul]
  linear_combination cos x ^ 2 * (sin_sq_add_cos_sq g) + sin g ^ 2 * (sin_sq_add_cos_sq x)

theorem support_integral_quadrant (g : ℝ) (hg : g ∈ Icc 0 (π/2)) :
    (∫ x in (0:ℝ)..π, excess g x) = 2*(sin (g/2)+cos (g/2)-1) := by
  let h := g/2
  let c := π/2+h
  have h₀ : 0 ≤ h := by dsimp [h]; linarith [hg.1]
  have hh : h ≤ π/2 := by dsimp [h]; linarith [hg.2,pi_pos]
  have hc : c ≤ π := by dsimp [c]; linarith
  have hmid : π/2 ≤ c := by dsimp [c]; linarith
  have hg' : 2*h = g := by dsimp [h]; ring
  have sg := sin_nonneg_of_nonneg_of_le_pi hg.1 (by linarith [hg.2,pi_pos])
  have off (x) (ht : sin (2*x-g) ≤ 0) : excess g x = 0 := by
    have hd := mul_nonpos_of_nonneg_of_nonpos sg ht
    have hs : |cos (x-g)|^2 ≤ |cos x|^2 := by
      simp only [sq_abs]
      linarith [cosine_difference x g]
    exact max_eq_right (sub_nonpos.mpr ((sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mp hs))
  have on (x) (hx : x ∈ Icc h c) : excess g x = cos (x-g)-|cos x| := by
    have ht : sin (2*x-g) ≥ 0 := sin_nonneg_of_nonneg_of_le_pi (by linarith [hx.1])
      (by have := hx.2; dsimp [c] at this; linarith)
    have hd := mul_nonneg sg ht
    have hs : |cos x|^2 ≤ |cos (x-g)|^2 := by simp only [sq_abs]; linarith [cosine_difference x g]
    have hp := (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mp hs
    rw [excess, max_eq_left (sub_nonneg.mpr hp), abs_of_nonneg (cos_nonneg_of_mem_Icc (x := x-g) ?_)]
    constructor
    · linarith [hx.1,hg.2]
    · have := hx.2; dsimp [c] at this; linarith
  have left : (∫ x in (0:ℝ)..h, excess g x) = 0 := by
    calc
      _ = ∫ _ in (0:ℝ)..h, (0:ℝ) := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le h₀]
        intro x hx
        exact off x (sin_nonpos_of_nonnpos_of_neg_pi_le (by linarith [hx.2]) (by linarith [hx.1,hg.2,pi_pos]))
      _ = _ := by simp
  have right : (∫ x in c..π, excess g x) = 0 := by
    calc
      _ = ∫ _ in c..π, (0:ℝ) := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le hc]
        intro x hx
        apply off
        rw [show 2*x-g = (2*x-g-π)+π by ring,sin_add_pi]
        exact neg_nonpos.mpr (sin_nonneg_of_nonneg_of_le_pi
          (by have := hx.1; dsimp [c] at this; linarith) (by linarith [hx.2,hg.1]))
      _ = _ := by simp
  have j1 : (∫ x in h..(π/2), |cos x|) = 1-sin h := by
    calc
      _ = ∫ x in h..(π/2), cos x := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le hh]
        exact fun x hx => abs_of_nonneg (cos_nonneg_of_mem_Icc ⟨by linarith [hx.1,pi_pos],hx.2⟩)
      _ = _ := by simp
  have j2 : (∫ x in (π/2)..c, |cos x|) = 1-cos h := by
    calc
      _ = ∫ x in (π/2)..c, -cos x := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le hmid]
        exact fun x hx => abs_of_nonpos (cos_nonpos_of_pi_div_two_le_of_le hx.1 (by linarith [hx.2,pi_pos]))
      _ = _ := by simp [intervalIntegral.integral_neg,c,add_comm (π/2) h, sin_add_pi_div_two]
  have full := intervalIntegral.integral_add_adjacent_intervals
    ((continuous_excess g).intervalIntegrable (μ := volume) (a := 0) (b := h))
    ((continuous_excess g).intervalIntegrable h c)
  have full' := intervalIntegral.integral_add_adjacent_intervals
    ((continuous_excess g).intervalIntegrable (μ := volume) (a := 0) (b := c))
    ((continuous_excess g).intervalIntegrable c π)
  have jj := intervalIntegral.integral_add_adjacent_intervals
    (continuous_cos.abs.intervalIntegrable (μ := volume) (a := h) (b := π/2))
    (continuous_cos.abs.intervalIntegrable (π/2) c)
  have mid : (∫ x in h..c, excess g x) =
      (∫ x in h..c, cos (x-g))-(∫ x in h..c, |cos x|) := by
    rw [← intervalIntegral.integral_sub]
    · apply intervalIntegral.integral_congr
      rw [uIcc_of_le (hh.trans hmid)]
      exact on
    · exact (continuous_cos.comp (continuous_id.sub continuous_const)).intervalIntegrable _ _
    · exact continuous_cos.abs.intervalIntegrable _ _
  rw [intervalIntegral.integral_comp_sub_right, integral_cos,
    show c-g = π/2-h by dsimp [c]; linarith,
    show h-g = -h by linarith, sin_pi_div_two_sub, sin_neg] at mid
  change _ = 2*(sin h+cos h-1)
  linarith

theorem support_integral_quadrant_le (g : ℝ) (hg : g ∈ Icc 0 (π/2)) :
    (∫ x in (0:ℝ)..π, excess g x) ≤ sin g := by
  rw [support_integral_quadrant g hg, show sin g = 2*sin (g/2)*cos (g/2) by
    conv_lhs => rw [show g = 2*(g/2) by ring, sin_two_mul]]
  nlinarith [mul_nonneg (sub_nonneg.mpr (sin_le_one (g/2))) (sub_nonneg.mpr (cos_le_one (g/2)))]

/-- Fold an arbitrary angle into the first quadrant, retaining both absolute components. -/
theorem support_integral (g : ℝ) :
    ∃ η ∈ Icc 0 (π/2), cos η = |cos g| ∧ sin η = |sin g| ∧
      (∫ x in (0:ℝ)..π, excess g x) = 2*(sin (η/2)+cos (η/2)-1) ∧
      (∫ x in (0:ℝ)..π, excess g x) ≤ |sin g| := by
  let z : ℂ := ⟨|cos g|,|sin g|⟩
  let η := z.arg
  have hn : ‖z‖ = 1 := by
    have hs := norm_sq_coordinates z
    change ‖z‖ ^ 2 = |cos g|^2+|sin g|^2 at hs
    rw [sq_abs,sq_abs] at hs
    nlinarith [norm_nonneg z,sin_sq_add_cos_sq g]
  have hc : cos η = |cos g| := by simpa [hn] using Complex.norm_mul_cos_arg z
  have hs : sin η = |sin g| := by simpa [hn] using Complex.norm_mul_sin_arg z
  have hη : η ∈ Icc 0 (π/2) := ⟨Complex.arg_nonneg_iff.mpr (abs_nonneg _),
    Complex.arg_le_pi_div_two_iff.mpr (Or.inl (abs_nonneg _))⟩
  have alternatives : excess g = excess η ∨ excess g = fun x => excess η (π-x) := by
    have cancel (a b : ℝ) : |-a + -b| = |a+b| := by rw [show -a + -b = -(a+b) by ring, abs_neg]
    rcases le_or_gt 0 (cos g) with c | c <;> rcases le_or_gt 0 (sin g) with s | s
    · left; funext x; simp [excess,cos_sub,hc,hs,abs_of_nonneg c,abs_of_nonneg s]
    · right; funext x; simp [excess,cos_sub,hc,hs,abs_of_nonneg c,abs_of_neg s,cancel]
    · right; funext x; simp [excess,cos_sub,hc,hs,abs_of_neg c,abs_of_nonneg s]
    · left; funext x; simp [excess,cos_sub,hc,hs,abs_of_neg c,abs_of_neg s,cancel]
  have he : (∫ x in (0:ℝ)..π, excess g x) = ∫ x in (0:ℝ)..π, excess η x := by
    rcases alternatives with h | h
    · rw [h]
    · rw [h,intervalIntegral.integral_comp_sub_left]; simp
  exact ⟨η,hη,hc,hs,he.trans (support_integral_quadrant η hη),
    he.le.trans ((support_integral_quadrant_le η hη).trans_eq hs)⟩

/-- The folded angle is the distance to the nearest integer multiple of π. -/
theorem support_integral_distance (g : ℝ) :
    ∃ k : ℤ, let η := |g-k*π|
      η ∈ Icc 0 (π/2) ∧ (∀ j : ℤ, η ≤ |g-j*π|) ∧
      (∫ x in (0:ℝ)..π, excess g x) = 2*(sin (η/2)+cos (η/2)-1) ∧
      (∫ x in (0:ℝ)..π, excess g x) ≤ |sin g| := by
  let k := round (g/π)
  let η := |g-k*π|
  have scale (j : ℤ) : |g-j*π| = |g/π-j| * π := by
    calc
      _ = |(g/π-j)*π| := by rw [sub_mul,div_mul_cancel₀ _ pi_ne_zero]
      _ = _ := by rw [abs_mul,abs_of_pos pi_pos]
  have hη : η ∈ Icc 0 (π/2) := by
    refine ⟨abs_nonneg _,?_⟩
    rw [show η = |g/π-k| * π from scale k]
    linarith [mul_le_mul_of_nonneg_right (abs_sub_round (g/π)) pi_pos.le]
  have hcos : cos η = |cos g| := by
    have hh : 0 ≤ cos η := cos_nonneg_of_mem_Icc ⟨by linarith [hη.1,pi_pos],hη.2⟩
    rw [← abs_of_nonneg hh]
    have ha (j : ℤ) : |(-1:ℝ)^j| = 1 := by cases j <;> simp [zpow_negSucc,abs_inv,abs_pow]
    simp only [η,cos_abs,cos_sub_int_mul_pi,abs_mul,ha,one_mul]
  obtain ⟨u,hu,hcu,_,hI,hb⟩ := support_integral g
  have heq : u = η := strictAntiOn_cos.injOn ⟨hu.1,by linarith [hu.2,pi_pos]⟩
    ⟨hη.1,by linarith [hη.2,pi_pos]⟩ (hcu.trans hcos.symm)
  rw [heq] at hI
  refine ⟨k,hη,fun j => ?_,hI,hb⟩
  rw [scale,scale]
  exact mul_le_mul_of_nonneg_right (round_le (g/π) j) pi_pos.le

end
end ReverseLittlewoodOfford
