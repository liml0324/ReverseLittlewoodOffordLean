import ReverseLittlewoodOfford.Plane
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.SpecialFunctions.Integrals

namespace ReverseLittlewoodOfford

noncomputable section

def gap (b : ℝ) := 1 - Real.sqrt (1-b^2)

theorem gap_even (b : ℝ) : gap (-b) = gap b := by simp [gap]
@[simp] theorem gap_zero : gap 0 = 0 := by simp [gap]

theorem gap_continuous : Continuous gap := by unfold gap; fun_prop

theorem gap_mono : MonotoneOn gap (Set.Icc 0 1) := by
  intro x hx y hy hxy
  exact sub_le_sub_left (Real.sqrt_le_sqrt (sub_le_sub_left (pow_le_pow_left₀ hx.1 hxy 2) _)) _

private theorem unit_radicand {x : ℝ} (hx : x ∈ Set.Icc (-1:ℝ) 1) : 0 ≤ 1-x^2 := by
  obtain ⟨h1,h2⟩ := hx
  nlinarith [mul_nonneg (sub_nonneg.mpr h2) (show 0 ≤ 1+x by linarith)]

theorem gap_convex : ConvexOn ℝ (Set.Icc (-1:ℝ) 1) gap := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro x hx y hy a b ha hb hab
  let X := Real.sqrt (1-x^2)
  let Y := Real.sqrt (1-y^2)
  have heX : X^2 = 1-x^2 := Real.sq_sqrt (unit_radicand hx)
  have heY : Y^2 = 1-y^2 := Real.sq_sqrt (unit_radicand hy)
  have ident : (a*x+b*y)^2 + (a*X+b*Y)^2 =
      (a+b)*(a*(x^2+X^2)+b*(y^2+Y^2)) - a*b*((x-y)^2+(X-Y)^2) := by ring
  rw [hab, heX, heY] at ident
  have hsq : (a*X+b*Y)^2 ≤ 1-(a*x+b*y)^2 := by
    nlinarith [mul_nonneg (mul_nonneg ha hb) (add_nonneg (sq_nonneg (x-y)) (sq_nonneg (X-Y)))]
  change 1-Real.sqrt (1-(a*x+b*y)^2) ≤ a*(1-X)+b*(1-Y)
  linarith [Real.le_sqrt_of_sq_le hsq]

def anglePoint (t : ℝ) : Plane := ⟨Real.cos t, Real.sin t⟩

theorem anglePoint_unit (t : ℝ) : ‖anglePoint t‖ = 1 := by
  have hs := norm_sq_coordinates (anglePoint t)
  change ‖anglePoint t‖^2 = Real.cos t ^ 2 + Real.sin t ^ 2 at hs
  nlinarith [Real.sin_sq_add_cos_sq t, norm_nonneg (anglePoint t)]

theorem chord_integral (a b : ℝ) :
    anglePoint b - anglePoint a =
      (⟨∫ t in a..b, -Real.sin t, ∫ t in a..b, Real.cos t⟩ : Plane) := by
  apply Complex.ext <;> simp [anglePoint, intervalIntegral.integral_neg]

theorem completion_criterion (A B : ℝ) (hv : |B| ≤ 1)
    (hh : |A| ≤ 1 + Real.sqrt (1-B^2)) :
    (‖(⟨-A,B⟩ : Plane)+1‖ ≤ 1 ∨ ‖(⟨-A,B⟩ : Plane)-1‖ ≤ 1) ↔ gap B ≤ |A| := by
  have hd := unit_radicand (abs_le.mp hv)
  let r := Real.sqrt (1-B^2)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hs : r^2 = 1-B^2 := Real.sq_sqrt hd
  have norm_iff (z : Plane) : ‖z‖ ≤ 1 ↔ z.re^2 + z.im^2 ≤ 1 := by
    rw [← norm_sq_coordinates]
    constructor
    · intro h; simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg z) h 2
    · intro h; by_contra! hh; nlinarith
  rw [norm_iff, norm_iff]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.one_re, Complex.one_im, add_zero, sub_zero]
  change |A| ≤ 1+r at hh
  change _ ↔ 1-r ≤ |A|
  have sq_iff (x : ℝ) : x^2+B^2 ≤ 1 ↔ -r ≤ x ∧ x ≤ r := by
    rw [← abs_le, ← sq_le_sq₀ (abs_nonneg x) hr, sq_abs, hs]
    constructor <;> intro h <;> linarith
  rw [sq_iff, sq_iff]
  rcases le_or_gt 0 A with h | h
  · rw [abs_of_nonneg h] at *
    constructor
    · rintro (⟨_,h'⟩|⟨h',_⟩) <;> linarith
    · intro h'; exact Or.inl ⟨by linarith, by linarith⟩
  · rw [abs_of_neg h] at *
    constructor
    · rintro (⟨_,h'⟩|⟨h',_⟩) <;> linarith
    · intro h'; exact Or.inr ⟨by linarith, by linarith⟩

theorem minimum_anchor_norm_sq (A B : ℝ) :
    min (‖(⟨-A,B⟩ : Plane)+1‖^2) (‖(⟨-A,B⟩ : Plane)-1‖^2) = (1-|A|)^2+B^2 := by
  simp only [norm_sq_coordinates,Complex.add_re,Complex.sub_re,Complex.add_im,Complex.sub_im,
    Complex.one_re,Complex.one_im,add_zero,sub_zero]
  rcases le_or_gt 0 A with h | h
  · rw [abs_of_nonneg h,min_eq_left (by nlinarith)]
    ring
  · rw [abs_of_neg h,min_eq_right (by nlinarith)]
    ring

theorem open_completion_gap (A B : ℝ) (hv : |B| ≤ 1) (hh : |A| ≤ 1+Real.sqrt (1-B^2)) :
    ¬ (‖(⟨-A,B⟩ : Plane)+1‖ ≤ 1 ∨ ‖(⟨-A,B⟩ : Plane)-1‖ ≤ 1) ↔
      -gap B < A ∧ A < gap B := by
  rw [completion_criterion A B hv hh,not_le,abs_lt]

/-- Endpoint estimate used for the diagonal and both types of edges. -/
theorem gap_pair_bound {s t z : ℝ} (hz : |z| ≤ s) (ht : s+|t| ≤ 1) :
    gap (z+t)+gap (z-t) ≤ gap (s+t)+gap (s-t) := by
  have hs := (abs_nonneg z).trans hz
  let F (x : ℝ) := gap (x+t) + gap (x-t)
  have dom {x : ℝ} (hx : x ∈ Set.Icc (-s) s) :
      x+t ∈ Set.Icc (-1:ℝ) 1 ∧ x-t ∈ Set.Icc (-1:ℝ) 1 := by
    obtain ⟨h1,h2⟩ := hx
    have ha := le_abs_self t
    have hb := neg_abs_le t
    constructor <;> constructor <;> linarith
  have hc : ConvexOn ℝ (Set.Icc (-s) s) F := by
    refine ⟨convex_Icc _ _, ?_⟩
    intro x hx y hy a b ha hb hab
    have h₁ := gap_convex.2 (dom hx).1 (dom hy).1 ha hb hab
    have h₂ := gap_convex.2 (dom hx).2 (dom hy).2 ha hb hab
    simp only [smul_eq_mul] at h₁ h₂ ⊢
    have hplus : a*(x+t)+b*(y+t) = (a*x+b*y)+t := by linarith only [show (a+b)*t = t by rw [hab,one_mul]]
    have hminus : a*(x-t)+b*(y-t) = (a*x+b*y)-t := by linarith only [show (a+b)*t = t by rw [hab,one_mul]]
    rw [hplus] at h₁
    rw [hminus] at h₂
    dsimp [F]
    linarith
  have hss : -s ≤ s := by linarith
  have h := hc.le_on_segment (Set.left_mem_Icc.mpr hss) (Set.right_mem_Icc.mpr hss)
    (show z ∈ segment ℝ (-s) s by rw [segment_eq_Icc hss]; exact abs_le.mp hz)
  have he : F (-s) = F s := by
    dsimp [F]
    rw [show -s+t = -(s-t) by ring, show -s-t = -(s+t) by ring, gap_even, gap_even, add_comm]
  simpa only [he, max_self] using h

end
end ReverseLittlewoodOfford
