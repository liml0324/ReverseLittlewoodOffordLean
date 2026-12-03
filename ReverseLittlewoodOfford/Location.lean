import ReverseLittlewoodOfford.Subfamily
import ReverseLittlewoodOfford.Support
import Mathlib.Data.Complex.BigOperators

namespace ReverseLittlewoodOfford

open MeasureTheory Real Set Filter
noncomputable section

theorem cosine_budget {m : ℕ} (C : MinimalAngles m) :
    (∫ x in pairedSet C.θ m, |cos x|) ≤ 1 := by
  let E := pairedSet C.θ m
  let I := Icc 0 (π/2)
  let r (x : ℝ) := π-x
  have hi : MeasurableSet I := measurableSet_Icc
  have he := pairedSet_measurable C.θ m
  have nonneg (x : ℝ) (hx : x ∈ I) : 0 ≤ cos x := cos_nonneg_of_mem_Icc ⟨by linarith [hx.1,pi_pos],hx.2⟩
  have mono : AntitoneOn cos I := strictAntiOn_cos.antitoneOn.mono fun x hx => ⟨hx.1,by linarith [hx.2,pi_pos]⟩
  obtain ⟨hl,hr⟩ := paired_kernel C (s := π/2) (by positivity) cos continuous_cos.continuousOn mono nonneg
  have intI : (∫ x in I, cos x) = 1 := by
    dsimp [I]
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by positivity : 0 ≤ π/2)]
    simp
  change (∫ x in E ∩ I, cos x) ≤ (∫ x in I, cos x)/2 at hl
  change (∫ x in (r ⁻¹' E) ∩ I, cos x) ≤ (∫ x in I, cos x)/2 at hr
  rw [intI] at hl hr
  let U := Icc (π/2) π
  have refU : r ⁻¹' U = I := by
    dsimp [r,U,I]; rw [preimage_const_sub_Icc, sub_self, show π-π/2=π/2 by ring]
  have ref := (reflection_preserves_length π).setIntegral_preimage_emb
    (show MeasurableEmbedding r from (Homeomorph.subLeft π).measurableEmbedding)
    (fun x => |cos x|) (E ∩ U)
  have half (T : Set ℝ) (hm : MeasurableSet T) :
      (∫ x in T ∩ I, |cos x|) = ∫ x in T ∩ I, cos x :=
    setIntegral_congr_fun (hm.inter hi) fun x hx => abs_of_nonneg (nonneg x hx.2)
  change (∫ x in r ⁻¹' (E ∩ U), |cos (π-x)|) = _ at ref
  rw [preimage_inter, refU] at ref
  simp only [cos_pi_sub,abs_neg] at ref
  rw [half (r ⁻¹' E) ((Homeomorph.subLeft π).measurable he)] at ref
  have hdiff : E \ I ⊆ E ∩ U := by
    intro x hx
    have hp := paired_subset C hx.1
    exact ⟨hx.1, ⟨by by_contra! h; exact hx.2 ⟨hp.1,h.le⟩, hp.2⟩⟩
  have intE : IntegrableOn (fun x => |cos x|) E :=
    continuous_cos.abs.continuousOn.integrableOn_Icc.mono_set (paired_subset C)
  have hd := setIntegral_mono_set (intE.mono_set (inter_subset_left (t := U)))
    (Eventually.of_forall fun x => abs_nonneg (cos x)) (Eventually.of_forall hdiff)
  have hall := integral_inter_add_diff hi intE
  rw [half E he] at hall
  change (∫ x in E, |cos x|) ≤ 1
  rw [← hall]
  calc
    _ ≤ 1/2+(1/2 : ℝ) := add_le_add hl (hd.trans (ref.ge.trans hr))
    _ = 1 := by norm_num

def pairedSum {m : ℕ} (C : MinimalAngles m) (σ : Signing m) := signedSum (chord C) σ

theorem projection_bound {m : ℕ} (C : MinimalAngles m) (σ : Signing m) (g : ℝ) :
    -sin g*(pairedSum C σ).re + cos g*(pairedSum C σ).im ≤ 1+|sin g| := by
  let D := selected C Finset.univ
  let E := pairedSet C.θ m
  let f (x : ℝ) := cos (x-g)
  have hf : Continuous f := by unfold f; fun_prop
  have cellProjection (i : Fin m) : -sin g*(chord C i).re + cos g*(chord C i).im =
      ∫ x in C.θ (2*i.val+1)..C.θ (2*i.val+2), f x := by
    simp [f,intervalIntegral.integral_comp_sub_right,chord,anglePoint,sin_sub]
    ring
  have signed : -sin g*(pairedSum C σ).re + cos g*(pairedSum C σ).im =
      ∑ i, (sign (σ i) : ℝ)*(-sin g*(chord C i).re+cos g*(chord C i).im) := by
    simp only [pairedSum,signedSum,Complex.re_sum,Complex.im_sum,Complex.mul_re,
      Complex.mul_im,Complex.intCast_re,Complex.intCast_im,zero_mul,sub_zero,add_zero,
      Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [signed]
  have subD := selected_subset C (Finset.univ : Finset (Fin m))
  have subI := subD.trans (paired_subset C)
  have intD {k : ℝ → ℝ} (hk : Continuous k) : IntegrableOn k D :=
    hk.continuousOn.integrableOn_Icc.mono_set subI
  have hfirst : (∑ i, (sign (σ i) : ℝ)*(-sin g*(chord C i).re+cos g*(chord C i).im)) ≤
      ∫ x in D, |f x| := by
    rw [selected_integral _ _ _ hf.abs]
    apply Finset.sum_le_sum
    intro i _
    rw [cellProjection]
    apply le_trans _ (intervalIntegral.abs_integral_le_integral_abs (C.mono (by omega)))
    cases h : σ i <;> simp [sign,le_abs_self,neg_le_abs]
  refine hfirst.trans ?_
  have hpoint (x) : |f x| ≤ |cos x| + excess g x := by
    have := le_max_left (|f x|-|cos x|) 0
    unfold excess f at *
    linarith
  have hsum := integral_mono (intD hf.abs) ((intD continuous_cos.abs).add (intD (continuous_excess g)))
    hpoint
  simp only [Pi.add_apply] at hsum
  rw [integral_add (intD continuous_cos.abs) (intD (continuous_excess g))] at hsum
  have hcos := setIntegral_mono_set (μ := volume) (continuous_cos.abs.continuousOn.integrableOn_Icc.mono_set (paired_subset C))
    (Eventually.of_forall fun x => abs_nonneg (cos x)) (Eventually.of_forall subD)
  have hex := setIntegral_mono_set (μ := volume) (continuous_excess g).continuousOn.integrableOn_Icc
    (Eventually.of_forall fun x => le_max_right (|cos (x-g)|-|cos x|) 0) (Eventually.of_forall subI)
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le pi_pos.le] at hex
  obtain ⟨_,_,_,_,_,hfinal⟩ := support_integral g
  exact hsum.trans (add_le_add (hcos.trans (cosine_budget C)) (hex.trans hfinal))

theorem planar_support {m : ℕ} (C : MinimalAngles m) (σ : Signing m) (w : Plane) :
    w.re*(pairedSum C σ).re+w.im*(pairedSum C σ).im ≤ ‖w‖+|w.re| := by
  let z : ℂ := ⟨w.im,-w.re⟩
  have hn : ‖z‖ = ‖w‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp [norm_sq_coordinates,z,add_comm]
  have hs := Complex.norm_mul_sin_arg z
  have hc := Complex.norm_mul_cos_arg z
  change ‖z‖*sin z.arg = -w.re at hs
  change ‖z‖*cos z.arg = w.im at hc
  have h := mul_le_mul_of_nonneg_left (projection_bound C σ z.arg) (norm_nonneg z)
  have hh : ‖z‖*|sin z.arg| = |w.re| := by rw [← abs_of_nonneg (norm_nonneg z),← abs_mul,hs,abs_neg]
  linarith only [h,hh,hn,
    show (‖z‖*sin z.arg)*(pairedSum C σ).re = -w.re*(pairedSum C σ).re by rw [hs],
    show (‖z‖*cos z.arg)*(pairedSum C σ).im = w.im*(pairedSum C σ).im by rw [hc]]

def admissible {m : ℕ} (C : MinimalAngles m) (σ : Signing m) : Prop :=
  ‖pairedSum C σ + 1‖ ≤ 1 ∨ ‖pairedSum C σ - 1‖ ≤ 1

theorem location {m : ℕ} (C : MinimalAngles m) (σ : Signing m) :
    let R := pairedSum C σ
    (∃ q ∈ Icc (-1:ℝ) 1, ‖R-(q:ℂ)‖ ≤ 1) ∧ |R.im| ≤ 1 ∧
      |R.re| ≤ 1+sqrt (1-R.im^2) ∧ (admissible C σ ↔ gap R.im ≤ |R.re|) := by
  let R := pairedSum C σ
  let q := max (-1:ℝ) (min 1 R.re)
  have hq : q ∈ Icc (-1:ℝ) 1 := ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  let d := R-(q:ℂ)
  have dx : d.re = R.re-q := by simp [d]
  have dy : d.im = R.im := by simp [d]
  have hproj : d.re*q = |d.re| := by
    rw [dx]
    by_cases hl : R.re ≤ -1
    · have he : q = -1 := by simp [q,min_eq_right (by linarith : R.re ≤ 1),max_eq_left hl]
      rw [he, abs_of_nonpos (by linarith)]; ring
    by_cases hr : 1 ≤ R.re
    · have he : q = 1 := by simp [q,min_eq_left hr]
      rw [he,abs_of_nonneg (by linarith),mul_one]
    · have he : q = R.re := by simp [q,min_eq_right (by linarith : R.re ≤ 1), max_eq_right (by linarith : -1 ≤ R.re)]
      simp [he]
  have hd := planar_support C σ d
  change d.re*R.re+d.im*R.im ≤ ‖d‖+|d.re| at hd
  have hs := norm_sq_coordinates d
  have hnorm : ‖d‖ ≤ 1 := by
    have he : R.re = d.re+q := by linarith
    rw [he,← dy,mul_add,hproj] at hd
    nlinarith
  have hsq := pow_le_pow_left₀ (norm_nonneg d) hnorm 2
  rw [hs,dy,one_pow] at hsq
  have hy : |R.im| ≤ 1 := by
    apply (sq_le_sq₀ (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1)).mp
    rw [sq_abs,one_pow]; nlinarith [sq_nonneg d.re]
  have hx : |R.re| ≤ 1+sqrt (1-R.im^2) := by
    have hx' := le_sqrt_of_sq_le (show |d.re|^2 ≤ 1-R.im^2 by rw [sq_abs]; linarith)
    have tri := abs_add d.re q
    rw [dx,sub_add_cancel] at tri
    rw [dx] at hx'
    linarith [abs_le.mpr hq]
  refine ⟨⟨q,hq,hnorm⟩,hy,hx,?_⟩
  have he : (⟨-(-R.re),R.im⟩ : ℂ) = R := by simp
  simpa only [admissible,abs_neg,he] using completion_criterion (-R.re) R.im hy (by simpa using hx)

theorem location_segment {m : ℕ} (C : MinimalAngles m) (σ : Signing m) :
    ∃ z ∈ segment ℝ (-1:ℂ) 1, dist (pairedSum C σ) z ≤ 1 := by
  obtain ⟨q,hq,hd⟩ := (location C σ).1
  refine ⟨(q:ℂ),?_,hd⟩
  refine ⟨(1-q)/2,(1+q)/2,by linarith [hq.2],by linarith [hq.1],by ring,?_⟩
  apply Complex.ext <;> simp [Complex.real_smul]
  ring

theorem location_convex_hull {m : ℕ} (C : MinimalAngles m) (σ : Signing m) :
    pairedSum C σ ∈ convexHull ℝ (Metric.closedBall (-1:ℂ) 1 ∪ Metric.closedBall (1:ℂ) 1) := by
  obtain ⟨z,hz,hd⟩ := location_segment C σ
  let d := pairedSum C σ - z
  have hnorm : ‖d‖ ≤ 1 := hd
  have ball (x : ℂ) : x+d ∈ Metric.closedBall x 1 := by
    simpa only [Metric.mem_closedBall,dist_eq_norm,add_sub_cancel_left] using hnorm
  refine segment_subset_convexHull (𝕜 := ℝ)
    (s := Metric.closedBall (-1:ℂ) 1 ∪ Metric.closedBall (1:ℂ) 1)
    (x := (-1:ℂ)+d) (y := (1:ℂ)+d) (Or.inl (ball (-1))) (Or.inr (ball 1)) ?_
  obtain ⟨a,b,ha,hb,hab,he⟩ := hz
  refine ⟨a,b,ha,hb,hab,?_⟩
  calc
    _ = (a • (-1:ℂ) + b • (1:ℂ)) + (a+b) • d := by simp only [smul_add,add_smul]; abel
    _ = _ := by rw [he,hab,one_smul]; dsimp [d]; abel

end
end ReverseLittlewoodOfford
