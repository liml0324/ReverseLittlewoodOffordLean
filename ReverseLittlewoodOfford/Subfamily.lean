import ReverseLittlewoodOfford.Prefix

namespace ReverseLittlewoodOfford

noncomputable section
open MeasureTheory Set Real Filter

def cell {m : ℕ} (C : MinimalAngles m) (j : Fin m) :=
  Ioc (C.θ (2*j.val+1)) (C.θ (2*j.val+2))

def selected {m : ℕ} (C : MinimalAngles m) (J : Finset (Fin m)) :=
  ⋃ j ∈ J, cell C j

theorem selected_subset {m : ℕ} (C : MinimalAngles m) (J : Finset (Fin m)) :
    selected C J ⊆ pairedSet C.θ m := by
  intro x hx
  obtain ⟨j,_,hj⟩ := mem_iUnion₂.mp hx
  exact mem_iUnion₂.mpr ⟨j.val,Finset.mem_range.mpr j.isLt,⟨hj.1.le,hj.2⟩⟩

theorem paired_subset {m : ℕ} (C : MinimalAngles m) : pairedSet C.θ m ⊆ Icc 0 π := by
  intro x hx
  obtain ⟨j,hj,hl,hr⟩ := mem_iUnion₂.mp hx
  have h := Finset.mem_range.mp hj
  have hn := C.mono (show 2*j+2 ≤ 2*m+1 by omega)
  have hπ : C.θ (2*m+1) = π := by simpa [C.start] using C.period 0
  exact ⟨C.start ▸ (C.mono (Nat.zero_le _)).trans hl, hπ ▸ hr.trans hn⟩

theorem selected_measurable {m : ℕ} (C : MinimalAngles m) (J : Finset (Fin m)) :
    MeasurableSet (selected C J) := J.measurableSet_biUnion fun _ _ => measurableSet_Ioc

theorem selected_integral {m : ℕ} (C : MinimalAngles m) (J : Finset (Fin m))
    (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ x in selected C J, f x) = ∑ j ∈ J, ∫ x in C.θ (2*j.val+1)..C.θ (2*j.val+2), f x := by
  have disj {i j : Fin m} (h : i.val < j.val) : Disjoint (cell C i) (cell C j) :=
    Set.disjoint_left.mpr fun _ hi hj =>
      (not_lt.mpr (hi.2.trans (C.mono (by omega : 2*i.val+2 ≤ 2*j.val+1)))) hj.1
  unfold selected
  rw [integral_finset_biUnion]
  · apply Finset.sum_congr rfl
    intro j _
    exact (intervalIntegral.integral_of_le (C.mono (by omega))).symm
  · exact fun _ _ => measurableSet_Ioc
  · intro i _ j _ hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact disj h
    · exact (disj h).symm
  · exact fun j _ => (hf.intervalIntegrable _ _).1

def chord {m : ℕ} (C : MinimalAngles m) (i : Fin m) :=
  anglePoint (C.θ (2*i.val+2)) - anglePoint (C.θ (2*i.val+1))

def horizontal {m : ℕ} (C : MinimalAngles m) (i : Fin m) := -(chord C i).re
def vertical {m : ℕ} (C : MinimalAngles m) (i : Fin m) := |(chord C i).im|

theorem selected_sin {m : ℕ} (C : MinimalAngles m) (J : Finset (Fin m)) :
    (∫ x in selected C J, sin x) = ∑ i ∈ J, horizontal C i := by
  rw [selected_integral _ _ _ continuous_sin]
  simp [horizontal,chord,anglePoint]

theorem selected_cos {m : ℕ} (C : MinimalAngles m) (J : Finset (Fin m)) :
    (∫ x in selected C J, cos x) = ∑ i ∈ J, (chord C i).im := by
  rw [selected_integral _ _ _ continuous_cos]
  simp [chord,anglePoint]

theorem chord_weights {m : ℕ} (C : MinimalAngles m) (i : Fin m) :
    0 ≤ horizontal C i ∧ 0 ≤ vertical C i ∧
    (chord C i = (⟨-horizontal C i, vertical C i⟩ : ℂ) ∨
     chord C i = (⟨-horizontal C i, -vertical C i⟩ : ℂ)) := by
  have ha := setIntegral_nonneg (μ := volume) (selected_measurable C {i}) (fun x hx =>
    sin_nonneg_of_mem_Icc (paired_subset C (selected_subset C {i} hx)))
  rw [selected_sin] at ha
  refine ⟨by simpa using ha,abs_nonneg _,?_⟩
  rcases le_or_gt 0 (chord C i).im with h | h
  · left; apply Complex.ext <;> simp [horizontal,vertical,abs_of_nonneg h]
  · right; apply Complex.ext <;> simp [horizontal,vertical,abs_of_neg h]

private theorem quadrant_test {b a : ℝ} (hb : 0 ≤ b)
    (h : ∀ g ∈ Icc 0 (π/2), 2*b*sin g+(1-2*a)*cos g ≤ 1) :
    b ≤ 1/2 ∧ gap (2*b) ≤ 2*a := by
  have hb' := h (π/2) ⟨by positivity,le_rfl⟩
  simp at hb'
  refine ⟨by linarith, ?_⟩
  by_cases ha : 1 ≤ 2*a
  · exact (sub_le_self 1 (sqrt_nonneg _)).trans ha
  let z : ℂ := ⟨1-2*a,2*b⟩
  have hg : z.arg ∈ Icc 0 (π/2) :=
    ⟨Complex.arg_nonneg_iff.mpr (by dsimp [z]; linarith),
      Complex.arg_le_pi_div_two_iff.mpr (Or.inl (by dsimp [z]; linarith))⟩
  have hm := mul_le_mul_of_nonneg_left (h _ hg) (norm_nonneg z)
  have hs := Complex.norm_mul_sin_arg z
  have hc := Complex.norm_mul_cos_arg z
  have hn := norm_sq_coordinates z
  change ‖z‖*sin z.arg = 2*b at hs
  change ‖z‖*cos z.arg = 1-2*a at hc
  change ‖z‖^2 = (1-2*a)^2+(2*b)^2 at hn
  have norm_le : ‖z‖ ≤ 1 := by
    have hh : ‖z‖^2 ≤ ‖z‖ := by
      calc
        _ = (2*b)*(‖z‖*sin z.arg)+(1-2*a)*(‖z‖*cos z.arg) := by rw [hs,hc,hn]; ring
        _ ≤ _ := by linarith only [hm]
    nlinarith
  have hh := pow_le_pow_left₀ (norm_nonneg _) norm_le 2
  rw [hn] at hh
  have := le_sqrt_of_sq_le (show (1-2*a)^2 ≤ 1-(2*b)^2 by linarith)
  unfold gap
  linarith

private theorem displacement_integral {D E : Set ℝ} (hD : MeasurableSet D) (hE : MeasurableSet E)
    (hDE : D ⊆ E) (hI : E ⊆ Icc 0 π)
    (pref : ∀ s ≥ 0, volume.real (E ∩ Icc 0 s) ≤ s/2)
    (hb : 0 ≤ ∫ x in D, cos x) :
    (∫ x in D, cos x) ≤ 1/2 ∧ gap (2*∫ x in D, cos x) ≤ 2*∫ x in D, sin x := by
  apply quadrant_test hb
  intro g hg
  let f (x : ℝ) := sin (g-x)
  have hf : Continuous f := by unfold f; fun_prop
  let I := Icc 0 g
  have intD : IntegrableOn f D := hf.continuousOn.integrableOn_Icc.mono_set (hDE.trans hI)
  have nn (x : ℝ) (hx : x ∈ I) : 0 ≤ f x :=
    sin_nonneg_of_nonneg_of_le_pi (by linarith [hx.2]) (by linarith [hx.1,hg.2,pi_pos])
  have dec : AntitoneOn f I := by
    intro x hx y hy hxy
    apply strictMonoOn_sin.monotoneOn _ _ (sub_le_sub_left hxy g)
    all_goals constructor <;> linarith [hx.1,hx.2,hy.1,hy.2,hg.2,pi_pos]
  have hdiff : (∫ x in D \ I, f x) ≤ 0 := by
    apply setIntegral_nonpos (hD.diff measurableSet_Icc)
    intro x hx
    have hxI := hI (hDE hx.1)
    have hxg : g < x := by by_contra! hh; exact hx.2 ⟨hxI.1,hh⟩
    exact sin_nonpos_of_nonnpos_of_neg_pi_le (by linarith) (by linarith [hxI.2,hg.1])
  have hlim := weighted_prefix hg.1 E hE (fun x hx => pref x hx.1) f hf.continuousOn dec nn
  have hmono : (∫ x in D ∩ I, f x) ≤ ∫ x in E ∩ I, f x := by
    apply setIntegral_mono_set (hf.continuousOn.integrableOn_Icc.mono_set inter_subset_right)
    · exact (ae_restrict_iff' (hE.inter measurableSet_Icc)).mpr (Eventually.of_forall fun x hx => nn x hx.2)
    · exact Eventually.of_forall fun _ hx => ⟨hDE hx.1,hx.2⟩
  have hall : (∫ x in Icc 0 g, f x) = 1-cos g := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hg.1]
    simp [f,intervalIntegral.integral_comp_sub_left]
  have he : (∫ x in D, f x) = sin g*(∫ x in D, cos x) - cos g*(∫ x in D, sin x) := by
    simp only [f,sin_sub]
    rw [integral_sub,integral_const_mul,integral_const_mul]
    · exact (continuous_const.mul continuous_cos).continuousOn.integrableOn_Icc.mono_set (hDE.trans hI)
    · exact (continuous_const.mul continuous_sin).continuousOn.integrableOn_Icc.mono_set (hDE.trans hI)
  have hsplit := integral_inter_add_diff (s := D) (f := f) (show MeasurableSet I from measurableSet_Icc) intD
  rw [hall] at hlim
  linarith

theorem subfamily_displacement {m : ℕ} (C : MinimalAngles m) (J : Finset (Fin m))
    (hclass : (∀ i ∈ J, 0 ≤ (chord C i).im) ∨ (∀ i ∈ J, (chord C i).im ≤ 0)) :
    let a := ∑ i ∈ J, horizontal C i
    let b := ∑ i ∈ J, vertical C i
    0 ≤ b ∧ b ≤ 1/2 ∧ gap (2*b) ≤ 2*a := by
  dsimp only
  have hb : 0 ≤ ∑ i ∈ J, vertical C i := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  refine ⟨hb,?_⟩
  let D := selected C J
  let E := pairedSet C.θ m
  have hd := selected_measurable C J
  have he := pairedSet_measurable C.θ m
  have hsub := selected_subset C J
  rcases hclass with hp | hn
  · have hy : (∫ x in D, cos x) = ∑ i ∈ J, vertical C i := by
      rw [selected_cos]
      exact Finset.sum_congr rfl (fun i hi => (abs_of_nonneg (hp i hi)).symm)
    rw [← hy, ← selected_sin]
    exact displacement_integral hd he hsub (paired_subset C) (fun _ => prefix_length C) (hy ▸ hb)
  · let r (x : ℝ) := π-x
    have emb : MeasurableEmbedding r := (Homeomorph.subLeft π).measurableEmbedding
    have ref (f : ℝ → ℝ) (A : Set ℝ) := (reflection_preserves_length π).setIntegral_preimage_emb emb f A
    have hx : (∫ x in r ⁻¹' D, sin x) = ∑ i ∈ J, horizontal C i := by
      simpa [r,selected_sin,D] using ref sin D
    have hy : (∫ x in r ⁻¹' D, cos x) = ∑ i ∈ J, vertical C i := by
      have h := ref cos D
      simp only [r, cos_pi_sub, integral_neg, D, selected_cos] at h
      rw [← neg_inj, h, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl (fun i hi => by simp [vertical,abs_of_nonpos (hn i hi)])
    rw [← hx,← hy]
    apply displacement_integral (emb.measurable hd) (emb.measurable he) (preimage_mono hsub)
    · intro x hx
      obtain ⟨hl,hr⟩ := paired_subset C hx
      change 0 ≤ π-x at hl
      change π-x ≤ π at hr
      constructor <;> linarith
    · intro s hs
      simpa [r,E,← reflection_pairedSet C] using reflected_prefix_length C hs
    · exact hy ▸ hb

end
end ReverseLittlewoodOfford
