import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith

namespace ReverseLittlewoodOfford

open MeasureTheory Set Filter

/-- A cumulative length bound controls every nonnegative continuous decreasing kernel. -/
theorem weighted_prefix {s : ℝ} (hs : 0 ≤ s) (E : Set ℝ) (hE : MeasurableSet E)
    (prefixBound : ∀ x ∈ Icc 0 s, volume.real (E ∩ Icc 0 x) ≤ x/2)
    (k : ℝ → ℝ) (hk : ContinuousOn k (Icc 0 s)) (decr : AntitoneOn k (Icc 0 s))
    (nn : ∀ x ∈ Icc 0 s, 0 ≤ k x) :
    (∫ x in E ∩ Icc 0 s, k x) ≤ (∫ x in Icc 0 s, k x)/2 := by
  let I := Icc 0 s
  let μ := volume.restrict (E ∩ I)
  let ν := volume.restrict I
  have mI : MeasurableSet I := measurableSet_Icc
  have subI : E ∩ I ⊆ I := inter_subset_right
  haveI : IsFiniteMeasure ν := Real.isFiniteMeasure_restrict_Icc _ _
  haveI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
    ((measure_mono subI).trans_lt (measure_Icc_lt_top (μ := volume))).ne
  have tails (ρ : Measure ℝ) [IsFiniteMeasure ρ] :
      IntegrableOn (fun t => ρ.real {x | t ≤ k x}) (Ioc 0 (k 0)) := by
    have ant : Antitone (fun t => ρ.real {x | t ≤ k x}) :=
      fun _ _ hab => measureReal_mono fun _ hx => hab.trans hx
    exact ant.intervalIntegrable.1
  have zmem : (0:ℝ) ∈ I := ⟨le_rfl,hs⟩
  have bound (x) (hx : x ∈ I) : k x ≤ k 0 := decr zmem hx hx.1
  have forMeasure (A : Set ℝ) (hm : MeasurableSet A) (ha : A ⊆ I) :
      (∫ x in A, k x) = ∫ t in Ioc 0 (k 0), (volume.restrict A).real {x | t ≤ k x} := by
    apply Integrable.integral_eq_integral_Ioc_meas_le (hk.integrableOn_Icc.mono_set ha)
    · exact (ae_restrict_iff' hm).mpr (Eventually.of_forall fun x hx => nn x (ha hx))
    · exact (ae_restrict_iff' hm).mpr (Eventually.of_forall fun x hx => bound x (ha hx))
  rw [forMeasure _ (hE.inter mI) subI, forMeasure _ mI Subset.rfl]
  change _ ≤ (∫ t in Ioc 0 (k 0), ν.real {x | t ≤ k x})/2
  rw [← integral_div]
  apply integral_mono (tails μ) ((tails ν).div_const _)
  intro t
  let S := {x ∈ I | t ≤ k x}
  have hclosed : IsClosed S := isClosed_Icc.isClosed_le continuousOn_const hk
  have hcompact : IsCompact S := isCompact_Icc.of_isClosed_subset hclosed (fun _ hx => hx.1)
  have hν : ν.real {x | t ≤ k x} = volume.real S := by
    rw [show ν = volume.restrict I by rfl, measureReal_restrict_apply' mI]
    congr 1
    ext x
    exact and_comm
  have hμ : μ.real {x | t ≤ k x} = volume.real (E ∩ S) := by
    rw [show μ = volume.restrict (E ∩ I) by rfl, measureReal_restrict_apply' (hE.inter mI)]
    congr 1
    ext x
    change (_ ∧ _ ∧ _) ↔ _ ∧ _ ∧ _
    tauto
  change μ.real {x | t ≤ k x} ≤ ν.real {x | t ≤ k x}/2
  rw [hμ,hν]
  rcases S.eq_empty_or_nonempty with he | hne
  · simp [he]
  · obtain ⟨c,hc,hmax⟩ := hcompact.exists_isGreatest hne
    have hcI := hc.1
    have hrep : S = Icc 0 c := by
      ext x
      constructor
      · intro hx; exact ⟨hx.1.1,hmax hx⟩
      · intro hx
        have hxI : x ∈ I := ⟨hx.1,hx.2.trans hcI.2⟩
        exact ⟨hxI,hc.2.trans (decr hxI hcI hx.2)⟩
    rw [hrep]
    simpa [Real.volume_real_Icc_of_le hcI.1] using prefixBound c hcI

end ReverseLittlewoodOfford
