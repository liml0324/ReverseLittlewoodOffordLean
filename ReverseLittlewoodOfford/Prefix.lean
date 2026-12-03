import ReverseLittlewoodOfford.Angles
import ReverseLittlewoodOfford.Kernel

namespace ReverseLittlewoodOfford

open Set MeasureTheory

private theorem cost_succ (a : ℕ → ℝ) (m q : ℕ) :
    arcCost (m+1) a q = arcCost m a q + (a (q+2*m+2)-a (q+2*m+1)) :=
  Finset.sum_range_succ _ _

private theorem shift_two (a : ℕ → ℝ) (q m : ℕ) :
    arcCost m a (q+2) - arcCost m a q =
      (a (q+2*m+2)-a (q+2*m+1)) - (a (q+2)-a (q+1)) := by
  induction m with
  | zero => simp [arcCost]
  | succ m ih =>
    rw [cost_succ, cost_succ]
    rw [show q+2+2*m+2 = q+2*(m+1)+2 by omega,
      show q+2+2*m+1 = q+2*(m+1)+1 by omega]
    linarith

private theorem move_pairs (m : ℕ) (a : ℕ → ℝ) (period : ∀ i, a (i+(2*m+1)) = a i+Real.pi)
    (q j : ℕ) : arcCost m a (q+2*j) - arcCost m a q =
      a (q+2*j)-a q - 2*arcCost j a q := by
  have step (p) : arcCost m a (p+2)-arcCost m a p = 2*a (p+1)-a p-a (p+2) := by
    rw [shift_two, show p+2*m+2 = (p+1)+(2*m+1) by omega,
      show p+2*m+1 = p+(2*m+1) by omega, period, period]
    ring
  induction j with
  | zero => simp [arcCost]
  | succ j ih =>
    rw [show q+2*(j+1) = q+2*j+2 by omega,cost_succ]
    linarith [step (q+2*j)]

theorem cost_periodic (m : ℕ) (a : ℕ → ℝ) (period : ∀ i, a (i+(2*m+1)) = a i+Real.pi)
    (q : ℕ) : arcCost m a (q+(2*m+1)) = arcCost m a q := by
  unfold arcCost
  apply Finset.sum_congr rfl
  intro j _
  rw [show q+(2*m+1)+2*j+2 = (q+2*j+2)+(2*m+1) by omega,
      show q+(2*m+1)+2*j+1 = (q+2*j+1)+(2*m+1) by omega, period,period]
  ring

theorem minimizing_lift (m : ℕ) (a : Fin (2*m+1) → ℝ) :
    ∃ q : Fin (2*m+1), ∀ r : ℕ, arcCost m (liftAngle a) q ≤ arcCost m (liftAngle a) r := by
  obtain ⟨q,hq⟩ := anchor_exists m a
  refine ⟨q,fun r => ?_⟩
  have shift (p k : ℕ) : arcCost m (liftAngle a) (p+(2*m+1)*k) = arcCost m (liftAngle a) p := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc, cost_periodic _ _ (liftAngle_period a), ih]
  let p : Fin (2*m+1) := ⟨r%(2*m+1),Nat.mod_lt _ (by omega)⟩
  have he := shift p (r/(2*m+1))
  rw [show p.val + (2*m+1)*(r/(2*m+1)) = r from Nat.mod_add_div ..] at he
  exact he.symm ▸ hq p

def pairedSet (θ : ℕ → ℝ) (m : ℕ) : Set ℝ :=
  ⋃ j ∈ Finset.range m, Icc (θ (2*j+1)) (θ (2*j+2))

structure MinimalAngles (m : ℕ) where
  θ : ℕ → ℝ
  mono : Monotone θ
  start : θ 0 = 0
  period : ∀ j, θ (j+(2*m+1)) = θ j + Real.pi
  optimal : ∀ q, arcCost m θ 0 ≤ arcCost m θ q

theorem reduce_to_minimal_angles {m : ℕ} (V : UnitFamily (2*m+1)) :
    ∃ C : MinimalAngles m, count (angleFamily (fun i : Fin (2*m+1) => C.θ i)) = count V := by
  obtain ⟨a,_,_,ha,hr,_,hc⟩ := sorted_representatives V
  obtain ⟨q,hq⟩ := minimizing_lift m a
  let θ := anchorAngle a q
  have shift (p : ℕ) : arcCost m θ p = arcCost m (liftAngle a) (q+p) := by
    apply Finset.sum_congr rfl
    intro j _
    dsimp [θ, anchorAngle]
    simp only [Nat.add_assoc]
    ring
  refine ⟨⟨θ,fun i j hij => sub_le_sub_right (liftAngle_mono a ha hr (Nat.add_le_add_left hij q)) _,
    by simp [θ,anchorAngle], ?_, ?_⟩, (anchorAngle_count a q).trans hc⟩
  · intro j
    dsimp [θ,anchorAngle]
    rw [← Nat.add_assoc,liftAngle_period]
    ring
  · intro p
    simpa only [shift, Nat.add_zero] using hq (q+p)

theorem pairedSet_measurable (θ : ℕ → ℝ) (m : ℕ) : MeasurableSet (pairedSet θ m) :=
  MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ => measurableSet_Icc

private def clippedCost (θ : ℕ → ℝ) (s : ℝ) (m : ℕ) :=
  ∑ j ∈ Finset.range m, max (min (θ (2*j+2)) s - θ (2*j+1)) 0

private theorem clipped_le_cost {θ : ℕ → ℝ} (hm : Monotone θ) (s : ℝ) (m : ℕ) :
    clippedCost θ s m ≤ arcCost m θ 0 := by
  unfold clippedCost arcCost
  apply Finset.sum_le_sum
  intro j _
  simp only [Nat.zero_add]
  exact max_le (sub_le_sub_right (min_le_left _ _) _) (sub_nonneg.mpr (hm (by omega)))

theorem length_from_endpoints {θ : ℕ → ℝ} (hm : Monotone θ) (hz : θ 0 = 0) {m : ℕ}
    (hends : ∀ j ≤ m, 2*arcCost j θ 0 ≤ θ (2*j)) (s : ℝ) (hs : 0 ≤ s) :
    volume.real (pairedSet θ m ∩ Icc 0 s) ≤ s/2 := by
  have clipped : ∀ k ≤ m, 2*clippedCost θ s k ≤ s := by
    intro k
    induction k with
    | zero => simp [clippedCost,hs]
    | succ k ih =>
      intro hk
      have hrec := ih (by omega)
      have hend := hends (k+1) hk
      rw [cost_succ] at hend
      simp only [Nat.zero_add, Nat.mul_succ] at hend
      have hsum := clipped_le_cost hm s k
      change 2*(∑ j ∈ Finset.range (k+1), _) ≤ s
      rw [Finset.sum_range_succ]
      change 2*(clippedCost θ s k + max (min (θ (2*k+2)) s - θ (2*k+1)) 0) ≤ s
      by_cases he : s ≤ θ (2*k+1)
      · rw [max_eq_right (by linarith [min_le_right (θ (2*k+2)) s])]
        linarith
      · have hl := hm (show 2*k+1 ≤ 2*k+2 by omega)
        rw [max_eq_left (sub_nonneg.mpr (le_min hl (le_of_not_ge he)))]
        rcases le_total s (θ (2*k+2)) with h | h
        · rw [min_eq_right h]; linarith
        · rw [min_eq_left h]; linarith
  have hu := measureReal_biUnion_finset_le (μ := volume) (Finset.range m)
    (fun j => Icc (θ (2*j+1)) (θ (2*j+2)) ∩ Icc 0 s)
  calc
    _ ≤ ∑ j ∈ Finset.range m, volume.real (Icc (θ (2*j+1)) (θ (2*j+2)) ∩ Icc 0 s) := by
      simpa only [pairedSet, iUnion_inter] using hu
    _ = clippedCost θ s m := by
      apply Finset.sum_congr rfl
      intro j _
      have h := hm (show 0 ≤ 2*j+1 by omega)
      rw [hz] at h
      simp [Icc_inter_Icc, Real.volume_real_Icc, max_eq_left h]
    _ ≤ s/2 := by linarith [clipped m le_rfl]

theorem prefix_length {m : ℕ} (C : MinimalAngles m) {s : ℝ} (hs : 0 ≤ s) :
    volume.real (pairedSet C.θ m ∩ Icc 0 s) ≤ s/2 := by
  apply length_from_endpoints C.mono C.start _ s hs
  intro j _
  have h := move_pairs m C.θ C.period 0 j
  simp only [Nat.zero_add,C.start,sub_zero] at h
  linarith [C.optimal (2*j)]

noncomputable def reversedAngles {m : ℕ} (C : MinimalAngles m) (j : ℕ) : ℝ :=
  Real.pi-C.θ (2*m+1-j)

private theorem reverse_cost {m : ℕ} (C : MinimalAngles m) (j : ℕ) (hj : j ≤ m) :
    let p := 2*m+1-2*j
    arcCost j (reversedAngles C) 0 + arcCost j C.θ p = C.θ (2*m+1)-C.θ p := by
  let p := 2*m+1-2*j
  let oddGap (i : ℕ) := C.θ (p+2*i+1)-C.θ (p+2*i)
  have hr : arcCost j (reversedAngles C) 0 = ∑ i ∈ Finset.range j, oddGap i := by
    rw [← Finset.sum_range_reflect]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    dsimp [reversedAngles,oddGap]
    rw [show p+2*(j-1-i)+1 = 2*m+1-(2*i+1) by dsimp [p]; omega,
      show p+2*(j-1-i) = 2*m+1-(2*i+2) by dsimp [p]; omega]
    ring_nf
  have telescope (k : ℕ) :
      (∑ i ∈ Finset.range k, oddGap i) + arcCost k C.θ p = C.θ (p+2*k)-C.θ p := by
    induction k with
    | zero => simp [arcCost]
    | succ k ih =>
      rw [Finset.sum_range_succ,cost_succ,show p+2*(k+1) = p+2*k+2 by omega]
      dsimp only [oddGap]
      linarith
  dsimp only
  rw [hr,telescope,show p+2*j = 2*m+1 by dsimp [p]; omega]

theorem reflected_prefix_length {m : ℕ} (C : MinimalAngles m) {s : ℝ} (hs : 0 ≤ s) :
    volume.real (pairedSet (reversedAngles C) m ∩ Icc 0 s) ≤ s/2 := by
  have hπ : C.θ (2*m+1) = Real.pi := by simpa [C.start] using C.period 0
  have hm : Monotone (reversedAngles C) :=
    fun i j hij => sub_le_sub_left (C.mono (Nat.sub_le_sub_left hij _)) _
  apply length_from_endpoints hm (by simp [reversedAngles,hπ]) _ s hs
  intro j hj
  let p := 2*m+1-2*j
  have h := move_pairs m C.θ C.period p j
  rw [show p+2*j = 2*m+1 by dsimp [p]; omega, hπ,
    show 2*m+1 = 0+(2*m+1) by omega, cost_periodic _ _ C.period] at h
  have hr := reverse_cost C j hj
  change arcCost j _ 0 + arcCost j _ p = _ at hr
  rw [hπ] at hr
  change _ ≤ Real.pi-C.θ p
  linarith [C.optimal p]

theorem reflection_pairedSet {m : ℕ} (C : MinimalAngles m) :
    pairedSet (reversedAngles C) m = (fun x => Real.pi-x) ⁻¹' pairedSet C.θ m := by
  ext x
  simp only [pairedSet, mem_preimage, mem_iUnion, exists_prop, Finset.mem_range, mem_Icc, reversedAngles]
  constructor <;> rintro ⟨i,hi,hl,hr⟩ <;> refine ⟨m-1-i, by omega, ?_, ?_⟩
  all_goals
    simp only [show 2*(m-1-i)+1 = 2*m+1-(2*i+2) by omega,
      show 2*(m-1-i)+2 = 2*m+1-(2*i+1) by omega,
      show 2*m+1-(2*m+1-(2*i+1)) = 2*i+1 by omega,
      show 2*m+1-(2*m+1-(2*i+2)) = 2*i+2 by omega]
    linarith

theorem reflection_preserves_length (p : ℝ) :
    MeasurePreserving (fun x : ℝ => p-x) volume volume := by
  have negPres : MeasurePreserving (fun x : ℝ => -x) volume volume :=
    ⟨measurable_neg, by simpa using Real.map_volume_mul_left (a := -1) (by norm_num)⟩
  simpa [Function.comp_def, sub_eq_add_neg] using (measurePreserving_add_left volume p).comp negPres

theorem suffix_length {m : ℕ} (C : MinimalAngles m) {s : ℝ} (hs : 0 ≤ s) :
    volume.real (pairedSet C.θ m ∩ Icc (Real.pi-s) Real.pi) ≤ s/2 := by
  let A := pairedSet C.θ m ∩ Icc (Real.pi-s) Real.pi
  have hm : MeasurableSet A := (pairedSet_measurable _ _).inter measurableSet_Icc
  have he := (reflection_preserves_length Real.pi).measure_preimage hm.nullMeasurableSet
  have h := reflected_prefix_length C hs
  rw [reflection_pairedSet, ← show (fun x => Real.pi-x) ⁻¹' Icc (Real.pi-s) Real.pi = Icc 0 s by
    simp [preimage_const_sub_Icc], ← preimage_inter] at h
  change (volume ((fun x => Real.pi-x) ⁻¹' A)).toReal ≤ s/2 at h
  rwa [he] at h

theorem paired_kernel {m : ℕ} (C : MinimalAngles m) {s : ℝ} (hs : 0 ≤ s)
    (k : ℝ → ℝ) (hk : ContinuousOn k (Icc 0 s)) (hd : AntitoneOn k (Icc 0 s))
    (hn : ∀ x ∈ Icc 0 s, 0 ≤ k x) :
    (∫ x in pairedSet C.θ m ∩ Icc 0 s, k x) ≤ (∫ x in Icc 0 s, k x)/2 ∧
    (∫ x in ((fun t => Real.pi-t) ⁻¹' pairedSet C.θ m) ∩ Icc 0 s, k x) ≤
      (∫ x in Icc 0 s, k x)/2 := by
  rw [← reflection_pairedSet]
  exact ⟨weighted_prefix hs _ (pairedSet_measurable _ _) (fun _ hx => prefix_length C hx.1) _ hk hd hn,
    weighted_prefix hs _ (pairedSet_measurable _ _) (fun _ hx => reflected_prefix_length C hx.1) _ hk hd hn⟩

theorem length_and_weighted_bounds {m : ℕ} (C : MinimalAngles m) {s : ℝ} (hs : s ∈ Icc 0 Real.pi) :
    let E := pairedSet C.θ m
    volume.real (E ∩ Icc 0 s) ≤ s/2 ∧ volume.real (E ∩ Icc (Real.pi-s) Real.pi) ≤ s/2 ∧
    ∀ k : ℝ → ℝ, ContDiffOn ℝ 1 k (Icc 0 s) → AntitoneOn k (Icc 0 s) →
      (∀ x ∈ Icc 0 s, 0 ≤ k x) →
      (∫ x in E ∩ Icc 0 s, k x) ≤ (∫ x in Icc 0 s, k x)/2 ∧
      (∫ x in ((fun t => Real.pi-t) '' E) ∩ Icc 0 s, k x) ≤ (∫ x in Icc 0 s, k x)/2 := by
  refine ⟨prefix_length C hs.1,suffix_length C hs.1,fun k hk hd hn => ?_⟩
  have ref (E : Set ℝ) : (fun t => Real.pi-t) '' E = (fun t => Real.pi-t) ⁻¹' E := by
    ext x
    constructor
    · rintro ⟨t,ht,rfl⟩; simpa using ht
    · intro hx; exact ⟨Real.pi-x,hx,by ring⟩
  rw [ref]
  exact paired_kernel C hs.1 k hk.continuousOn hd hn

end ReverseLittlewoodOfford
