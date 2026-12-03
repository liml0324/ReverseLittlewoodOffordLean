import ReverseLittlewoodOfford.Geometry
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Data.Fin.Tuple.Sort

namespace ReverseLittlewoodOfford

noncomputable section

def angleFamily {n : ℕ} (a : Fin n → ℝ) : UnitFamily n :=
  fun i => ⟨anglePoint (a i), anglePoint_unit _⟩

theorem count_reindex {n : ℕ} (V : UnitFamily n) (p : Equiv.Perm (Fin n)) :
    count (V ∘ p) = count V := by
  let e : Signing n ≃ Signing n :=
    ⟨fun s => s ∘ p.symm, fun s => s ∘ p, fun s => by ext; simp, fun s => by ext; simp⟩
  apply Finset.card_equiv e
  intro σ
  simp only [successful, Finset.mem_filter, Finset.mem_univ, true_and]
  have hs := Equiv.sum_comp p (fun i => (sign (σ (p.symm i)) : ℂ) * (V i).val)
  simpa [signedSum, Function.comp_def, e] using congrArg (fun z : Plane => ‖z‖ ≤ 1) hs |>.to_iff

theorem count_negations {n : ℕ} (V W : UnitFamily n) (b : Signing n)
    (hb : ∀ i, (W i).val = if b i then (V i).val else -(V i).val) : count W = count V := by
  let f (s : Signing n) (i : Fin n) := if b i then s i else !(s i)
  have inv (s) : f (f s) = s := by funext i; cases h : b i <;> simp [f,h]
  let p : Signing n ≃ Signing n := ⟨f,f,inv,inv⟩
  apply Finset.card_equiv p
  intro σ
  have hs : signedSum (fun i => (W i).val) σ = signedSum (fun i => (V i).val) (f σ) := by
    apply Finset.sum_congr rfl
    intro i _
    dsimp only
    rw [hb]
    cases h : b i <;> cases he : σ i <;> simp [f,h,he,sign]
  simp only [successful, Finset.mem_filter, Finset.mem_univ, true_and, hs]
  rfl

theorem count_rotation {n : ℕ} (V W : UnitFamily n) (u : Plane) (hu : ‖u‖ = 1)
    (hW : ∀ i, (W i).val = u * (V i).val) : count W = count V := by
  unfold count
  congr 1
  ext e
  have hs : signedSum (fun i => (W i).val) e = u*signedSum (fun i => (V i).val) e := by
    unfold signedSum
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    dsimp only
    rw [hW]; ring
  simp [successful, hs, norm_mul, hu]

theorem half_circle_rep (z : Plane) (hu : ‖z‖ = 1) :
    ∃ t ∈ Set.Ico 0 Real.pi, anglePoint t = z ∨ anglePoint t = -z := by
  have h := Complex.arg_le_pi z
  have hl := Complex.neg_pi_lt_arg z
  have he : anglePoint z.arg = z := by
    apply Complex.ext
    · simpa [anglePoint,hu] using Complex.norm_mul_cos_arg z
    · simpa [anglePoint,hu] using Complex.norm_mul_sin_arg z
  by_cases hz : z.arg < 0
  · refine ⟨z.arg+Real.pi, ⟨by linarith,by linarith⟩, Or.inr ?_⟩
    conv_rhs => rw [← he]
    apply Complex.ext <;> simp [anglePoint]
  by_cases hp : z.arg = Real.pi
  · refine ⟨0, ⟨le_rfl, Real.pi_pos⟩, Or.inr ?_⟩
    conv_rhs => rw [← he,hp]
    apply Complex.ext <;> simp [anglePoint]
  exact ⟨z.arg, ⟨le_of_not_gt hz,lt_of_le_of_ne h hp⟩, Or.inl he⟩

theorem sorted_representatives {n : ℕ} (V : UnitFamily n) :
    ∃ a : Fin n → ℝ, ∃ p : Equiv.Perm (Fin n), ∃ b : Signing n,
      Monotone a ∧ (∀ i, a i ∈ Set.Ico 0 Real.pi) ∧
      (∀ i, anglePoint (a i) = if b i then (V (p i)).val else -(V (p i)).val) ∧
      count (angleFamily a) = count V := by
  classical
  choose t ht he using fun i => half_circle_rep (V i).val (V i).property
  let p := Tuple.sort t
  let b (i : Fin n) := decide (anglePoint (t (p i)) = (V (p i)).val)
  have eqv (i) : anglePoint (t (p i)) = if b i then (V (p i)).val else -(V (p i)).val := by
    by_cases h : anglePoint (t (p i)) = (V (p i)).val
    · simp [b,h]
    · simpa [b,h] using (he (p i)).resolve_left h
  refine ⟨t ∘ p,p,b,Tuple.monotone_sort _,fun i => ht (p i),eqv,?_⟩
  exact (count_negations (V ∘ p) (angleFamily (t ∘ p)) b eqv).trans (count_reindex V p)

/-- Lift sorted representatives through successive semicircles. -/
def liftAngle {n : ℕ} (a : Fin (n+1) → ℝ) (j : ℕ) : ℝ :=
  a ⟨j%(n+1),Nat.mod_lt _ (by omega)⟩ + ((j/(n+1) : ℕ) : ℝ)*Real.pi

theorem liftAngle_period {n : ℕ} (a : Fin (n+1) → ℝ) (j : ℕ) :
    liftAngle a (j+(n+1)) = liftAngle a j + Real.pi := by
  simp [liftAngle, Nat.add_div_right _ (by omega : 0 < n+1), add_mul, add_assoc]

theorem liftAngle_mono {n : ℕ} (a : Fin (n+1) → ℝ) (hm : Monotone a)
    (ha : ∀ i, a i ∈ Set.Ico 0 Real.pi) : Monotone (liftAngle a) := by
  intro i j hij
  let x : Fin (n+1) := ⟨i%(n+1),Nat.mod_lt _ (by omega)⟩
  let y : Fin (n+1) := ⟨j%(n+1),Nat.mod_lt _ (by omega)⟩
  change a x + _ ≤ a y + _
  have hd : i/(n+1) ≤ j/(n+1) := Nat.div_le_div_right hij
  rcases lt_or_eq_of_le hd with h | h
  · have hr : ((i/(n+1) : ℕ) : ℝ) + 1 ≤ ((j/(n+1) : ℕ) : ℝ) := by
      exact_mod_cast h
    linarith [(ha x).2,(ha y).1,mul_le_mul_of_nonneg_right hr Real.pi_pos.le]
  · have hi := Nat.mod_add_div i (n+1)
    rw [h] at hi
    have hj := Nat.mod_add_div j (n+1)
    have hxy : x ≤ y := by change i%(n+1) ≤ j%(n+1); omega
    rw [h]
    exact add_le_add_right (hm hxy) _

def arcCost (m : ℕ) (a : ℕ → ℝ) (q : ℕ) :=
  ∑ i ∈ Finset.range m, (a (q+2*i+2) - a (q+2*i+1))

theorem anchor_exists (m : ℕ) (a : Fin (2*m+1) → ℝ) :
    ∃ q : Fin (2*m+1), ∀ r : Fin (2*m+1), arcCost m (liftAngle a) q ≤ arcCost m (liftAngle a) r := by
  obtain ⟨q,_,hq⟩ := Finset.exists_min_image Finset.univ
    (fun r : Fin (2*m+1) => arcCost m (liftAngle a) r) Finset.univ_nonempty
  exact ⟨q,fun r => hq r (Finset.mem_univ r)⟩

def anchorAngle {n : ℕ} (a : Fin (n+1) → ℝ) (q j : ℕ) :=
  liftAngle a (q+j) - liftAngle a q

theorem anchorAngle_count {n : ℕ} (a : Fin (n+1) → ℝ) (q : Fin (n+1)) :
    count (angleFamily (fun i : Fin (n+1) => anchorAngle a q i)) = count (angleFamily a) := by
  classical
  let p := Equiv.addLeft q
  let R := anglePoint (-liftAngle a q)
  let U : UnitFamily (n+1) := fun i =>
    ⟨R*(angleFamily a (p i)).val, by simp [R, norm_mul, anglePoint_unit, angleFamily]⟩
  let W := angleFamily (fun i : Fin (n+1) => anchorAngle a q i)
  have rot (u t : ℝ) : anglePoint (t-u) = anglePoint (-u)*anglePoint t := by
    apply Complex.ext <;> simp [anglePoint,Real.cos_sub,Real.sin_sub] <;> ring
  have eqv (i : Fin (n+1)) : (W i).val = (U i).val ∨ (W i).val = -(U i).val := by
    change anglePoint (liftAngle a (q.val+i.val) - liftAngle a q) = _ ∨ _
    rw [rot]
    change R*anglePoint (liftAngle a (q.val+i.val)) = R*anglePoint (a (q+i)) ∨
      anglePoint (anchorAngle a q i) = -(R*anglePoint (a (q+i)))
    have he : liftAngle a (q.val+i.val) = a (q+i) + (((q.val+i.val)/(n+1) : ℕ) : ℝ)*Real.pi := rfl
    have hb : (q.val+i.val)/(n+1) < 2 := (Nat.div_lt_iff_lt_mul (by omega)).2 (by omega)
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.le_of_lt_succ hb) with h | h
    · left; simp [he,h]
    · right
      rw [anchorAngle,rot,he,h]
      have hp (x : ℝ) : anglePoint (x+Real.pi) = -anglePoint x := by
        apply Complex.ext <;> simp [anglePoint]
      simp [hp,R]
  let b (i : Fin (n+1)) := decide ((W i).val = (U i).val)
  have hb (i) : (W i).val = if b i then (U i).val else -(U i).val := by
    by_cases h : (W i).val = (U i).val
    · simp [b,h]
    · simpa [b,h] using (eqv i).resolve_left h
  calc
    count W = count U := count_negations U W b hb
    _ = count (angleFamily a ∘ p) := count_rotation _ _ R (anglePoint_unit _) (fun _ => rfl)
    _ = _ := count_reindex _ _

end
end ReverseLittlewoodOfford
