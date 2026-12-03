import ReverseLittlewoodOfford.Counting
import Mathlib.Logic.Equiv.Fin.Basic

namespace ReverseLittlewoodOfford
noncomputable section

private def slots (m : ℕ) : Fin m × Fin 2 ≃ Fin (2*m) :=
  finProdFinEquiv.trans (finCongr (Nat.mul_comm m 2))

private def endpointSigns {m : ℕ} (σ : Signing m) (δ : Bool) : Signing (2*m+1) :=
  Fin.cons (α := fun _ => Bool) δ fun k =>
    let p := (slots m).symm k
    if p.2 = 0 then !(σ p.1) else σ p.1

private theorem endpoint_at {m : ℕ} (σ : Signing m) (δ : Bool) (i : Fin m) (j : Fin 2) :
    endpointSigns σ δ ((slots m (i,j)).succ) = if j = 0 then !(σ i) else σ i := by
  simp [endpointSigns]

theorem endpoint_sum {m : ℕ} (C : MinimalAngles m) (σ : Signing m) (δ : Bool) :
    signedSum (fun i : Fin (2*m+1) => anglePoint (C.θ i)) (endpointSigns σ δ) =
      (sign δ : ℂ) + pairedSum C σ := by
  unfold signedSum
  rw [Fin.sum_univ_succ]
  simp only [endpointSigns, Fin.cons_zero,Fin.val_zero,C.start,anglePoint,Real.cos_zero,Real.sin_zero]
  change (sign δ : ℂ)*1 + _ = _
  rw [mul_one]
  congr 1
  let f (k : Fin (2*m)) := (sign (endpointSigns σ δ k.succ) : ℂ)*anglePoint (C.θ k.succ)
  change ∑ k, f k = _
  rw [← Equiv.sum_comp (slots m) f,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fin.sum_univ_two]
  simp only [f,endpoint_at]
  have he (j : Fin 2) : ((slots m (i,j)).succ : ℕ) = 2*i.val+j.val+1 := by
    change j.val+2*i.val+1 = _; omega
  simp only [he, Fin.val_zero,Fin.val_one,Nat.add_zero,if_true,one_ne_zero,if_false]
  cases h : σ i <;> simp [chord, h,sign] <;> abel

theorem paired_injection_bound {m : ℕ} (C : MinimalAngles m) :
    pairedCount C ≤ count (angleFamily (fun i : Fin (2*m+1) => C.θ i)) := by
  classical
  let anchor (σ : Signing m) := decide (‖pairedSum C σ + 1‖ ≤ 1)
  apply Finset.card_le_card_of_injOn (fun σ => endpointSigns σ (anchor σ))
  · intro σ hσ
    have h : admissible C σ := (Finset.mem_filter.mp hσ).2
    simp only [successful,Finset.mem_filter,Finset.mem_univ,true_and,angleFamily,endpoint_sum]
    by_cases hp : ‖pairedSum C σ+1‖ ≤ 1
    · have ha : anchor σ = true := by simp [anchor,hp]
      simpa [ha,sign,add_comm] using hp
    · have ha : anchor σ = false := by simp [anchor,hp]
      simpa [ha,sign,sub_eq_add_neg,add_comm] using h.resolve_left hp
  · intro σ _ τ _ he
    funext i
    simpa [endpoint_at] using congrFun he ((slots m (i,1)).succ)

theorem universal_lower {m : ℕ} (hm : 1 ≤ m) (V : UnitFamily (2*m+1)) : 2^(m-1) ≤ count V := by
  obtain ⟨C,h⟩ := reduce_to_minimal_angles V
  exact (paired_lower hm C).trans ((paired_injection_bound C).trans_eq h)

end
end ReverseLittlewoodOfford
