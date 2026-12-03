import ReverseLittlewoodOfford.Signs
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace ReverseLittlewoodOfford

def moment {n : ℕ} (v : Fin n → ℤ) (e : Signing n) : ℤ :=
  ∑ i, sign (e i) * v i

def quadratic {n : ℕ} (v : Fin n → ℤ) (e : Signing n) : ℤ :=
  moment v e ^ 2 - moment (fun i => v i ^ 2) e

def mass {n : ℕ} (v : Fin n → ℤ) : ℤ := ∑ i, |v i|

theorem moment_bound {n : ℕ} (v : Fin n → ℤ) (e : Signing n) :
    |moment v e| ≤ mass v := by
  simpa [moment, mass, abs_mul] using
    Finset.abs_sum_le_sum_abs (fun i => sign (e i) * v i) Finset.univ

theorem second_moment_bound {n : ℕ} (v : Fin n → ℤ) (e : Signing n) :
    |moment (fun i => v i ^ 2) e| ≤ mass v ^ 2 := by
  refine (moment_bound _ _).trans ?_
  simpa [mass, abs_pow, sq_abs] using
    Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (fun i _ => abs_nonneg (v i))

theorem moment_append {n : ℕ} (v : Fin n → ℤ) (e : Signing n) (x : ℤ) (b : Bool) :
    moment (append v x) (append e b) = moment v e + sign b * x := by
  simp [moment, Fin.sum_univ_castSucc, append]

private theorem sq_append {n : ℕ} (v : Fin n → ℤ) (x : ℤ) :
    (fun i => append v x i ^ 2) = append (fun i => v i ^ 2) (x ^ 2) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [append]

theorem extension_formula {n : ℕ} (v : Fin n → ℤ) (e : Signing n) (M : ℤ) (a b : Bool) :
    quadratic (appendPair v M M) (appendPair e a b) =
      (moment v e + (sign a + sign b) * M)^2 -
      (moment (fun i => v i ^ 2) e + (sign a + sign b) * M^2) := by
  simp only [quadratic, appendPair, sq_append, moment_append]
  ring

theorem extension_same_bound {n : ℕ} (v : Fin n → ℤ) (ht : 0 < mass v)
    (e : Signing n) (b : Bool) :
    5 * mass v ^ 2 ≤ quadratic (appendPair v (3 * mass v) (3 * mass v)) (appendPair e b b) := by
  have first := abs_le.mp (moment_bound v e)
  have second := (abs_le.mp (second_moment_bound v e)).2
  rw [extension_formula]
  cases b <;> simp [sign] <;>
    nlinarith [mul_nonneg ht.le (sub_nonneg.mpr first.2),
      mul_nonneg ht.le (show 0 ≤ moment v e + mass v by linarith),
      sq_nonneg (moment v e), sq_pos_of_pos ht]

theorem extension_same_positive {n : ℕ} (v : Fin n → ℤ) (ht : 0 < mass v)
    (e : Signing n) (b : Bool) :
    0 < quadratic (appendPair v (3 * mass v) (3 * mass v)) (appendPair e b b) :=
  (show 0 < 5 * mass v ^ 2 by positivity).trans_le (extension_same_bound v ht e b)

theorem extension_opposite {n : ℕ} (v : Fin n → ℤ) (e : Signing n) (M : ℤ) (a : Bool) :
    quadratic (appendPair v M M) (appendPair e a (!a)) = quadratic v e := by
  rw [extension_formula]
  cases a <;> simp [sign, quadratic]

def negativeScore {n : ℕ} (v : Fin n → ℤ) (e : Signing n) : ℕ :=
  if total e = 1 ∧ quadratic v e < 0 then 1 else 0

def negativeCount {n : ℕ} (v : Fin n → ℤ) : ℕ := ∑ e, negativeScore v e

def oneLayer (n : ℕ) : Finset (Signing n) := Finset.univ.filter (fun e => total e = 1)

theorem negativeCount_eq_card {n : ℕ} (v : Fin n → ℤ) :
    negativeCount v = (Finset.univ.filter (fun e => total e = 1 ∧ quadratic v e < 0)).card := by
  simp [negativeCount, negativeScore]

theorem negativeCount_on_layer {n : ℕ} (v : Fin n → ℤ) :
    negativeCount v = ((oneLayer n).filter (fun e => quadratic v e < 0)).card := by
  rw [negativeCount_eq_card,oneLayer,Finset.filter_filter]

def base : Fin 5 → ℤ := ![-4, -3, 0, 3, 4]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem five_entry_base : (∀ e, total e = 1 → quadratic base e ≠ 0) ∧
    negativeCount base = 1 ∧ 0 < mass base := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem five_entry_values :
    (∀ e : Signing 5, total e = 1 → (quadratic base e < 0 ↔ e = ![true,false,true,false,true])) ∧
    quadratic base ![true,false,true,false,true] = -14 ∧
    quadratic base ![false,true,true,true,false] = 14 := by decide

private theorem score_extension {n : ℕ} (v : Fin n → ℤ) (ht : 0 < mass v)
    (e : Signing n) (a b : Bool) :
    negativeScore (appendPair v (3 * mass v) (3 * mass v)) (appendPair e a b) =
      if a = b then 0 else negativeScore v e := by
  by_cases h : a = b
  · subst b
    simp [negativeScore, not_lt.mpr (extension_same_positive v ht e a).le]
  · have hb : b = !a := by cases a <;> cases b <;> simp_all
    subst b
    unfold negativeScore
    rw [extension_opposite]
    cases a <;> simp [appendPair, total_append, sign]

theorem extension_double {n : ℕ} (v : Fin n → ℤ) (ht : 0 < mass v) :
    negativeCount (appendPair v (3 * mass v) (3 * mass v)) = 2 * negativeCount v := by
  unfold negativeCount
  let score := negativeScore (appendPair v (3 * mass v) (3 * mass v))
  change (∑ e, score e) = _
  rw [sum_signings_append, sum_signings_append (fun e => score (append e true)),
    sum_signings_append (fun e => score (append e false))]
  dsimp only [score]
  have hs (e : Signing n) (a b : Bool) := score_extension v ht e a b
  unfold appendPair at hs
  simp only [appendPair, hs]
  simp [two_mul]

theorem extension_nonzero {n : ℕ} (v : Fin n → ℤ) (ht : 0 < mass v)
    (hz : ∀ e, total e = 1 → quadratic v e ≠ 0) :
    ∀ e, total e = 1 → quadratic (appendPair v (3 * mass v) (3 * mass v)) e ≠ 0 := by
  intro w
  induction w using Fin.snocCases
  rename_i w b
  induction w using Fin.snocCases
  rename_i e a
  change total (appendPair e _ _) = 1 → quadratic _ (appendPair e _ _) ≠ 0
  intro hs
  by_cases h : a = b
  · subst b
    exact (extension_same_positive v ht e a).ne'
  · have hb : b = !a := by cases a <;> cases b <;> simp_all
    subst b
    rw [extension_opposite]
    apply hz
    cases a <;> simpa [appendPair, total_append, sign] using hs

theorem integer_parameters_step (k : ℕ) :
    ∃ v : Fin (5+2*k) → ℤ, 0 < mass v ∧
      (∀ e, total e = 1 → quadratic v e ≠ 0) ∧ negativeCount v = 2^k := by
  induction k with
  | zero => exact ⟨base, five_entry_base.2.2, five_entry_base.1, five_entry_base.2.1⟩
  | succ k ih =>
    obtain ⟨v, ht, hz, hc⟩ := ih
    rw [Nat.mul_succ, ← Nat.add_assoc]
    refine ⟨appendPair v (3 * mass v) (3 * mass v), ?_, extension_nonzero v ht hz, ?_⟩
    · unfold appendPair
      have hm {j : ℕ} (w : Fin j → ℤ) (x : ℤ) : mass (append w x) = mass w + |x| := by
        simp [mass, append, Fin.sum_univ_castSucc]
      rw [hm, hm]
      linarith [abs_nonneg (3 * mass v)]
    · rw [extension_double v ht, hc, pow_succ, Nat.mul_comm]

theorem integer_parameters {n : ℕ} (ho : Odd n) (hn : 5 ≤ n) :
    ∃ v : Fin n → ℤ, 0 < mass v ∧
      (∀ e, total e = 1 → quadratic v e ≠ 0) ∧ negativeCount v = 2^((n-5)/2) := by
  obtain ⟨m, hm⟩ := ho
  generalize hk : (n-5)/2 = k
  have he : n = 5+2*k := by omega
  rw [he]
  exact integer_parameters_step k

end ReverseLittlewoodOfford
