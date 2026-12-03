import ReverseLittlewoodOfford.Signs
import Mathlib.Data.Complex.Norm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace ReverseLittlewoodOfford

noncomputable section

abbrev Plane := ℂ
abbrev UnitFamily (n : ℕ) := Fin n → {z : Plane // ‖z‖ = 1}

theorem norm_sq_coordinates (z : Plane) : ‖z‖ ^ 2 = z.re^2 + z.im^2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]

def signedSum {n : ℕ} (v : Fin n → Plane) (e : Signing n) : Plane :=
  ∑ i, (sign (e i) : ℂ) * v i

def successful {n : ℕ} (v : UnitFamily n) : Finset (Signing n) :=
  Finset.univ.filter fun e => ‖signedSum (fun i => (v i).val) e‖ ≤ 1

def count {n : ℕ} (v : UnitFamily n) : ℕ := (successful v).card

private theorem count_exists (n : ℕ) : ∃ k, ∃ v : UnitFamily n, count v = k :=
  ⟨_, fun _ => ⟨1, by norm_num [Complex.norm_def, Complex.normSq_apply]⟩, rfl⟩

open Classical in
def minimum (n : ℕ) : ℕ := Nat.find (count_exists n)

theorem minimum_attained (n : ℕ) : ∃ v : UnitFamily n, count v = minimum n := by
  classical
  exact Nat.find_spec (count_exists n)

theorem minimum_le {n : ℕ} (v : UnitFamily n) : minimum n ≤ count v := by
  classical
  exact Nat.find_min' (count_exists n) ⟨v, rfl⟩

def probability (n : ℕ) : ℝ := (minimum n : ℝ) / 2^n

def uniformProbability {n : ℕ} (s : Finset (Signing n)) : ℝ :=
  (s.card : ℝ) / Fintype.card (Signing n)

theorem cube_card (n : ℕ) : Fintype.card (Signing n) = 2^n := by
  simp [Signing, Fintype.card_fun]

theorem independent_uniform_signs {n : ℕ} (s : Fin n → Finset Bool) :
    uniformProbability (Fintype.piFinset s) = ∏ i, ((s i).card : ℝ) / 2 := by
  simp [uniformProbability, Fintype.card_piFinset, cube_card, Finset.prod_div_distrib]

theorem success_probability {n : ℕ} (v : UnitFamily n) :
    uniformProbability (successful v) = (count v : ℝ) / 2^n := by
  simp [uniformProbability, count, cube_card]

theorem count_le_cube {n : ℕ} (v : UnitFamily n) : count v ≤ 2^n := by
  simpa only [Finset.card_univ,cube_card] using (Finset.card_le_univ (successful v))

theorem minimum_uniform_probability (n : ℕ) :
    IsLeast (Set.range (fun v : UnitFamily n => uniformProbability (successful v))) (probability n) := by
  obtain ⟨v,hv⟩ := minimum_attained n
  refine ⟨⟨v,by simp only [success_probability,hv,probability]⟩,?_⟩
  rintro _ ⟨u,rfl⟩
  change probability n ≤ uniformProbability (successful u)
  rw [success_probability,probability]
  exact div_le_div_of_nonneg_right (by exact_mod_cast minimum_le u) (by positivity)

theorem signedSum_negate {n : ℕ} (v : Fin n → Plane) (e : Signing n) :
    signedSum v (fun i => !(e i)) = -signedSum v e := by
  unfold signedSum
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases h : e i <;> simp [sign, h]

theorem norm_signedSum_one (v : UnitFamily 1) (e : Signing 1) :
    ‖signedSum (fun i => (v i).val) e‖ = 1 := by
  simp only [signedSum, Fin.sum_univ_one]
  cases e 0 <;> simp [sign, (v 0).property]

theorem probability_one : probability 1 = 1 := by
  obtain ⟨v, hv⟩ := minimum_attained 1
  have hu : successful v = Finset.univ := by
    ext e
    simp [successful, norm_signedSum_one]
  rw [probability, ← hv, count, hu, Finset.card_univ, cube_card]
  norm_num

theorem total_parity {n : ℕ} (e : Signing n) : total e % 2 = (n : ℤ) % 2 := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    induction e using Fin.snocCases with
    | _ e b =>
      change total (append e b) % 2 = _
      rw [total_append]
      have h := ih e
      cases b <;> simp [sign] <;> omega

def evenFamily (k : ℕ) : UnitFamily (2*k+2) :=
  append (fun _ => ⟨1, by norm_num [Complex.norm_def, Complex.normSq_apply]⟩) ⟨Complex.I, Complex.norm_I⟩

theorem even_coordinates (k : ℕ) (σ : Signing (2*k+2)) :
    ∃ a : ℤ, ∃ b : Bool, a % 2 = 1 ∧
      signedSum (fun i => (evenFamily k i).val) σ = (a:ℂ) + (sign b:ℂ)*Complex.I := by
  induction σ using Fin.snocCases with
  | _ e b =>
    refine ⟨total e,b,?_,?_⟩
    · have hp := total_parity e
      push_cast at hp
      omega
    · simp [evenFamily,signedSum,append,Fin.sum_univ_castSucc,total]

theorem even_norm_sq (k : ℕ) (σ : Signing (2*k+2)) :
    2 ≤ ‖signedSum (fun i => (evenFamily k i).val) σ‖^2 := by
  obtain ⟨a,b,ha,h⟩ := even_coordinates k σ
  have hsq : (1:ℤ) ≤ a^2 := by
    rcases le_or_gt a 0 with h | h
    · have : a ≤ -1 := by omega
      nlinarith [mul_nonneg_of_nonpos_of_nonpos (show a+1 ≤ 0 by omega) (show a-1 ≤ 0 by omega)]
    · have : 1 ≤ a := by omega
      nlinarith [mul_nonneg (show 0 ≤ a+1 by omega) (show 0 ≤ a-1 by omega)]
  have hr : (1:ℝ) ≤ (a:ℝ)^2 := by exact_mod_cast hsq
  rw [h,norm_sq_coordinates]
  cases b <;> simp [sign] <;> linarith

theorem even_witness (k : ℕ) : ∃ v : UnitFamily (2*k+2), count v = 0 := by
  refine ⟨evenFamily k,?_⟩
  have h (σ : Signing (2*k+2)) : ¬ ‖signedSum (fun i => (evenFamily k i).val) σ‖ ≤ 1 := by
    intro hle
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hle 2
    linarith [even_norm_sq k σ]
  simp [count,successful,h]

theorem probability_even {n : ℕ} (hp : 0 < n) (he : Even n) : probability n = 0 := by
  obtain ⟨m, hm⟩ := he
  have hn : n = 2*(m-1)+2 := by omega
  rw [hn]
  obtain ⟨v, hv⟩ := even_witness (m-1)
  have h := minimum_le v
  rw [hv] at h
  simp [probability, Nat.eq_zero_of_le_zero h]

end
end ReverseLittlewoodOfford
