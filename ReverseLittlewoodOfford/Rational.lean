import ReverseLittlewoodOfford.Plane
import ReverseLittlewoodOfford.Integer
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Complex.BigOperators

namespace ReverseLittlewoodOfford

noncomputable section

def parameterPoint (t : ℝ) : Plane :=
  ⟨(1-t^2)/(1+t^2), 2*t/(1+t^2)⟩

theorem parameterPoint_unit (t : ℝ) : ‖parameterPoint t‖ = 1 := by
  have hd : 0 < 1+t^2 := by positivity
  have hs := norm_sq_coordinates (parameterPoint t)
  have he : ((1-t^2)/(1+t^2))^2 + (2*t/(1+t^2))^2 = 1 := by
    field_simp
    ring
  change ‖parameterPoint t‖^2 = ((1-t^2)/(1+t^2))^2 + (2*t/(1+t^2))^2 at hs
  nlinarith [norm_nonneg (parameterPoint t)]

def RationalPoint (z : Plane) : Prop := ∃ x y : ℚ, z.re = x ∧ z.im = y

theorem parameterPoint_rational (q : ℚ) : RationalPoint (parameterPoint q) := by
  refine ⟨(1-q^2)/(1+q^2), 2*q/(1+q^2), ?_, ?_⟩ <;>
    simp [parameterPoint]

theorem parameterPoint_injective : Function.Injective parameterPoint := by
  intro s t h
  have recov (a : ℝ) : (parameterPoint a).im / (1+(parameterPoint a).re) = a := by
    have hd : 0 < 1+a^2 := by positivity
    have hx : 1+(1-a^2)/(1+a^2) = 2/(1+a^2) := by field_simp; ring
    simp only [parameterPoint, hx]
    field_simp
  rw [← recov s, h, recov]

theorem parameterPoint_right {t : ℝ} (ht : |t| < 1) : 0 < (parameterPoint t).re := by
  have h := abs_lt.mp ht
  exact div_pos (by nlinarith [mul_pos (sub_pos.mpr h.2) (show 0 < 1+t by linarith)]) (by positivity)

def scale (n : ℕ) (K : ℤ) : ℝ := 1 / (4*(n : ℝ)*(K : ℝ)^2)

def realization {n : ℕ} (v : Fin n → ℤ) (K : ℤ) : UnitFamily n :=
  fun i => ⟨parameterPoint (scale n K * v i), parameterPoint_unit _⟩

theorem realization_rational {n : ℕ} (v : Fin n → ℤ) (K : ℤ) (i : Fin n) :
    RationalPoint (realization v K i).val := by
  let q : ℚ := 1/(4*(n : ℚ)*(K : ℚ)^2)*v i
  have hq : (q : ℝ) = scale n K * v i := by simp [q, scale]
  simpa only [realization, hq] using parameterPoint_rational q

def weightedMoment {n : ℕ} (v : Fin n → ℤ) (e : Signing n) (t : ℝ) (r : ℕ) : ℝ :=
  ∑ i, (sign (e i) : ℝ) * (v i : ℝ)^r / (1+(t*(v i : ℝ))^2)

private theorem abs_real_sign (b : Bool) : |(sign b : ℝ)| = 1 := by cases b <;> norm_num [sign]

theorem weightedMoment_bound {n : ℕ} (v : Fin n → ℤ) (e : Signing n) (t K : ℝ)
    (hK : ∀ i, |(v i : ℝ)| ≤ K) (r : ℕ) :
    |weightedMoment v e t r| ≤ n * K^r := by
  calc
    _ ≤ ∑ i, |(sign (e i) : ℝ) * (v i : ℝ)^r / (1+(t*(v i : ℝ))^2)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin n, K^r := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_div, abs_mul, abs_real_sign, one_mul, abs_pow, abs_of_pos (by positivity : 0 < 1+(t*(v i : ℝ))^2)]
      exact (div_le_self (by positivity) (by nlinarith [sq_nonneg (t*(v i : ℝ))])).trans
        (pow_le_pow_left₀ (abs_nonneg _) (hK i) r)
    _ = _ := by simp

theorem weightedMoment_error {n : ℕ} (v : Fin n → ℤ) (e : Signing n) (t K : ℝ)
    (hK : ∀ i, |(v i : ℝ)| ≤ K) (r : ℕ) :
    |weightedMoment v e t r - (moment (fun i => v i ^ r) e : ℝ)| ≤
      n*t^2*K^(r+2) := by
  have hid : weightedMoment v e t r - (moment (fun i => v i ^ r) e : ℝ) =
      -(t^2 * weightedMoment v e t (r+2)) := by
    unfold weightedMoment moment
    push_cast
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have hd : 0 < 1+(t*(v i : ℝ))^2 := by positivity
    field_simp
    ring
  rw [hid, abs_neg, abs_mul, abs_of_nonneg (sq_nonneg t)]
  calc
    _ ≤ t^2 * (n * K^(r+2)) := mul_le_mul_of_nonneg_left (weightedMoment_bound v e t K hK _) (sq_nonneg t)
    _ = _ := by ring

theorem realization_coordinates {n : ℕ} (v : Fin n → ℤ) (K : ℤ) (e : Signing n) :
    let t := scale n K
    let S := signedSum (fun i => (realization v K i).val) e
    S.re = total e - 2*t^2*weightedMoment v e t 2 ∧
    S.im = 2*t*weightedMoment v e t 1 := by
  dsimp only
  simp only [signedSum, realization, parameterPoint, Complex.re_sum, Complex.im_sum,
    Complex.mul_re, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul, add_zero, sub_zero]
  unfold weightedMoment total
  push_cast
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  constructor <;> apply Finset.sum_congr rfl <;> intro i hi
  all_goals
    have hd : 0 < 1+(scale n K*(v i : ℝ))^2 := by positivity
    field_simp
    ring

theorem scaled_error {n : ℕ} (hn : 0 < n) (v : Fin n → ℤ) (e : Signing n)
    (K : ℤ) (hk : 1 ≤ K) (hb : ∀ i, |v i| ≤ K) :
    let t := scale n K
    let w := weightedMoment v e t
    |w 1 ^ 2 - w 2 + t^2 * w 2 ^ 2 - (quadratic v e : ℝ)| ≤ 1/4 := by
  let t := scale n K
  let w := weightedMoment v e t
  let l : ℝ := moment v e
  let l₂ : ℝ := moment (fun i => v i^2) e
  change |w 1 ^ 2 - w 2 + t^2 * w 2 ^ 2 - (quadratic v e : ℝ)| ≤ 1/4
  have hkr : (1 : ℝ) ≤ K := by exact_mod_cast hk
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hbr (i) : |(v i : ℝ)| ≤ K := by exact_mod_cast hb i
  have h1 : |w 1 - l| ≤ n*t^2*(K:ℝ)^3 := by
    simpa [w, l] using weightedMoment_error v e t K hbr 1
  have h2 : |w 2 - l₂| ≤ n*t^2*(K:ℝ)^4 := weightedMoment_error v e t K hbr 2
  have hw1 : |w 1| ≤ n*(K:ℝ) := by simpa [w] using weightedMoment_bound v e t K hbr 1
  have hl : |l| ≤ n*(K:ℝ) := by
    simpa [l, weightedMoment, moment] using weightedMoment_bound v e 0 K hbr 1
  have hw2 := weightedMoment_bound v e t K hbr 2
  change |w 2| ≤ n*(K:ℝ)^2 at hw2
  have hplus : |w 1 + l| ≤ 2*(n*(K:ℝ)) := by linarith [abs_add (w 1) l]
  have hfactor := mul_le_mul h1 hplus (abs_nonneg _) (by positivity)
  have hsq := mul_le_mul hw2 hw2 (abs_nonneg _) (by positivity)
  rw [← sq, sq_abs, ← sq] at hsq
  have hq : (quadratic v e : ℝ) = l^2-l₂ := by simp [quadratic, l, l₂]
  rw [hq]
  calc
    _ = |((w 1-l)*(w 1+l) - (w 2-l₂)) + t^2*w 2^2| := by congr 1; ring
    _ ≤ |(w 1-l)*(w 1+l)| + |w 2-l₂| + |t^2*w 2^2| := by
      linarith [abs_add ((w 1-l)*(w 1+l) - (w 2-l₂)) (t^2*w 2^2),
        abs_sub ((w 1-l)*(w 1+l)) (w 2-l₂)]
    _ ≤ (3*(n:ℝ)^2+n)*t^2*(K:ℝ)^4 := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ t^2*w 2^2)]
      nlinarith [mul_le_mul_of_nonneg_left hsq (sq_nonneg t)]
    _ ≤ 4*(n:ℝ)^2*t^2*(K:ℝ)^4 := by
      have hnn : (n:ℝ) ≤ (n:ℝ)^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hnr) (show 0 ≤ (n:ℝ) by positivity)]
      gcongr
      linarith
    _ = 1/4 := by
      dsimp [t, scale]
      field_simp
      ring

theorem norm_comparison {n : ℕ} (v : Fin n → ℤ) (K : ℤ) (e : Signing n) (hs : total e = 1) :
    let t := scale n K
    let w := weightedMoment v e t
    let S := signedSum (fun i => (realization v K i).val) e
    ‖S‖^2-1 = 4*t^2*(w 1^2-w 2+t^2*w 2^2) := by
  dsimp only
  rw [norm_sq_coordinates, (realization_coordinates v K e).1,
    (realization_coordinates v K e).2, hs]
  push_cast
  ring

theorem scale_pos {n : ℕ} (hn : 0 < n) {K : ℤ} (hk : 1 ≤ K) : 0 < scale n K := by
  have : (0:ℝ) < K := by exact_mod_cast (show (0:ℤ) < K by omega)
  unfold scale
  positivity

theorem realization_horizontal_bound {n : ℕ} (hn : 0 < n) (v : Fin n → ℤ)
    (K : ℤ) (hk : 1 ≤ K) (hb : ∀ i, |v i| ≤ K) (e : Signing n)
    (hs : 3 ≤ |total e|) :
    let S := signedSum (fun i => (realization v K i).val) e
    3 - 1/(8*(n:ℝ)*(K:ℝ)^2) ≤ |S.re| ∧ 1 < 3 - 1/(8*(n:ℝ)*(K:ℝ)^2) := by
  let S := signedSum (fun i => (realization v K i).val) e
  have hkr : (1:ℝ) ≤ K := by exact_mod_cast hk
  have hnr : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hbr (i) : |(v i : ℝ)| ≤ K := by exact_mod_cast hb i
  have hw := weightedMoment_bound v e (scale n K) K hbr 2
  have he : 2*(scale n K)^2*((n:ℝ)*K^2) = 1/(8*(n:ℝ)*(K:ℝ)^2) := by
    dsimp [scale]
    field_simp
    ring
  have hdiff : |(total e : ℝ) - S.re| ≤ 1/(8*(n:ℝ)*(K:ℝ)^2) := by
    rw [show S.re = _ from (realization_coordinates v K e).1, sub_sub_cancel,
      abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * scale n K ^ 2), ← he]
    exact mul_le_mul_of_nonneg_left hw (by positivity)
  have hsr : (3 : ℝ) ≤ |(total e : ℝ)| := by exact_mod_cast hs
  have tri := abs_sub_le (total e : ℝ) S.re 0
  simp only [sub_zero] at tri
  refine ⟨by change _ ≤ |S.re|; linarith,?_⟩
  have hK2 : 1 ≤ (K:ℝ)^2 := by nlinarith
  have hnK := mul_le_mul hnr hK2 (by norm_num) (by positivity)
  have small : 1/(8*(n:ℝ)*(K:ℝ)^2) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  linarith

theorem realization_large_total {n : ℕ} (hn : 0 < n) (v : Fin n → ℤ)
    (K : ℤ) (hk : 1 ≤ K) (hb : ∀ i, |v i| ≤ K) (e : Signing n)
    (hs : 3 ≤ |total e|) : 1 < ‖signedSum (fun i => (realization v K i).val) e‖ := by
  obtain ⟨hbnd,hstrict⟩ := realization_horizontal_bound hn v K hk hb e hs
  exact hstrict.trans_le (hbnd.trans (Complex.abs_re_le_norm _))

theorem realization_one_layer {n : ℕ} (hn : 0 < n) (v : Fin n → ℤ)
    (K : ℤ) (hk : 1 ≤ K) (hb : ∀ i, |v i| ≤ K) (e : Signing n)
    (hs : total e = 1) (hz : quadratic v e ≠ 0) :
    let S := signedSum (fun i => (realization v K i).val) e
    (‖S‖ ≤ 1 ↔ quadratic v e < 0) ∧ ‖S‖ ≠ 1 := by
  let S := signedSum (fun i => (realization v K i).val) e
  let t := scale n K
  let w := weightedMoment v e t
  let D := w 1^2 - w 2 + t^2*w 2^2
  have herr : |D - (quadratic v e : ℝ)| ≤ 1/4 := scaled_error hn v e K hk hb
  have heq : ‖S‖^2-1 = 4*t^2*D := norm_comparison v K e hs
  have ht : 0 < 4*t^2 := by have : 0 < t := scale_pos hn hk; positivity
  change (‖S‖ ≤ 1 ↔ quadratic v e < 0) ∧ ‖S‖ ≠ 1
  obtain ⟨hlo,hhi⟩ := abs_le.mp herr
  rcases lt_or_gt_of_ne hz with h | h
  · have hq : (quadratic v e : ℝ) ≤ -1 := by exact_mod_cast (show quadratic v e ≤ -1 by omega)
    have neg_of_error (d q : ℝ) (a : d-q ≤ 1/4) (b : q ≤ -1) : d < 0 := by linarith
    have hd := neg_of_error _ _ hhi hq
    have hs' : ‖S‖ < 1 := by nlinarith [mul_neg_of_pos_of_neg ht hd, norm_nonneg S]
    exact ⟨iff_of_true hs'.le h, hs'.ne⟩
  · have hq : (1 : ℝ) ≤ quadratic v e := by exact_mod_cast (show 1 ≤ quadratic v e by omega)
    have pos_of_error (d q : ℝ) (a : -(1/4) ≤ d-q) (b : 1 ≤ q) : 0 < d := by linarith
    have hd := pos_of_error _ _ hlo hq
    have hs' : 1 < ‖S‖ := by nlinarith [mul_pos ht hd, norm_nonneg S]
    exact ⟨iff_of_false (not_le.mpr hs') (not_lt.mpr h.le), hs'.ne'⟩

def flip {n : ℕ} (e : Signing n) : Signing n := fun i => !(e i)

theorem flip_flip {n : ℕ} (e : Signing n) : flip (flip e) = e := by
  funext i
  simp [flip]

theorem total_flip {n : ℕ} (e : Signing n) : total (flip e) = -total e := by
  unfold total
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases h : e i <;> simp [flip, h, sign]

theorem rational_realization_bound {n : ℕ} (ho : Odd n) (v : Fin n → ℤ)
    (K : ℤ) (hk : 1 ≤ K) (hb : ∀ i, |v i| ≤ K)
    (hz : ∀ e, total e = 1 → quadratic v e ≠ 0) :
    let V := realization v K
    (∀ i, RationalPoint (V i).val) ∧
      (∀ e, ‖signedSum (fun i => (V i).val) e‖ ≠ 1) ∧ count V = 2 * negativeCount v := by
  classical
  obtain ⟨k,hk'⟩ := ho
  have hn : 0 < n := by omega
  let V := realization v K
  let L (e : Signing n) := ‖signedSum (fun i => (V i).val) e‖
  have flipNorm (e : Signing n) : L (flip e) = L e := by
    exact (congrArg norm (signedSum_negate (fun i => (V i).val) e)).trans (norm_neg _)
  have layer (e : Signing n) (h : total e = 1) :
      (L e ≤ 1 ↔ quadratic v e < 0) ∧ L e ≠ 1 :=
    realization_one_layer hn v K hk hb e h (hz e h)
  have split (e : Signing n) : L e ≠ 1 ∧
      (if L e ≤ 1 then 1 else 0 : ℕ) = negativeScore v e + negativeScore v (flip e) := by
    by_cases hp : total e = 1
    · have h := layer e hp
      exact ⟨h.2, by simp [negativeScore, total_flip, hp, h.1]⟩
    by_cases hm : total e = -1
    · have hf : total (flip e) = 1 := by rw [total_flip, hm]; decide
      have h := layer (flip e) hf
      rw [flipNorm] at h
      exact ⟨h.2, by simp [negativeScore, hp, hf, h.1]⟩
    · have hpar := total_parity e
      have hs : 3 ≤ |total e| := by
        have hh : (n : ℤ) = 2*(k : ℤ)+1 := by exact_mod_cast hk'
        rw [le_abs]
        omega
      have h := realization_large_total hn v K hk hb e hs
      change 1 < L e at h
      have hf : total (flip e) ≠ 1 := by rw [total_flip]; omega
      exact ⟨h.ne', by simp [not_le.mpr h, negativeScore, hp, hf]⟩
  refine ⟨realization_rational v K, fun e => (split e).1, ?_⟩
  have hs : count V = ∑ e, (if L e ≤ 1 then 1 else 0 : ℕ) := by
    simp [L, count, successful]
  let perm : Signing n ≃ Signing n := ⟨flip,flip,flip_flip,flip_flip⟩
  have hr : (∑ e, negativeScore v (flip e)) = negativeCount v := perm.sum_comp _
  change count V = _
  rw [hs]
  simp_rw [(split _).2]
  rw [Finset.sum_add_distrib, hr, two_mul, negativeCount]

def maxMagnitude {n : ℕ} (hn : 0 < n) (v : Fin n → ℤ) : ℤ :=
  Finset.univ.sup' ⟨⟨0,hn⟩,Finset.mem_univ _⟩ (fun i => |v i|)

theorem rational_realization {n : ℕ} (ho : Odd n) (v : Fin n → ℤ)
    (hk : 1 ≤ maxMagnitude ho.pos v)
    (hz : ∀ e, total e = 1 → quadratic v e ≠ 0) :
    let K := maxMagnitude ho.pos v
    let V := realization v K
    (∀ i, RationalPoint (V i).val) ∧
      (∀ e, ‖signedSum (fun i => (V i).val) e‖ ≠ 1) ∧ count V = 2 * negativeCount v :=
  rational_realization_bound ho v _ hk (fun i => Finset.le_sup' (fun i => |v i|) (Finset.mem_univ i)) hz

end
end ReverseLittlewoodOfford
