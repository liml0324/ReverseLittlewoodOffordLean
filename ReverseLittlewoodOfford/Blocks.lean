import ReverseLittlewoodOfford.Geometry

namespace ReverseLittlewoodOfford

noncomputable section

private theorem separation {p q b c : ℝ} (h : gap b + gap c ≤ p-q) :
    gap b ≤ |p| ∨ gap c ≤ |q| := by
  by_contra! hn
  linarith [le_abs_self p, neg_abs_le q]

private theorem edge_bound {z t : ℝ} (ht : 0 ≤ t) (hhalf : t ≤ 1/2) (hz : |z| ≤ t) :
    gap (z+t)+gap (z-t) ≤ gap (2*t) := by
  have h := gap_pair_bound (t := t) hz (by rw [abs_of_nonneg ht]; linarith)
  simpa [two_mul] using h

def blockA (A h k : ℝ) (x y : Bool) : ℝ := A + (if x then h else -h) + (if y then k else -k)
def blockB (B t u : ℝ) (x y : Bool) : ℝ := B + (if x then t else -t) - (if y then u else -u)

theorem two_of_four (A B h k t u : ℝ)
    (ht : 0 ≤ t) (hu : 0 ≤ u) (ht' : t ≤ 1/2) (hu' : u ≤ 1/2)
    (hB : |B| ≤ t+u) (hh : gap (2*t) ≤ 2*h) (hk : gap (2*u) ≤ 2*k) :
    2 ≤ ∑ x : Bool, ∑ y : Bool,
      (if gap (blockB B t u x y) ≤ |blockA A h k x y| then 1 else 0 : ℕ) := by
  let good (x y : Bool) := gap (blockB B t u x y) ≤ |blockA A h k x y|
  have diagonal : good true true ∨ good false false := by
    have hst : t+u+|t-u| ≤ 1 := by
      rcases le_or_gt u t with h | h
      · rw [abs_of_nonneg (sub_nonneg.mpr h)]; linarith
      · rw [abs_of_neg (sub_neg.mpr h)]; linarith
    have hgap := gap_pair_bound (t := t-u) hB hst
    rw [show t+u+(t-u) = 2*t by ring, show t+u-(t-u) = 2*u by ring] at hgap
    dsimp [good, blockA, blockB]
    apply separation
    rw [show B+t-u = B+(t-u) by ring, show B+-t- -u = B-(t-u) by ring]
    linarith
  have hB' := abs_le.mp hB
  have atPlus : good true true ∨ good true false ∨ good false true := by
    by_cases hz : B ≤ u-t
    · have hb := edge_bound hu hu' (z := B+t) (abs_le.mpr ⟨by linarith, by linarith⟩)
      apply Or.imp_right Or.inl
      apply separation
      dsimp [blockA, blockB]
      rw [show B+t- -u = (B+t)+u by ring]
      linarith
    · have hb := edge_bound ht ht' (z := B-u) (abs_le.mpr ⟨by linarith, by linarith⟩)
      apply Or.imp_right Or.inr
      apply separation
      dsimp [blockA, blockB]
      rw [show B+t-u = (B-u)+t by ring, show B+-t-u = (B-u)-t by ring]
      linarith
  have atMinus : good false false ∨ good true false ∨ good false true := by
    by_cases hz : B ≤ t-u
    · have hb := edge_bound ht ht' (z := B+u) (abs_le.mpr ⟨by linarith, by linarith⟩)
      apply Or.imp_right Or.inl
      apply Or.symm
      apply separation
      dsimp [blockA, blockB]
      rw [show B+t- -u = (B+u)+t by ring, show B+-t- -u = (B+u)-t by ring]
      linarith
    · have hb := edge_bound hu hu' (z := B-t) (abs_le.mpr ⟨by linarith, by linarith⟩)
      apply Or.imp_right Or.inr
      apply Or.symm
      apply separation
      dsimp [blockA, blockB]
      rw [show B+-t-u = (B-t)-u by ring, show B+-t- -u = (B-t)+u by ring]
      linarith
  change 2 ≤ ∑ x : Bool, ∑ y : Bool, (if good x y then 1 else 0 : ℕ)
  simp only [Fintype.sum_bool]
  by_cases a : good true true <;> by_cases b : good true false <;>
    by_cases c : good false true <;> by_cases d : good false false <;> simp_all

end
end ReverseLittlewoodOfford
