import ReverseLittlewoodOfford.Blocks
import ReverseLittlewoodOfford.Matching

namespace ReverseLittlewoodOfford
open Finset
noncomputable section

def signedWeight {α : Type*} [Fintype α] (w : α → ℝ) (s : α → Bool) :=
  ∑ i, (sign (s i) : ℝ)*w i

theorem signedWeight_mono {α : Type*} [Fintype α] (w : α → ℝ) (hw : ∀ i, 0 ≤ w i) :
    Monotone (signedWeight w) := by
  intro s t hst
  apply sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_right _ (hw i)
  have hi := hst i
  cases hs : s i <;> cases ht : t i <;> simp_all [sign,Bool.le_iff_imp]

/-- The indexing equivalence exhibits the matching as a partition. -/
theorem matching_partition {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (b : α → ℝ) (hb : ∀ i, 0 ≤ b i) :
    ∃ L : Finset (Finset α), ∃ p : (↥L × Bool) ≃ (α → Bool),
      ∀ l : ↥L, (∀ i, p (l,false) i ≤ p (l,true) i) ∧
      signedWeight b (p (l,false)) ≤ 0 ∧ 0 ≤ signedWeight b (p (l,true)) := by
  classical
  obtain ⟨H,f,hf⟩ := monotone_matching b hb
  let a (x : ↥(Hᶜ) × Bool) : Finset α := if x.2 then (f x.1).val else x.1.val
  have mem (l : ↥(Hᶜ)) (v : Bool) : a (l,v) ∈ H ↔ v = true := by cases v <;> simp [a,mem_compl.mp l.property,(f l).property]
  have bij : Function.Bijective a := by
    constructor
    · rintro ⟨l,x⟩ ⟨k,y⟩ h
      have hh : x = y := by
        have he : (x = true) ↔ (y = true) := by rw [← mem l x,← mem k y,h]
        cases x <;> cases y <;> simp_all
      subst y
      suffices l = k by simp [this]
      cases x
      · exact Subtype.ext h
      · exact f.injective (Subtype.ext h)
    · intro s
      by_cases h : s ∈ H
      · exact ⟨(f.symm ⟨s,h⟩,true), by simp [a]⟩
      · exact ⟨(⟨s,mem_compl.mpr h⟩,false),rfl⟩
  let p := (Equiv.ofBijective a bij).trans subsetSigning
  refine ⟨Hᶜ,p,fun l => ?_⟩
  obtain ⟨ho,hl,hu⟩ := hf l
  exact ⟨(subsetSigning_order _ _).mp ho,
    (subsetSigning_weight b l.val).trans_le hl,hu.trans_eq (subsetSigning_weight b (f l).val).symm⟩

theorem matching_size {k : ℕ} (hk : 1 ≤ k) {L : Type*} [Fintype L]
    (p : (L × Bool) ≃ Signing k) : Fintype.card L = 2^(k-1) := by
  have h := Fintype.card_congr p
  simp only [Fintype.card_prod,Fintype.card_bool,Signing,Fintype.card_fun,Fintype.card_fin] at h
  rw [show k = (k-1)+1 by omega, pow_succ] at h
  omega

private theorem weight_change {α : Type*} [Fintype α] (lo hi : α → Bool)
    (h : ∀ i, lo i ≤ hi i) (w : α → ℝ) :
    signedWeight w hi - signedWeight w lo = 2 * ∑ i ∈ univ.filter (fun i => lo i ≠ hi i), w i := by
  simp only [signedWeight,← sum_sub_distrib,sum_filter,mul_sum]
  apply sum_congr rfl
  intro i _
  have hh := h i
  cases hl : lo i <;> cases hu : hi i <;> simp_all [sign,Bool.le_iff_imp]
  ring

/-- Midpoints and displacements for both coordinate sums of a comparable pair. -/
theorem class_parameters {α : Type*} [Fintype α] (a b : α → ℝ) (s : Bool → α → Bool)
    (hc : ∀ i, s false i ≤ s true i) (hl : signedWeight b (s false) ≤ 0)
    (hu : 0 ≤ signedWeight b (s true))
    (hd : ∀ J : Finset α, 0 ≤ ∑ i ∈ J, b i ∧ (∑ i ∈ J, b i) ≤ 1/2 ∧
      gap (2 * ∑ i ∈ J, b i) ≤ 2 * ∑ i ∈ J, a i) :
    ∃ t h c d : ℝ, 0 ≤ t ∧ t ≤ 1/2 ∧ |c| ≤ t ∧ gap (2*t) ≤ 2*h ∧
      (∀ x, signedWeight b (s x) = c+(if x then t else -t)) ∧
      (∀ x, signedWeight a (s x) = d+(if x then h else -h)) := by
  let J := univ.filter fun i => s false i ≠ s true i
  have h₁ := weight_change _ _ hc a
  have h₂ := weight_change _ _ hc b
  let t := ∑ i ∈ J, b i
  let h := ∑ i ∈ J, a i
  change _ = 2*h at h₁
  change _ = 2*t at h₂
  obtain ⟨hpos,hhalf,hdisp⟩ := hd J
  refine ⟨t,h,signedWeight b (s false)+t,signedWeight a (s false)+h,hpos,hhalf,
    abs_le.mpr ⟨by linarith,by linarith⟩,hdisp,?_,?_⟩ <;> intro x <;> cases x <;> simp <;> linarith

end
end ReverseLittlewoodOfford
