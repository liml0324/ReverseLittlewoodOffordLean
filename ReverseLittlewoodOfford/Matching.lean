import ReverseLittlewoodOfford.Signs
import Mathlib.Combinatorics.SetFamily.HarrisKleitman
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace ReverseLittlewoodOfford

open Finset

private theorem match_upper_half {α : Type*} [Fintype α] [DecidableEq α]
    (H : Finset (Finset α)) (upper : IsUpperSet (H : Set (Finset α)))
    (half : Hᶜ.card = H.card) :
    ∃ f : (↥(Hᶜ) : Type _) ≃ ↥H, ∀ x, x.val ⊆ (f x).val := by
  classical
  let rel (x : ↥(Hᶜ)) (y : ↥H) := x.val ⊆ y.val
  have hall (S : Finset ↥(Hᶜ)) : S.card ≤ (univ.filter (fun y => ∃ x ∈ S, rel x y)).card := by
    let U : Finset (Finset α) := univ.filter (fun y => ∃ x ∈ S, x.val ⊆ y)
    have hU : IsUpperSet (U : Set (Finset α)) := by
      intro a b hab ha
      obtain ⟨x,hx,hxa⟩ := (mem_filter.mp ha).2
      exact mem_filter.mpr ⟨mem_univ _, x, hx, hxa.trans hab⟩
    have corr := hU.le_card_inter_finset upper
    have ht : 2^Fintype.card α = H.card + H.card := by
      have h := card_compl_add_card H
      simpa [half, Fintype.card_finset] using h.symm
    rw [ht, Nat.add_mul] at corr
    have hpos : 0 < H.card := by have := Nat.two_pow_pos (Fintype.card α); omega
    have hu : U.card ≤ 2*(U ∩ H).card := by
      by_contra! h
      nlinarith [Nat.mul_lt_mul_of_pos_right h hpos]
    have hl : S.card ≤ (U \ H).card := by
      let emb := Function.Embedding.subtype (fun x : Finset α => x ∈ Hᶜ)
      rw [← card_map emb]
      apply card_le_card
      intro y hy
      obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
      exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, x, hx, Subset.rfl⟩,
        mem_compl.mp x.property⟩
    have hN : (univ.filter (fun y : ↥H => ∃ x ∈ S, rel x y)).card = (U ∩ H).card := by
      let emb := Function.Embedding.subtype (fun x : Finset α => x ∈ H)
      rw [← card_map emb]
      congr 1
      ext y
      simp only [mem_map, mem_filter, mem_univ, true_and, mem_inter, U, rel, emb,
        Function.Embedding.subtype_apply]
      constructor
      · rintro ⟨x,hx,rfl⟩
        exact ⟨hx,x.property⟩
      · rintro ⟨hx,hy⟩
        exact ⟨⟨y,hy⟩,hx,rfl⟩
    have hsplit := card_sdiff_add_card_inter U H
    omega
  obtain ⟨f, hf, hrel⟩ := (Fintype.all_card_le_filter_rel_iff_exists_injective rel).mp hall
  have hc : Fintype.card ↥(Hᶜ) = Fintype.card ↥H := by
    simpa only [Fintype.card_coe] using half
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2 ⟨hf,hc⟩), hrel⟩

/-- A subset records the coordinates carrying the positive sign. -/
def subsetWeight {α : Type*} [Fintype α] (w : α → ℝ) (s : Finset α) : ℝ :=
  2 * ∑ i ∈ s, w i - ∑ i, w i

def subsetSigning {α : Type*} [Fintype α] [DecidableEq α] : Finset α ≃ (α → Bool) where
  toFun s i := decide (i ∈ s)
  invFun e := univ.filter fun i => e i = true
  left_inv s := by ext; simp
  right_inv e := by funext i; simp

theorem subsetSigning_order {α : Type*} [Fintype α] [DecidableEq α] (s t : Finset α) :
    s ⊆ t ↔ ∀ i, subsetSigning s i ≤ subsetSigning t i := by
  simp only [subsetSigning, Equiv.coe_fn_mk, Bool.le_iff_imp, decide_eq_true_eq]
  exact ⟨fun h i hi => h hi, fun h i hi => h i hi⟩

theorem subsetSigning_weight {α : Type*} [Fintype α] [DecidableEq α] (w : α → ℝ) (s : Finset α) :
    (∑ i, (sign (subsetSigning s i) : ℝ) * w i) = subsetWeight w s := by
  classical
  let g (i : α) := (sign (subsetSigning s i) : ℝ) * w i
  have hs : ∑ i ∈ s, g i = ∑ i ∈ s, w i :=
    sum_congr rfl fun i hi => by simp [g, subsetSigning, sign, hi]
  have hc : ∑ i ∈ sᶜ, g i = -(∑ i ∈ sᶜ, w i) := by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun i hi => by simp [g, subsetSigning, sign, mem_compl.mp hi]
  change ∑ i, g i = _
  unfold subsetWeight
  linarith [sum_compl_add_sum s g, sum_compl_add_sum s w]

/-- Harris's inequality on the indexed Boolean cube, including dimension zero. -/
theorem harris_cube {k : ℕ} (C D : Finset (Signing k))
    (hC : IsUpperSet (C : Set (Signing k))) (hD : IsUpperSet (D : Set (Signing k))) :
    C.card * D.card ≤ 2^k * (C ∩ D).card := by
  classical
  let e : Finset (Fin k) ≃ Signing k := subsetSigning
  let pull (S : Finset (Signing k)) := S.map e.symm.toEmbedding
  have mem (S : Finset (Signing k)) (x : Finset (Fin k)) : x ∈ pull S ↔ e x ∈ S := by
    simp [pull]
  have upper (S : Finset (Signing k)) (hu : IsUpperSet (S : Set (Signing k))) :
      IsUpperSet (pull S : Set (Finset (Fin k))) := by
    intro x y hxy hx
    exact (mem S y).mpr (hu ((subsetSigning_order x y).mp hxy) ((mem S x).mp hx))
  have inter : pull (C ∩ D) = pull C ∩ pull D := by
    ext x
    simp only [mem_inter, mem]
  have corr := (upper C hC).le_card_inter_finset (upper D hD)
  rw [← inter] at corr
  simpa [pull] using corr

theorem monotone_matching {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (w : α → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∃ H : Finset (Finset α), ∃ f : ↥(Hᶜ) ≃ ↥H,
      ∀ x, x.val ⊆ (f x).val ∧ subsetWeight w x.val ≤ 0 ∧ 0 ≤ subsetWeight w (f x).val := by
  classical
  let pivot := Classical.arbitrary α
  let H : Finset (Finset α) := univ.filter fun s =>
    0 < subsetWeight w s ∨ (subsetWeight w s = 0 ∧ pivot ∈ s)
  have memH (s) : s ∈ H ↔ 0 < subsetWeight w s ∨ (subsetWeight w s = 0 ∧ pivot ∈ s) := by
    simp [H]
  have hup : IsUpperSet (H : Set (Finset α)) := by
    intro s t hst hs
    have hsum := sum_le_sum_of_subset_of_nonneg hst (fun i _ _ => hw i)
    have hmono : subsetWeight w s ≤ subsetWeight w t := by unfold subsetWeight; linarith
    apply (memH _).2
    rcases (memH _).1 hs with h | ⟨hz,hp⟩
    · exact Or.inl (h.trans_le hmono)
    · rcases lt_or_eq_of_le hmono with h | h
      · exact Or.inl (hz ▸ h)
      · exact Or.inr ⟨h.symm.trans hz,hst hp⟩
  have hc (s : Finset α) : subsetWeight w sᶜ = -subsetWeight w s := by
    unfold subsetWeight
    linarith [sum_compl_add_sum s w]
  have half : Hᶜ.card = H.card := by
    apply card_bijective (fun s : Finset α => sᶜ) (Function.Involutive.bijective compl_compl)
    intro s
    rw [mem_compl, memH, memH, hc, mem_compl]
    rcases lt_trichotomy (subsetWeight w s) 0 with h | h | h
    · simp [h, h.ne, not_lt.mpr h.le]
    · simp [h]
    · simp [h, h.ne', not_lt.mpr h.le]
  obtain ⟨f,hf⟩ := match_upper_half H hup half
  refine ⟨H, f, fun x => ⟨hf x, ?_, ?_⟩⟩
  · exact le_of_not_gt fun h => (mem_compl.mp x.property) ((memH _).2 (Or.inl h))
  · rcases (memH _).1 (f x).property with h | ⟨h,_⟩ <;> linarith

end ReverseLittlewoodOfford
