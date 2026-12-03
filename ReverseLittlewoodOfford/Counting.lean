import ReverseLittlewoodOfford.Location
import ReverseLittlewoodOfford.ClassPairs

namespace ReverseLittlewoodOfford
open Finset
noncomputable section

private def mix {n : ℕ} (P : Fin n → Prop) [DecidablePred P] (s t : Signing n) : Signing n :=
  fun i => if P i then s i else t i

private def shuffle {n : ℕ} (P : Fin n → Prop) [DecidablePred P] :
    Equiv.Perm (Signing n × Signing n) where
  toFun z := (mix P z.1 z.2, mix P z.2 z.1)
  invFun z := (mix P z.1 z.2, mix P z.2 z.1)
  left_inv z := by ext i <;> by_cases h : P i <;> simp [mix,h]
  right_inv z := by ext i <;> by_cases h : P i <;> simp [mix,h]

def pairedCount {m : ℕ} (C : MinimalAngles m) : ℕ := by
  classical
  exact (univ.filter (admissible C)).card

theorem paired_lower {m : ℕ} (hm : 1 ≤ m) (C : MinimalAngles m) : 2^(m-1) ≤ pairedCount C := by
  classical
  haveI : Nonempty (Fin m) := ⟨⟨0,by omega⟩⟩
  let P (i : Fin m) := 0 ≤ (chord C i).im
  let w (p : Fin m → Prop) [DecidablePred p] (f : Fin m → ℝ) i := if p i then f i else 0
  let N (i : Fin m) := ¬P i
  let a := horizontal C
  let b := vertical C
  have hdisp (p : Fin m → Prop) [DecidablePred p] (hp : p=P ∨ p=N) (J : Finset (Fin m)) :
      0 ≤ ∑ i ∈ J, w p b i ∧ (∑ i ∈ J, w p b i) ≤ 1/2 ∧
      gap (2 * ∑ i ∈ J, w p b i) ≤ 2 * ∑ i ∈ J, w p a i := by
    have hclass : (∀ i ∈ J.filter p, 0 ≤ (chord C i).im) ∨ (∀ i ∈ J.filter p, (chord C i).im ≤ 0) := by
      rcases hp with rfl | rfl
      · exact Or.inl fun _ hi => (mem_filter.mp hi).2
      · exact Or.inr fun _ hi => le_of_lt (lt_of_not_ge (mem_filter.mp hi).2)
    simpa [w,a,b,sum_filter] using subfamily_displacement C (J.filter p) hclass
  have hn (p : Fin m → Prop) [DecidablePred p] (i) : 0 ≤ w p b i := by
    dsimp [w]; split <;> simp [b,vertical]
  obtain ⟨L,lp,hp⟩ := matching_partition (w P b) (hn P)
  obtain ⟨M,rp,hr⟩ := matching_partition (w N b) (hn N)
  let score (s : Signing m) : ℕ := if admissible C s then 1 else 0
  have coords (s t : Signing m) :
      -(pairedSum C (mix P s t)).re = signedWeight (w P a) s + signedWeight (w N a) t ∧
      (pairedSum C (mix P s t)).im = signedWeight (w P b) s - signedWeight (w N b) t := by
    simp only [pairedSum,signedSum,Complex.re_sum,Complex.im_sum,Complex.mul_re,Complex.mul_im,
      Complex.intCast_re,Complex.intCast_im,zero_mul,sub_zero,add_zero,signedWeight,
      ← sum_add_distrib,← sum_sub_distrib,← sum_neg_distrib]
    constructor <;> apply sum_congr rfl <;> intro i _
    all_goals
      by_cases h : P i
      · simp [w,N,h,mix,a,b,vertical,horizontal,abs_of_nonneg (show 0 ≤ (chord C i).im from h)]
      · simp [w,N,h,mix,a,b,vertical,horizontal,abs_of_neg (lt_of_not_ge h)]
  have block (l : ↥L) (r : ↥M) :
      2 ≤ ∑ x : Bool, ∑ y : Bool, score (mix P (lp (l,x)) (rp (r,y))) := by
    obtain ⟨t,h,c,d,ht,ht',hc,hh,hb₁,ha₁⟩ :=
      class_parameters (w P a) (w P b) (fun x => lp (l,x)) (hp l).1 (hp l).2.1 (hp l).2.2 (hdisp P (Or.inl rfl))
    obtain ⟨u,k,e,f,hu,hu',he,hk,hb₂,ha₂⟩ :=
      class_parameters (w N a) (w N b) (fun y => rp (r,y)) (hr r).1 (hr r).2.1 (hr r).2.2 (hdisp N (Or.inr rfl))
    have hB : |c-e| ≤ t+u := (abs_sub c e).trans (add_le_add hc he)
    apply (two_of_four (d+f) (c-e) h k t u ht hu ht' hu' hB hh hk).trans
    apply sum_le_sum
    intro x _
    apply sum_le_sum
    intro y _
    let S := mix P (lp (l,x)) (rp (r,y))
    have had := (location C S).2.2.2
    obtain ⟨hA,hY⟩ := coords (lp (l,x)) (rp (r,y))
    change -(pairedSum C S).re = _ at hA
    change (pairedSum C S).im = _ at hY
    rw [ha₁,ha₂] at hA
    rw [hb₁,hb₂] at hY
    have hA' : blockA (d+f) h k x y = -(pairedSum C S).re := by rw [hA]; unfold blockA; ring
    have hB' : blockB (c-e) t u x y = (pairedSum C S).im := by
      rw [hY]; dsimp [blockB]; cases y <;> simp <;> ring
    change _ ≤ score S
    simp only [hA',hB',abs_neg,score,had,le_refl]
  let enc := (Equiv.prodProdProdComm ↥L ↥M Bool Bool).trans (lp.prodCongr rp)
  let totalScore (v : Signing m × Signing m) := score (mix P v.1 v.2)
  have hmatched : 2 * Fintype.card (↥L × ↥M) ≤ ∑ v, totalScore v := by
    rw [← Equiv.sum_comp enc, Fintype.sum_prod_type]
    have hsum := sum_le_sum (s := (univ : Finset (↥L × ↥M)))
      (f := fun _ => 2) (g := fun v => ∑ z : Bool × Bool, totalScore (enc (v,z)))
      (fun v _ => by simpa [Fintype.sum_prod_type, totalScore, enc, Equiv.prodProdProdComm] using block v.1 v.2)
    simpa [Nat.mul_comm] using hsum
  let size := Fintype.card (Signing m)
  have hsize : Fintype.card (↥L × ↥M) * 4 = size*size := by
    simpa only [Fintype.card_prod,Fintype.card_bool, Nat.reduceMul, size] using Fintype.card_congr enc
  have hscore : (∑ v, totalScore v) = pairedCount C * size := by
    calc
      _ = ∑ v : Signing m × Signing m, score v.1 := Equiv.sum_comp (shuffle P) (fun v => score v.1)
      _ = _ := by
        rw [Fintype.sum_prod_type]
        simp only [sum_const,card_univ,nsmul_eq_mul,← mul_sum]
        rw [Nat.mul_comm]
        congr 1
        simp [score,pairedCount]
  rw [hscore] at hmatched
  have hcancel : size ≤ 2 * pairedCount C := by
    exact Nat.le_of_mul_le_mul_right (show size*size ≤ (2*pairedCount C)*size by nlinarith)
      (show 0 < size from Fintype.card_pos)
  have he : 2^(m-1)*2 = size := by rw [← pow_succ,show m-1+1=m by omega]; exact (cube_card _).symm
  omega

end
end ReverseLittlewoodOfford
