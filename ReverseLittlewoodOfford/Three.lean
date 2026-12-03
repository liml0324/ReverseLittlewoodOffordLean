import ReverseLittlewoodOfford.Rational

namespace ReverseLittlewoodOfford

noncomputable section

private def dot (x y : Plane) := x.re*y.re+x.im*y.im

private theorem gram_zero (x y z : Plane) :
    dot x x * dot y y * dot z z + 2 * dot x y * dot x z * dot y z -
      dot x x * dot y z ^ 2 - dot y y * dot x z ^ 2 - dot z z * dot x y ^ 2 = 0 := by
  unfold dot
  ring

private theorem norm_sq_dot (x : Plane) : ‖x‖^2 = dot x x := by
  rw [norm_sq_coordinates]
  simp [dot, sq]

private theorem three_sq (x y z : Plane) (b c : Bool) :
    ‖x + (sign b : ℂ)*y + (sign c : ℂ)*z‖^2 = dot x x + dot y y + dot z z +
      2*((sign b : ℝ)*dot x y + (sign c : ℝ)*dot x z + (sign b : ℝ)*sign c*dot y z) := by
  rw [norm_sq_dot]
  cases b <;> cases c <;> simp [dot, sign] <;> ring

theorem three_success (V : UnitFamily 3) : ∃ e, e ∈ successful V := by
  classical
  let x := (V 0).val
  let y := (V 1).val
  let z := (V 2).val
  have unit (i : Fin 3) : dot (V i).val (V i).val = 1 := by rw [← norm_sq_dot, (V i).property]; norm_num
  have hx : dot x x = 1 := unit 0
  have hy : dot y y = 1 := unit 1
  have hz : dot z z = 1 := unit 2
  by_contra! h
  have pos (b c : Bool) : 0 < 1 + (sign b : ℝ)*dot x y + (sign c : ℝ)*dot x z +
      (sign b : ℝ)*sign c*dot y z := by
    have hv := h (![true,b,c] : Signing 3)
    simp [successful, signedSum, Fin.sum_univ_succ, sign] at hv
    have hlen : 1 < ‖x + (sign b : ℂ)*y + (sign c : ℂ)*z‖ := by
      simpa [x,y,z,sign,add_assoc] using hv
    have hs := three_sq x y z b c
    rw [hx,hy,hz] at hs
    nlinarith [sq_lt_sq' (by linarith [norm_nonneg (x + (sign b : ℂ)*y + (sign c : ℂ)*z)]) hlen]
  let a := dot x y
  let b := dot x z
  let c := dot y z
  let u := 1+a+b+c
  let v := 1+a-b-c
  let w := 1-a+b-c
  let t := 1-a-b+c
  have hu : 0 < u := by simpa [u,a,b,c,sign] using pos true true
  have hv : 0 < v := by simpa [v,a,b,c,sign,sub_eq_add_neg] using pos true false
  have hw : 0 < w := by simpa [w,a,b,c,sign,sub_eq_add_neg] using pos false true
  have ht : 0 < t := by simpa [t,a,b,c,sign,sub_eq_add_neg] using pos false false
  have g := gram_zero x y z
  rw [hx,hy,hz] at g
  have he : u*v*w + u*v*t + u*w*t + v*w*t = 4*(1+2*a*b*c-a^2-b^2-c^2) := by
    dsimp [u,v,w,t]; ring
  have hp : 0 < u*v*w + u*v*t + u*w*t + v*w*t := by positivity
  rw [he] at hp
  change 1*1*1 + 2*a*b*c - 1*c^2 - 1*b^2 - 1*a^2 = 0 at g
  linarith

theorem three_lower (V : UnitFamily 3) : 2 ≤ count V := by
  obtain ⟨e,he⟩ := three_success V
  have hf : flip e ∈ successful V := by
    have hn := congrArg norm (signedSum_negate (fun i => (V i).val) e)
    change ‖signedSum _ (flip e)‖ = _ at hn
    simp only [successful, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    rwa [hn, norm_neg]
  have hd : e ≠ flip e := by
    intro h
    have hh := congrFun h 0
    cases heq : e 0 <;> simp [flip, heq] at hh
  exact Finset.one_lt_card.mpr ⟨e,he,flip e,hf,hd⟩

private def equilateralPoint (i : Fin 3) : Plane :=
  if i = 0 then 1 else if i = 1 then ⟨-1/2, Real.sqrt 3 / 2⟩ else ⟨-1/2, -(Real.sqrt 3 / 2)⟩

private theorem equilateral_unit (i : Fin 3) : ‖equilateralPoint i‖ = 1 := by
  have h3 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have hs : ‖equilateralPoint i‖^2 = 1 := by
    rw [norm_sq_coordinates]
    unfold equilateralPoint
    split
    · norm_num
    · split <;> dsimp <;> nlinarith
  nlinarith [norm_nonneg (equilateralPoint i)]

def equilateralFamily : UnitFamily 3 := fun i => ⟨equilateralPoint i, equilateral_unit i⟩

theorem equilateral_norm (e : Signing 3) :
    ‖signedSum (fun i => (equilateralFamily i).val) e‖ =
      if e 0 = e 1 ∧ e 1 = e 2 then 0 else 2 := by
  have hs := norm_sq_coordinates (signedSum (fun i => (equilateralFamily i).val) e)
  have hp := norm_nonneg (signedSum (fun i => (equilateralFamily i).val) e)
  have h3 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  generalize ‖signedSum (fun i => (equilateralFamily i).val) e‖ = r at hs hp ⊢
  simp only [signedSum, Fin.sum_univ_succ, equilateralFamily, equilateralPoint] at hs
  cases h₀ : e 0 <;> cases h₁ : e 1 <;> cases h₂ : e 2 <;>
    norm_num [sign, h₀, h₁, h₂, Fin.reduceFinMk, show (2 : Fin 3) ≠ 0 by decide,
      show (2 : Fin 3) ≠ 1 by decide] at hs ⊢ <;> nlinarith

theorem equilateral_count : ∃ V : UnitFamily 3, count V = 2 := by
  refine ⟨equilateralFamily, ?_⟩
  let constants := Finset.univ.filter fun e : Signing 3 => e 0 = e 1 ∧ e 1 = e 2
  have hc : constants.card = 2 := by decide
  suffices he : successful equilateralFamily = constants by rw [count, he, hc]
  ext e
  simp only [successful, Finset.mem_filter, Finset.mem_univ, true_and, constants, equilateral_norm]
  split <;> simp_all

theorem probability_three : probability 3 = 1/4 := by
  obtain ⟨V,h⟩ := equilateral_count
  have hu := minimum_le V
  obtain ⟨U,hl⟩ := minimum_attained 3
  have hmin : minimum 3 = 2 := by have := three_lower U; omega
  norm_num [probability, hmin]

end
end ReverseLittlewoodOfford
