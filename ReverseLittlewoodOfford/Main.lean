import ReverseLittlewoodOfford.Attainment
import ReverseLittlewoodOfford.Lower
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace ReverseLittlewoodOfford
open Filter Topology
noncomputable section

theorem exact_minimum {m : ℕ} (hm : 2 ≤ m) : minimum (2*m+1) = 2^(m-1) := by
  obtain ⟨V,_,_,_,hV⟩ := rational_upper_bound hm
  obtain ⟨U,hU⟩ := minimum_attained (2*m+1)
  exact le_antisymm ((minimum_le V).trans_eq hV) (hU ▸ universal_lower (by omega) U)

theorem exact_probability {m : ℕ} (hm : 2 ≤ m) : probability (2*m+1) = 1/(2:ℝ)^(m+2) := by
  rw [probability,exact_minimum hm,show 2*m+1 = (m-1)+(m+2) by omega, pow_add]
  push_cast
  field_simp

theorem probability_exponent (m : ℕ) :
    1/(2:ℝ)^(m+2) = (2:ℝ)^(-(((2*m+1 : ℕ):ℝ)+3)/2) := by
  have h : -(((2*m+1 : ℕ):ℝ)+3)/2 = -((m+2 : ℕ):ℝ) := by push_cast; ring
  rw [h,Real.rpow_neg (by norm_num),Real.rpow_natCast,one_div]

theorem main_theorem {m : ℕ} (hm : 2 ≤ m) :
    minimum (2*m+1) = 2^(m-1) ∧ probability (2*m+1) = 1/(2:ℝ)^(m+2) ∧
    probability (2*m+1) = (2:ℝ)^(-(((2*m+1 : ℕ):ℝ)+3)/2) ∧
    ∃ V : UnitFamily (2*m+1), (∀ i, RationalPoint (V i).val) ∧ boundaryFree V ∧
      distinctDirections V ∧ count V = minimum (2*m+1) := by
  obtain ⟨V,hr,hb,hd,hc⟩ := rational_upper_bound hm
  exact ⟨exact_minimum hm, exact_probability hm, (exact_probability hm).trans (probability_exponent m),
    V,hr,hb,hd,hc.trans (exact_minimum hm).symm⟩

theorem odd_root_limit :
    Tendsto (fun m : ℕ => probability (2*m+1) ^ (1/((2*m+1 : ℕ):ℝ))) atTop
      (𝓝 (1/Real.sqrt 2)) := by
  have oddTop : Tendsto (fun m : ℕ => 2*m+1) atTop atTop :=
    tendsto_atTop.mpr fun b => (eventually_ge_atTop b).mono fun k hk => by omega
  have small : Tendsto (fun m : ℕ => 1/((2*m+1 : ℕ):ℝ)) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)).comp oddTop
  have he : Tendsto (fun m : ℕ => -(1/2:ℝ) - (3/2)*(1/((2*m+1 : ℕ):ℝ))) atTop (𝓝 (-(1/2:ℝ))) := by
    simpa using (tendsto_const_nhds (x := -(1/2:ℝ))).sub (small.const_mul (3/2))
  have h := (Real.continuous_const_rpow (a := (2:ℝ)) (by norm_num)).continuousAt.tendsto.comp he
  rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), ← Real.sqrt_eq_rpow, ← one_div] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 2] with m hm
  rw [(main_theorem hm).2.2.1, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
  apply congrArg (fun t : ℝ => (2:ℝ)^t)
  push_cast
  field_simp
  ring

theorem odd_minimum {n : ℕ} (ho : Odd n) (hn : 5 ≤ n) :
    minimum n = 2^((n-3)/2) ∧ probability n = (2:ℝ)^(-((n:ℝ)+3)/2) ∧
    ∃ V : UnitFamily n, (∀ i, RationalPoint (V i).val) ∧ boundaryFree V ∧
      distinctDirections V ∧ count V = minimum n := by
  obtain ⟨m,rfl⟩ := ho
  obtain ⟨h,_,hp,hv⟩ := main_theorem (m := m) (by omega)
  exact ⟨by rwa [show (2*m+1-3)/2=m-1 by omega], hp, hv⟩

theorem odd_probability_limit :
    Tendsto (fun n : ℕ => probability n ^ (1/(n:ℝ))) (atTop ⊓ 𝓟 {n | Odd n})
      (𝓝 (1/Real.sqrt 2)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨M,hM⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp odd_root_limit ε hε)
  rw [eventually_inf_principal]
  filter_upwards [eventually_ge_atTop (2*M+1)] with n hn ho
  obtain ⟨m,rfl⟩ := ho
  exact hM m (by omega)

end
end ReverseLittlewoodOfford
