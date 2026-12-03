import ReverseLittlewoodOfford.Geometry
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace ReverseLittlewoodOfford
open Real Filter Topology

private theorem radicand_pos {x : ℝ} (hx : x ∈ Set.Ioo (-1:ℝ) 1) : 0 < 1-x^2 := by
  nlinarith [mul_pos (sub_pos.mpr hx.2) (show 0 < 1+x by linarith [hx.1])]

private theorem circle_height_deriv {x : ℝ} (hx : x ∈ Set.Ioo (-1:ℝ) 1) :
    HasDerivAt (fun t : ℝ => sqrt (1-t^2)) (-x/sqrt (1-x^2)) x := by
  have h := (((hasDerivAt_id x).pow 2).const_sub 1).sqrt (radicand_pos hx).ne'
  convert h using 1
  simp
  ring

theorem gap_deriv {x : ℝ} (hx : x ∈ Set.Ioo (-1:ℝ) 1) : deriv gap x = x/sqrt (1-x^2) := by
  simpa [gap,neg_div] using ((circle_height_deriv hx).const_sub 1).deriv

theorem gap_second_deriv {x : ℝ} (hx : x ∈ Set.Ioo (-1:ℝ) 1) :
    deriv (deriv gap) x = (1-x^2)^(-(3:ℝ)/2) := by
  have hr := radicand_pos hx
  have hs := sqrt_pos.mpr hr
  have loc : deriv gap =ᶠ[𝓝 x] fun t => t/sqrt (1-t^2) := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy using gap_deriv hy
  have hd := ((hasDerivAt_id x).div (circle_height_deriv hx) hs.ne').deriv
  simp only [id_eq] at hd
  rw [loc.deriv_eq, hd]
  have exp : -(3:ℝ)/2 = -(1/2*(3:ℕ)) := by norm_num
  rw [exp,rpow_neg hr.le,rpow_mul hr.le,← sqrt_eq_rpow,rpow_natCast]
  have sqr := sq_sqrt hr.le
  field_simp
  nlinarith

end ReverseLittlewoodOfford
