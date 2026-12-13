import Math.ApTangent
import Mathlib.Tactic

namespace ApTangentIntersect

open ApTangent

noncomputable section

namespace Coord

variable {r R d x0 y0 : ℝ}

lemma hΩ_eq (hd : ApTangent.IntersectData r R d x0 y0) : x0^2 + y0^2 = r^2 := by
  simpa [ApTangent.onCircle0, ApTangent.normSq_def, ApTangent.A, pow_two] using hd.hΩ

lemma hΓ_eq (hd : ApTangent.IntersectData r R d x0 y0) : (x0 - d)^2 + y0^2 = R^2 := by
  simpa [ApTangent.onCircleN, ApTangent.sub, ApTangent.normSq_def, ApTangent.A, pow_two,
    sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hd.hΓ

/-- Linear relation from subtracting the two circle equations. -/
lemma lin_rel (hd : ApTangent.IntersectData r R d x0 y0) :
    -2*d*x0 + d^2 = R^2 - r^2 := by
  have hΩ := hΩ_eq (r:=r) (R:=R) (d:=d) (x0:=x0) (y0:=y0) hd
  have hΓ := hΓ_eq (r:=r) (R:=R) (d:=d) (x0:=x0) (y0:=y0) hd
  nlinarith [hΩ, hΓ]

lemma x0_eq (hd : ApTangent.IntersectData r R d x0 y0) (hd0 : d ≠ 0) :
    x0 = (r^2 - R^2 + d^2) / (2*d) := by
  have hlin := lin_rel (r:=r) (R:=R) (d:=d) (x0:=x0) (y0:=y0) hd
  have hlin' : x0 * (2*d) = r^2 - R^2 + d^2 := by
    -- from 2*d*x0 = ...
    nlinarith [hlin]
  have hd2 : (2*d) ≠ 0 := by
    exact mul_ne_zero (by norm_num) hd0
  exact (eq_div_iff hd2).2 (by
    -- show x0 * (2*d) = ...
    simpa [mul_assoc, mul_comm, mul_left_comm] using hlin')

lemma y0_sq_eq (hd : ApTangent.IntersectData r R d x0 y0) :
    y0^2 = r^2 - x0^2 := by
  have hΩ := hΩ_eq (r:=r) (R:=R) (d:=d) (x0:=x0) (y0:=y0) hd
  nlinarith [hΩ]

end Coord

end

end ApTangentIntersect
