import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A capped cylinder (AMR-066-0071)

The angle profiles, the signed volume integrals and the pointwise scalar-curvature bound.
-/

open scoped Interval

namespace UnsolvedMath.ParametricHypersphericity

noncomputable def peak (k : ℕ) : ℝ := (2 * (k : ℝ) + 1) * Real.pi

private theorem pi_le_peak (k : ℕ) : Real.pi ≤ peak k := by
  unfold peak
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) Real.pi_nonneg]

noncomputable def angle (k : ℕ) (z : ℝ) : ℝ :=
  min (max 0 (z - 1)) (max Real.pi (2 * peak k + 1 - z))

theorem angle_lipschitz (k : ℕ) : LipschitzWith 1 (angle k) := by
  have rising : LipschitzWith 1 (fun z : ℝ => z - 1) := by
    apply LipschitzWith.mk_one
    intro x y
    simp only [Real.dist_eq]
    rw [show (x - 1) - (y - 1) = x - y by ring]
  have falling : LipschitzWith 1 (fun z : ℝ => 2 * peak k + 1 - z) := by
    apply LipschitzWith.mk_one
    intro x y
    simp only [Real.dist_eq]
    rw [show (2 * peak k + 1 - x) - (2 * peak k + 1 - y) = -(x - y) by ring, abs_neg]
  simpa only [angle, max_self] using (rising.const_max 0).min (falling.const_max Real.pi)

theorem angle_initial (k : ℕ) {z : ℝ} (hz : z ≤ 1) : angle k z = 0 := by
  unfold angle
  rw [max_eq_left (sub_nonpos.mpr hz)]
  exact min_eq_left (Real.pi_nonneg.trans (le_max_left Real.pi _))

theorem angle_rises (k : ℕ) {z : ℝ} (h₁ : 1 ≤ z) (h₂ : z ≤ 1 + peak k) :
    angle k z = z - 1 := by
  unfold angle
  rw [max_eq_right (sub_nonneg.mpr h₁)]
  exact min_eq_left (le_trans (by linarith : z - 1 ≤ 2 * peak k + 1 - z) (le_max_right _ _))

theorem angle_falls (k : ℕ) {z : ℝ} (h₁ : 1 + peak k ≤ z)
    (h₂ : z ≤ 2 * peak k + 1 - Real.pi) : angle k z = 2 * peak k + 1 - z := by
  unfold angle
  have hpeak := pi_le_peak k
  rw [max_eq_right (by linarith [Real.pi_nonneg] : 0 ≤ z - 1)]
  rw [max_eq_right (by linarith : Real.pi ≤ 2 * peak k + 1 - z)]
  exact min_eq_right (by linarith)

theorem angle_final (k : ℕ) {z : ℝ} (hz : 2 * peak k + 1 - Real.pi ≤ z) :
    angle k z = Real.pi := by
  unfold angle
  have hpeak := pi_le_peak k
  rw [max_eq_left (by linarith : 2 * peak k + 1 - z ≤ Real.pi)]
  exact min_eq_right (le_trans (by linarith : Real.pi ≤ z - 1) (le_max_right _ _))

theorem angle_interpolation_lipschitz (k : ℕ) {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) :
    LipschitzWith 1 (fun z => (1 - s) * angle 0 z + s * angle k z) := by
  apply LipschitzWith.mk_one
  intro x y
  have hzero : |angle 0 x - angle 0 y| ≤ |x - y| := by
    simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using (angle_lipschitz 0).dist_le_mul x y
  have hk : |angle k x - angle k y| ≤ |x - y| := by
    simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using (angle_lipschitz k).dist_le_mul x y
  simp only [Real.dist_eq]
  rw [show ((1 - s) * angle 0 x + s * angle k x) - ((1 - s) * angle 0 y + s * angle k y) =
    (1 - s) * (angle 0 x - angle 0 y) + s * (angle k x - angle k y) by ring]
  calc
    _ ≤ |(1 - s) * (angle 0 x - angle 0 y)| + |s * (angle k x - angle k y)| := abs_add _ _
    _ = (1 - s) * |angle 0 x - angle 0 y| + s * |angle k x - angle k y| := by
      rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hs'), abs_of_nonneg hs]
    _ ≤ (1 - s) * |x - y| + s * |x - y| :=
      add_le_add (mul_le_mul_of_nonneg_left hzero (sub_nonneg.mpr hs'))
        (mul_le_mul_of_nonneg_left hk hs)
    _ = |x - y| := by ring

private theorem sin_peak (k : ℕ) : Real.sin (peak k) = 0 := by
  unfold peak
  exact_mod_cast (Real.sin_nat_mul_pi (2 * k + 1))

/-- The signed volume swept on the increasing part of the angle profile. -/
theorem rising_volume (k : ℕ) :
    4 * Real.pi * (∫ x in (0 : ℝ)..peak k, Real.sin x ^ 2) =
      (2 * (k : ℝ) + 1) * (2 * Real.pi ^ 2) := by
  rw [integral_sin_sq, sin_peak]
  simp only [Real.sin_zero, zero_mul, sub_zero, zero_add, peak]
  ring

/-- The signed volume swept by the increasing and decreasing parts together. -/
theorem full_volume (k : ℕ) :
    4 * Real.pi * ((∫ x in (0 : ℝ)..peak k, Real.sin x ^ 2) +
        (∫ x in peak k..Real.pi, Real.sin x ^ 2)) = 2 * Real.pi ^ 2 := by
  rw [integral_sin_sq, integral_sin_sq, sin_peak]
  simp only [Real.sin_zero, Real.sin_pi, zero_mul, sub_zero, zero_add]
  ring

/-- The pointwise scalar-curvature bound after substituting the derivatives of `sin h`
into the warped product formula, with `v = h'` and `w = h''`. -/
theorem warped_scalar_bound {h v w : ℝ}
    (hh : 0 < h) (hh' : h ≤ Real.pi / 2) (hv : 0 ≤ v) (hv' : v ≤ 1) (hw : w ≤ 0) :
    2 * (1 - (Real.cos h * v)^2) / (Real.sin h)^2
      - 4 * (Real.cos h * w - Real.sin h * v^2) / Real.sin h ≥ 2 := by
  have hs : 0 < Real.sin h := Real.sin_pos_of_pos_of_lt_pi hh (by linarith [Real.pi_pos])
  have hc : 0 ≤ Real.cos h := Real.cos_nonneg_of_neg_pi_div_two_le_of_le
    (by linarith [Real.pi_pos]) hh'
  have hvSq : 0 ≤ 1 - v^2 := by nlinarith [mul_nonneg hv (sub_nonneg.mpr hv')]
  have hTangential : Real.sin h ^ 2 ≤ 1 - (Real.cos h * v)^2 := by
    nlinarith [Real.sin_sq_add_cos_sq h, mul_nonneg (sq_nonneg (Real.cos h)) hvSq]
  have hRadial : Real.cos h * w - Real.sin h * v^2 ≤ 0 :=
    sub_nonpos.mpr ((mul_nonpos_of_nonneg_of_nonpos hc hw).trans
      (mul_nonneg hs.le (sq_nonneg v)))
  have hTangentialQuotient : 2 ≤ 2 * (1 - (Real.cos h * v)^2) / (Real.sin h)^2 :=
    (le_div_iff₀ (sq_pos_of_pos hs)).2 (by linarith)
  have hRadialQuotient : 4 * (Real.cos h * w - Real.sin h * v^2) / Real.sin h ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) hs.le
  linarith

end UnsolvedMath.ParametricHypersphericity
