module
public import ThreeCube.Key

/-! AM–GM, the sharp envelope and its global consequences. -/
@[expose] public noncomputable section
namespace ThreeCube
open Quaternion
open scoped RealInnerProductSpace

theorem amgm3 (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    27 * x * y * z ≤ (x+y+z)^3 := by
  have e : 4 * ((x+y+z)^3 - 27*x*y*z) =
      (4*(x+y)+z)*(x+y-2*z)^2 + 27*z*(x-y)^2 := by ring
  have h : 0 ≤ (4*(x+y)+z)*(x+y-2*z)^2 + 27*z*(x-y)^2 := by positivity
  linarith only [e,h]

/-- The nonnegative-root form of the envelope. -/
def curve (s : ℝ) : ℝ := 2*s + 2*(√(s/3))^3

theorem curve_formula (s : ℝ) (hs : 0 ≤ s) :
    curve s = 2*s + 2/(3*√3) * s * √s := by
  have e : (√(s/3))^3 = s/3 * (√s / √3) := by
    rw [pow_succ, Real.sq_sqrt (by positivity), Real.sqrt_div hs]
  rw [curve, e]
  ring

theorem curve_param (u : ℝ) (hu : 0 ≤ u) :
    curve (3*u^2) = 6*u^2 + 2*u^3 := by
  rw [curve, show 3*u^2/3 = u^2 by ring, Real.sqrt_sq hu]
  ring

theorem bound_polynomial {s t : ℝ} (hs : 0 ≤ s) (h : t ≤ curve s) :
    (max (t - 2*s) 0)^2 ≤ (4/27 : ℝ) * s^3 := by
  unfold curve at h
  have hm : max (t - 2*s) 0 ≤ 2*(√(s/3))^3 :=
    max_le (by linarith) (by positivity)
  have he : (2*(√(s/3))^3)^2 = (4/27 : ℝ) * s^3 := by
    rw [mul_pow, ← pow_mul, Nat.mul_comm 3 2, pow_mul, Real.sq_sqrt (by positivity)]
    ring
  rw [← he]
  exact (sq_le_sq₀ (le_max_right ..) (by positivity)).mpr hm

theorem global_bounds {s t : ℝ} (hs : 0 ≤ s) (h : t ≤ curve s) (cap : t ≤ 8) :
    t ≤ (8/3 : ℝ)*s ∧ t ≤ 2*s + 2 := by
  rcases le_total s 3 with h₁ | h₁
  · have hs' : (√(s/3))^2 = s/3 := Real.sq_sqrt (by positivity)
    have h₀ : √(s/3) ≤ 1 := (sq_le_sq₀ (by positivity) (by norm_num)).mp (by linarith)
    have h₂ : (√(s/3))^3 ≤ s/3 := by
      rw [pow_succ, hs']
      exact mul_le_of_le_one_right (by positivity) h₀
    unfold curve at h
    constructor <;> linarith
  · constructor <;> linarith

theorem re_lower (x : ℍ) (hx : normSq x = 1) : -1 ≤ x.re := by
  have t : (0 : ℝ) ≤ normSq (x+1) := normSq_nonneg
  rw [normSq_add, hx, map_one, star_one, mul_one] at t
  linarith

theorem cost_upper (x y : G) : cost x y ≤ 2 := by
  have t := re_lower ((x : ℍ) * star (y : ℍ)) (by rw [map_mul, normSq_star, unit_sq, unit_sq, one_mul])
  rw [cost, Quaternion.inner_def]
  linarith

namespace Hex
variable (h : Hex)

theorem Sh_cap : h.Sh ≤ 8 := by
  unfold Sh
  linarith only [cost_upper h.a h.d, cost_upper h.b h.e, cost_upper h.c h.f, re_lower h.W h.W_unit]

theorem product_amgm : h.N0 * h.N1 * h.N2 ≤ (√(h.Sf/3))^3 := by
  have hs := h.Sf_nonneg
  have hn : 0 ≤ h.N0 * h.N1 * h.N2 := by unfold N0 N1 N2; positivity
  apply (sq_le_sq₀ hn (by positivity)).mp
  rw [← pow_mul, Nat.mul_comm 3 2, pow_mul, Real.sq_sqrt (by positivity), face_sum]
  linarith only [amgm3 _ _ _ (sq_nonneg h.N0) (sq_nonneg h.N1) (sq_nonneg h.N2)]

theorem p2 : h.Sh ≤ curve h.Sf := by
  unfold curve
  linarith only [h.p1, h.Q_nonneg, h.key_lemma, h.product_amgm]

theorem p2_sharp : h.Sh ≤ 2*h.Sf + 2/(3*√3) * h.Sf * √h.Sf := by
  rw [← curve_formula _ h.Sf_nonneg]
  exact h.p2

theorem p2_polynomial : (max (h.Sh - 2*h.Sf) 0)^2 ≤ (4/27 : ℝ)*h.Sf^3 :=
  bound_polynomial h.Sf_nonneg h.p2

theorem p2_global : h.Sh ≤ (8/3 : ℝ)*h.Sf ∧ h.Sh ≤ 2*h.Sf + 2 :=
  global_bounds h.Sf_nonneg h.p2 h.Sh_cap

end Hex
end ThreeCube
