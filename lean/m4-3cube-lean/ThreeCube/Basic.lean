module
public import Mathlib.Analysis.Quaternion
public import Mathlib.Algebra.Star.Unitary
public import Mathlib.Tactic.Group
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Tactic.Positivity

/-! Real unit quaternions, the hexagon gauge and the linear identity. -/
@[expose] public noncomputable section
namespace ThreeCube
open Quaternion
open scoped RealInnerProductSpace

/-- SU(2) in its unit quaternion model. -/
abbrev G := ↥(unitary ℍ)

theorem unit_sq (x : G) : normSq (x : ℍ) = 1 := by
  rw [normSq_def, x.property.2, re_one]

def mkUnit (x : ℍ) (h : normSq x = 1) : G :=
  ⟨x, by simp only [Unitary.mem_iff, Quaternion.star_mul_self, self_mul_star, h,
    Quaternion.coe_one, and_self]⟩

theorem re_cyc (p q : ℍ) : (p * q).re = (q * p).re := by
  simp only [Quaternion.re_mul]
  ring

theorem sq_sub (p q : ℍ) :
    normSq (p - q) = normSq p + normSq q - 2 * ⟪p,q⟫ := by
  rw [sub_eq_add_neg, normSq_add, normSq_neg, star_neg, mul_neg, re_neg,
    Quaternion.inner_def]
  ring

def tri (a b c : G) : ℍ := (a : ℍ) * star (b : ℍ) * c

theorem tri_unit (x y z : G) : normSq (tri x y z) = 1 := by
  simp only [tri, map_mul, normSq_star, unit_sq, one_mul]

theorem tri_expand (x y z : G) :
    tri x y z = (x : ℍ) - y + z + ((x : ℍ) - (y : ℍ)) * star (y : ℍ) * ((z : ℍ) - y) := by
  unfold tri
  have hy := y.property
  simp only [sub_mul, mul_sub, hy.2, one_mul, mul_assoc, hy.1, mul_one]
  abel

/-- A face or straight equator cost. -/
def cost (x y : G) : ℝ := 1 - ⟪(x : ℍ), (y : ℍ)⟫

theorem chord (x y : G) : normSq ((x : ℍ) - (y : ℍ)) = 2 * cost x y := by
  rw [sq_sub, unit_sq, unit_sq, cost]
  ring

theorem cost_nonneg (x y : G) : 0 ≤ cost x y := by
  have h : (0 : ℝ) ≤ normSq ((x : ℍ) - (y : ℍ)) := normSq_nonneg
  rw [chord] at h
  linarith

theorem cost_comm (x y : G) : cost x y = cost y x := by
  unfold cost
  rw [real_inner_comm]

set_option maxHeartbeats 1000000 in
/-- Identity ★, with no unit or dimension assumption. -/
theorem p1_star {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (a b c d e f : V) :
    2 * (‖a-b‖^2 + ‖b-c‖^2 + ‖c-d‖^2 + ‖d-e‖^2 + ‖e-f‖^2 + ‖f-a‖^2) -
      (‖a-d‖^2 + ‖b-e‖^2 + ‖c-f‖^2) =
    ‖a-b+c-d+e-f‖^2 + (‖a+d-(b+e)‖^2 + ‖b+e-(c+f)‖^2 + ‖c+f-(a+d)‖^2) := by
  simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_sub_left,
    inner_sub_right, real_inner_comm]
  ring

/-- Read the six links in order around 1,3,2,6,4,5, inverting every second link. -/
structure Hex where
  a : G
  b : G
  c : G
  d : G
  e : G
  f : G

namespace Hex
variable (h : Hex)

def rot : Hex := ⟨h.c,h.d,h.e,h.f,h.a,h.b⟩
theorem rot_three : h.rot.rot.rot = h := rfl

def W : ℍ := (h.a : ℍ) * star (h.b : ℍ) * h.c * star (h.d : ℍ) * h.e * star (h.f : ℍ)
def z : ℍ := (h.a : ℍ) - h.b + h.c - h.d + h.e - h.f
def Q : ℝ :=
  normSq ((h.a : ℍ) + (h.d : ℍ) - ((h.b : ℍ) + (h.e : ℍ))) +
  normSq ((h.b : ℍ) + (h.e : ℍ) - ((h.c : ℍ) + (h.f : ℍ))) +
  normSq ((h.c : ℍ) + (h.f : ℍ) - ((h.a : ℍ) + (h.d : ℍ)))
def R : ℝ := 2 - 2 * h.W.re - normSq h.z
def Sf : ℝ :=
  cost h.a h.b + cost h.b h.c + cost h.c h.d +
  cost h.d h.e + cost h.e h.f + cost h.f h.a
def Sh : ℝ := cost h.a h.d + cost h.b h.e + cost h.c h.f + (1 - h.W.re)
def N0 : ℝ := √(cost h.a h.b + cost h.d h.e)
def N1 : ℝ := √(cost h.b h.c + cost h.e h.f)
def N2 : ℝ := √(cost h.c h.d + cost h.f h.a)

theorem W_split : h.W.re = ⟪tri h.a h.b h.c, tri h.f h.e h.d⟫ := by
  simp only [W, Quaternion.inner_def, tri, star_mul, star_star, mul_assoc]

theorem W_unit : normSq h.W = 1 := by
  simp only [W, map_mul, normSq_star, unit_sq, one_mul]

theorem W_rot : h.rot.W.re = h.W.re := by
  change ((h.c : ℍ) * star (h.d : ℍ) * h.e * star (h.f : ℍ) * h.a * star (h.b : ℍ)).re = _
  unfold W
  rw [mul_assoc _ (h.a : ℍ), re_cyc]
  simp only [mul_assoc]

theorem R_rot : h.rot.R = h.R := by
  have hz : h.rot.z = h.z := by simp only [rot, z]; abel
  rw [R, W_rot, hz, R]

theorem Q_nonneg : 0 ≤ h.Q :=
  add_nonneg (add_nonneg normSq_nonneg normSq_nonneg) normSq_nonneg

theorem N0_sq : h.N0^2 = cost h.a h.b + cost h.d h.e :=
  Real.sq_sqrt (add_nonneg (cost_nonneg ..) (cost_nonneg ..))
theorem N1_sq : h.N1^2 = cost h.b h.c + cost h.e h.f :=
  Real.sq_sqrt (add_nonneg (cost_nonneg ..) (cost_nonneg ..))
theorem N2_sq : h.N2^2 = cost h.c h.d + cost h.f h.a :=
  Real.sq_sqrt (add_nonneg (cost_nonneg ..) (cost_nonneg ..))

theorem face_sum : h.Sf = h.N0^2 + h.N1^2 + h.N2^2 := by
  rw [Sf, N0_sq, N1_sq, N2_sq]
  ring

theorem Sf_nonneg : 0 ≤ h.Sf := by
  rw [face_sum]
  positivity

theorem p1 : 4 * h.Sf - 2 * h.Sh = h.Q - h.R := by
  have t := p1_star (h.a : ℍ) h.b h.c h.d h.e h.f
  simp only [← real_inner_self_eq_norm_sq, Quaternion.inner_self, chord] at t
  unfold Sf Sh R Q z
  linarith only [t]

end Hex
end ThreeCube
