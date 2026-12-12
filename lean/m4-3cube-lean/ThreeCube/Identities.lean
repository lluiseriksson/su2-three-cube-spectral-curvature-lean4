module
public import ThreeCube.Basic

/-! A pair of bilinear quaternion expressions and the three cyclic error terms. -/
@[expose] public noncomputable section
namespace ThreeCube
open Quaternion
open scoped RealInnerProductSpace

theorem unit_inner (p : G) : ⟪(p : ℍ), (p : ℍ)⟫ = 1 := unit_sq p
theorem tri_inner (a b c : G) : ⟪tri a b c, tri a b c⟫ = 1 := tri_unit a b c

theorem strip_right (a b : ℍ) (x : G) :
    ⟪a * (x : ℍ), b * (x : ℍ)⟫ = ⟪a,b⟫ := by
  simp only [Quaternion.inner_def, star_mul, mul_assoc]
  rw [← mul_assoc (x : ℍ), x.property.2, one_mul]

theorem strip_left (x : G) (a b : ℍ) :
    ⟪(x : ℍ) * a, (x : ℍ) * b⟫ = ⟪a,b⟫ := by
  rw [Quaternion.inner_def, star_mul, mul_assoc, re_cyc]
  simp only [mul_assoc, x.property.1, mul_one, Quaternion.inner_def]

theorem tri_first (x y z : G) : ⟪tri x y z, (x : ℍ)⟫ = ⟪(z : ℍ), (y : ℍ)⟫ := by
  rw [tri, mul_assoc, Quaternion.inner_def, mul_assoc, re_cyc, mul_assoc, x.property.1,
    mul_one, re_cyc, Quaternion.inner_def]

theorem tri_last (x y z : G) : ⟪tri x y z, (z : ℍ)⟫ = ⟪(x : ℍ), (y : ℍ)⟫ := by
  rw [tri, Quaternion.inner_def, mul_assoc, z.property.2, mul_one, Quaternion.inner_def]

theorem tri_rev (a b c d : G) : ⟪tri a b c, (d : ℍ)⟫ = ⟪tri d c b, (a : ℍ)⟫ := by
  rw [real_inner_comm]
  simp only [tri, Quaternion.inner_def, star_mul, star_star, mul_assoc]

theorem tri_turn (a b c d : G) : ⟪tri a b c, (d : ℍ)⟫ = ⟪tri c d a, (b : ℍ)⟫ := by
  simp only [tri, Quaternion.inner_def]
  rw [mul_assoc _ (c : ℍ), mul_assoc _ (a : ℍ) (star (b : ℍ)), re_cyc]

theorem tri_strip_end (a b c d e : G) :
    ⟪tri a b e, tri c d e⟫ = ⟪tri d c a, (b : ℍ)⟫ := by
  unfold tri
  rw [strip_right, Quaternion.inner_def, star_mul, star_star, re_cyc]
  simp only [Quaternion.inner_def, mul_assoc]

theorem tri_strip_start (a b c d e : G) :
    ⟪tri e a b, tri e c d⟫ = ⟪tri b d c, (a : ℍ)⟫ := by
  unfold tri
  rw [mul_assoc, mul_assoc (e : ℍ), strip_left, Quaternion.inner_def, star_mul, star_star,
    mul_assoc, re_cyc]
  simp only [Quaternion.inner_def, mul_assoc]

namespace Hex
variable (h : Hex)

/-- The two chords of the third pair of opposite faces. -/
def v : ℍ := (h.c : ℍ) - h.d
def m : ℍ := (h.a : ℍ) - h.f
def A : ℍ := h.v + h.m
def B : ℍ := h.v - h.m

def D : ℍ := tri h.a h.b h.c - tri h.f h.e h.d - h.z
def S : ℍ := tri h.c h.d h.e - h.e + (tri h.b h.a h.f - h.b)
def E : ℍ := tri h.b h.a h.e - tri h.b h.a h.f - h.e + h.f +
    ((h.c : ℍ) - tri h.c h.d h.e - h.b + tri h.b h.d h.e)
def delta : ℝ := (normSq h.S - normSq h.B) / 2

theorem D_factor :
    h.D = ((h.a : ℍ) - h.b) * star (h.b : ℍ) * ((h.c : ℍ) - h.b) -
          ((h.e : ℍ) - h.f) * star (h.e : ℍ) * ((h.e : ℍ) - h.d) := by
  rw [D, tri_expand, tri_expand, z]
  noncomm_ring

theorem E_factor :
    h.E = (h.b : ℍ) * star ((h.a : ℍ) - h.b) * ((h.e : ℍ) - h.f) +
          ((h.c : ℍ) - h.b) * star ((h.e : ℍ) - h.d) * h.e := by
  simp only [E, tri, star_sub, mul_sub, sub_mul, h.b.property.2, one_mul]
  simp only [mul_assoc, h.e.property.1, mul_one]
  abel

theorem R_cubic : h.R = 2 * ⟪h.z, h.D⟫ + normSq h.D := by
  have heq : h.z + h.D = tri h.a h.b h.c - tri h.f h.e h.d := by unfold D; abel
  have he := congrArg (normSq : ℍ → ℝ) heq
  rw [normSq_add, sq_sub, tri_unit, tri_unit, ← W_split, ← Quaternion.inner_def] at he
  unfold R
  linarith

theorem W_other : ⟪tri h.c h.d h.e, tri h.b h.a h.f⟫ = h.W.re :=
  h.rot.W_split.symm.trans h.W_rot

theorem delta_expand :
    h.delta = h.W.re - ⟪tri h.c h.d h.e, (h.b : ℍ)⟫ -
      ⟪tri h.b h.a h.f, (h.e : ℍ)⟫ + ⟪(h.b : ℍ), (h.e : ℍ)⟫ + ⟪h.v,h.m⟫ := by
  have h₁ : normSq (tri h.c h.d h.e - (h.e : ℍ)) = normSq h.v := by
    rw [v, sq_sub, tri_unit, tri_last, sq_sub, unit_sq, unit_sq, unit_sq]
  have h₂ : normSq (tri h.b h.a h.f - (h.b : ℍ)) = normSq h.m := by
    rw [m, sq_sub, tri_unit, tri_first, sq_sub, unit_sq, unit_sq, unit_sq, real_inner_comm]
  rw [delta, S, B, normSq_add, ← Quaternion.inner_def, h₁, h₂, sq_sub]
  simp only [inner_sub_left, inner_sub_right, W_other]
  simp only [real_inner_comm]
  ring

set_option maxHeartbeats 800000 in
theorem D_dot : ⟪h.D,h.A⟫ = h.R + h.rot.delta + h.rot.rot.delta := by
  rw [D, A, R, delta_expand, delta_expand, W_rot, W_rot, W_rot]
  simp only [z, v, m, rot, ← Quaternion.inner_self, inner_add_left, inner_add_right,
    inner_sub_left, inner_sub_right, tri_first, tri_last, unit_inner,
    tri_rev h.a h.b h.c h.d, tri_rev h.f h.e h.d h.a, tri_turn h.a h.d h.e h.f]
  simp only [real_inner_comm]
  ring

set_option maxHeartbeats 800000 in
theorem E_dot : ⟪h.E,h.S⟫ = -h.rot.delta - h.rot.rot.delta := by
  rw [E, S, delta_expand, delta_expand, W_rot, W_rot, W_rot]
  simp only [v, m, rot, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
    tri_inner, unit_inner, tri_strip_end, tri_strip_start, tri_first, tri_last,
    real_inner_comm (tri _ _ _) ((↑(_ : G)) : ℍ)]
  rw [← W_other, tri_rev h.c h.d h.e h.f, tri_rev h.b h.a h.f h.c, tri_turn h.c h.f h.a h.b]
  simp only [real_inner_comm]
  ring

end Hex
end ThreeCube
