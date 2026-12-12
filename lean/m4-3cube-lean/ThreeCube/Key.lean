module
public import ThreeCube.Identities

/-! Composition of norms and the sharp product bound. -/
@[expose] public noncomputable section
namespace ThreeCube
open Quaternion
open scoped RealInnerProductSpace

/-- The two cross terms are equal by cyclicity and conjugation. -/
theorem cross (u t w l b e : ℍ) :
    ⟪u * star b * t, w * star e * l⟫ = ⟪b * star u * w, t * star l * e⟫ := by
  rw [real_inner_comm (t * star l * e), Quaternion.inner_def, Quaternion.inner_def]
  rw [mul_assoc (u * star b), re_cyc]
  simp only [star_mul, star_star, mul_assoc]

theorem composition (u t w l : ℍ) (b e : G) :
    normSq (u * star (b : ℍ) * t - w * star (e : ℍ) * l) +
    normSq ((b : ℍ) * star u * w + t * star l * (e : ℍ)) =
    (normSq u + normSq l) * (normSq t + normSq w) := by
  rw [sq_sub, normSq_add, ← Quaternion.inner_def, cross]
  simp only [map_mul, normSq_star, unit_sq]
  ring

namespace Hex
variable (h : Hex)

theorem DE_norm : normSq h.D + normSq h.E = 4 * h.N0^2 * h.N1^2 := by
  rw [D_factor, E_factor, composition, N0_sq, N1_sq]
  simp only [chord]
  rw [cost_comm h.e h.d, cost_comm h.c h.b]
  ring

theorem AB_norm : normSq h.A + normSq h.B = 4 * h.N2^2 := by
  rw [A, B, normSq_add, ← Quaternion.inner_def, sq_sub, N2_sq, v, m, chord, chord,
    cost_comm h.a h.f]
  ring

theorem split_R : h.R = ⟪h.D,h.A⟫ + ⟪h.E,h.S⟫ := by
  rw [D_dot, E_dot]
  ring

theorem product_nonneg : 0 ≤ 4 * h.N0 * h.N1 * h.N2 := by
  unfold N0 N1 N2
  positivity

/-- Two-term Cauchy–Schwarz. The last square gives the scalar step. -/
theorem pair_bound (T : ℍ) (ht : normSq T ≤ normSq h.B) :
    ⟪h.D,h.A⟫ + ⟪h.E,T⟫ ≤ 4 * h.N0 * h.N1 * h.N2 := by
  refine (add_le_add (real_inner_le_norm h.D h.A) (real_inner_le_norm h.E T)).trans ?_
  apply (sq_le_sq₀ (by positivity) h.product_nonneg).mp
  calc
    _ ≤ (normSq h.D + normSq h.E) * (normSq h.A + normSq T) := by
      simp only [normSq_eq_norm_mul_self]
      nlinarith only [sq_nonneg (‖h.D‖ * ‖T‖ - ‖h.E‖ * ‖h.A‖)]
    _ ≤ (normSq h.D + normSq h.E) * (normSq h.A + normSq h.B) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl ht) (add_nonneg normSq_nonneg normSq_nonneg)
    _ = _ := by rw [DE_norm, AB_norm]; ring

theorem good_delta (hd : h.delta ≤ 0) : h.R ≤ 4 * h.N0 * h.N1 * h.N2 := by
  rw [split_R]
  unfold delta at hd
  exact h.pair_bound h.S (by linarith)

theorem product_rot : 4 * h.rot.N0 * h.rot.N1 * h.rot.N2 = 4 * h.N0 * h.N1 * h.N2 := by
  simp only [N0, N1, N2, rot]
  rw [add_comm (cost h.d h.e), add_comm (cost h.e h.f)]
  ring

/-- The Key Lemma. If both other errors are positive, the first dot product
alone dominates R. No positivity assumption on R or on individual chords. -/
theorem key_lemma : h.R ≤ 4 * h.N0 * h.N1 * h.N2 := by
  rcases le_or_gt h.rot.delta 0 with h₁ | h₁
  · rw [← h.R_rot, ← h.product_rot]
    exact h.rot.good_delta h₁
  rcases le_or_gt h.rot.rot.delta 0 with h₂ | h₂
  · rw [← h.R_rot, ← h.product_rot, ← h.rot.R_rot, ← h.rot.product_rot]
    exact h.rot.rot.good_delta h₂
  have t := h.pair_bound 0 (by rw [map_zero]; exact normSq_nonneg)
  rw [inner_zero_right, add_zero, D_dot] at t
  linarith only [t, h₁, h₂]

end Hex
end ThreeCube
