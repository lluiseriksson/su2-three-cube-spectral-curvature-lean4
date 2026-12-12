module
public import ThreeCube.Cube

/-! The spanning-tree gauge of opus3c/q.py, including the inverse
construction of five explicit links from any hexagon. -/
@[expose] public noncomputable section
namespace ThreeCube

structure Five where
  a : G
  b : G
  c : G
  d : G
  x : G

namespace Five
variable (p : Five)

def Sf : ℝ :=
  action p.a + action p.b + action p.c + action p.d +
  action (p.x*p.c⁻¹) + action (p.a*p.d*p.x⁻¹*p.b⁻¹)

def Sh : ℝ :=
  action (p.b*p.x)⁻¹ + action (p.c*(p.a*p.d)⁻¹) +
  action (p.d*p.x⁻¹) + action ((p.b*p.c)⁻¹*p.a)

def hex : Hex := ⟨p.b*p.x, p.x, p.c, 1, p.d, p.a*p.d⟩

theorem faces : p.Sf = p.hex.Sf := by
  simp only [Hex.Sf, hex, cost_action, inv_one, mul_one, one_mul, mul_inv_cancel_right,
    mul_inv_rev, mul_inv_cancel_left, action_inv, Sf]
  rw [mul_assoc (p.a*p.d)]
  ring

theorem equators : p.Sh = p.hex.Sh := by
  have t₁ : action (p.x*p.d⁻¹) = action (p.d*p.x⁻¹) := by
    rw [← action_inv (p.x*p.d⁻¹), mul_inv_rev, inv_inv]
  have t₂ : 1 - p.hex.W.re = action ((p.b*p.c)⁻¹*p.a) := by
    rw [Hex.word_action, action_cyc ((p.b*p.c)⁻¹), ← action_inv (p.a*(p.b*p.c)⁻¹)]
    congr 1
    simp only [hex]; group
  rw [Hex.Sh, t₂, Sh, action_inv]
  simp only [hex, cost_action, inv_one, mul_one, t₁]
  ring

theorem p1 : 4*p.Sf - 2*p.Sh = p.hex.Q - p.hex.R := by
  rw [faces, equators, Hex.p1]

theorem p2 : p.Sh ≤ 2*p.Sf + 2/(3*√3)*p.Sf*√p.Sf := by
  rw [faces, equators]
  exact p.hex.p2_sharp

theorem p2_polynomial : (max (p.Sh - 2*p.Sf) 0)^2 ≤ (4/27 : ℝ)*p.Sf^3 := by
  rw [faces, equators]
  exact p.hex.p2_polynomial

theorem p2_global : p.Sh ≤ (8/3 : ℝ)*p.Sf ∧ p.Sh ≤ 2*p.Sf + 2 := by
  rw [faces, equators]
  exact p.hex.p2_global

def realize (h : Hex) : Five :=
  ⟨h.f*h.e⁻¹, h.a*h.b⁻¹, h.c*h.d⁻¹, h.e*h.d⁻¹, h.b*h.d⁻¹⟩

theorem realize_faces (h : Hex) : (realize h).Sf = h.Sf := by
  simp only [Sf, Hex.Sf, cost_action, realize]
  have t : action (h.f*h.e⁻¹) = action (h.e*h.f⁻¹) := by
    rw [← action_inv (h.f*h.e⁻¹), mul_inv_rev, inv_inv]
  have s : action (h.e*h.d⁻¹) = action (h.d*h.e⁻¹) := by
    rw [← action_inv (h.e*h.d⁻¹), mul_inv_rev, inv_inv]
  have p₁ : h.b*h.d⁻¹*(h.c*h.d⁻¹)⁻¹ = h.b*h.c⁻¹ := by group
  have p₂ : h.f*h.e⁻¹*(h.e*h.d⁻¹)*(h.b*h.d⁻¹)⁻¹*(h.a*h.b⁻¹)⁻¹ = h.f*h.a⁻¹ := by group
  rw [t,s,p₁,p₂]
  ring

theorem realize_equators (h : Hex) : (realize h).Sh = h.Sh := by
  simp only [Sh, Hex.Sh, cost_action, Hex.word_action, realize]
  have q₁ : action (h.a*h.b⁻¹*(h.b*h.d⁻¹))⁻¹ = action (h.a*h.d⁻¹) := by
    rw [action_inv]; congr 1; group
  have q₂ : h.c*h.d⁻¹*(h.f*h.e⁻¹*(h.e*h.d⁻¹))⁻¹ = h.c*h.f⁻¹ := by group
  have q₃ : action (h.e*h.d⁻¹*(h.b*h.d⁻¹)⁻¹) = action (h.b*h.e⁻¹) := by
    rw [← action_inv (h.b*h.e⁻¹)]; congr 1; group
  have q₄ : action ((h.a*h.b⁻¹*(h.c*h.d⁻¹))⁻¹*(h.f*h.e⁻¹)) =
      action (h.a*h.b⁻¹*h.c*h.d⁻¹*h.e*h.f⁻¹) := by
    rw [action_cyc, ← action_inv (h.a*h.b⁻¹*h.c*h.d⁻¹*h.e*h.f⁻¹)]
    congr 1; group
  rw [q₁,q₂,q₃,q₄]
  ring

def extremizer (u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 1) : Five := realize (family u hu hu')

theorem p3 (u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 1) :
    (extremizer u hu hu').Sf = 3*u^2 ∧ (extremizer u hu hu').Sh = 6*u^2 + 2*u^3 := by
  rw [extremizer, realize_faces, realize_equators]
  exact ThreeCube.p3 u hu hu'

end Five
end ThreeCube
