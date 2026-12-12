module
public import ThreeCube.Family

/-! The twelve directed edges and the ten loops in opus3c/geom.py.
The six paths from 0 to 7 give a direct, gauge-independent reduction. -/
@[expose] public noncomputable section
namespace ThreeCube
open Quaternion

def action (x : G) : ℝ := 1 - (x : ℍ).re

theorem action_inv (x : G) : action x⁻¹ = action x :=
  congrArg (fun r : ℝ => 1 - r) (Quaternion.re_star (x : ℍ))

theorem action_cyc (x y : G) : action (x*y) = action (y*x) :=
  congrArg (fun r : ℝ => 1 - r) (re_cyc (x : ℍ) (y : ℍ))

theorem action_conj (x y : G) : action (x*y*x⁻¹) = action y := by
  rw [action_cyc, inv_mul_cancel_left]

theorem cost_action (x y : G) : cost x y = action (x*y⁻¹) := rfl

theorem Hex.word_action (h : Hex) :
    1 - h.W.re = action (h.a*h.b⁻¹*h.c*h.d⁻¹*h.e*h.f⁻¹) := rfl

/-- Uij is the link from i to j. Vertices are numbered 4X+2Y+Z. -/
structure Cube where
  U01 : G
  U02 : G
  U04 : G
  U13 : G
  U15 : G
  U23 : G
  U26 : G
  U45 : G
  U46 : G
  U37 : G
  U57 : G
  U67 : G

namespace Cube
variable (U : Cube)

def Sf : ℝ :=
  action (U.U02*U.U26*U.U46⁻¹*U.U04⁻¹) +
  action (U.U15*U.U57*U.U37⁻¹*U.U13⁻¹) +
  action (U.U04*U.U45*U.U15⁻¹*U.U01⁻¹) +
  action (U.U23*U.U37*U.U67⁻¹*U.U26⁻¹) +
  action (U.U01*U.U13*U.U23⁻¹*U.U02⁻¹) +
  action (U.U46*U.U67*U.U57⁻¹*U.U45⁻¹)

def Sh : ℝ :=
  action (U.U04*U.U46*U.U67*U.U37⁻¹*U.U13⁻¹*U.U01⁻¹) +
  action (U.U02*U.U26*U.U67*U.U57⁻¹*U.U15⁻¹*U.U01⁻¹) +
  action (U.U04*U.U45*U.U57*U.U37⁻¹*U.U23⁻¹*U.U02⁻¹) +
  action (U.U46*U.U26⁻¹*U.U23*U.U13⁻¹*U.U15*U.U45⁻¹)

/-- Products on the six shortest paths from the first pole to the second. -/
def hex : Hex :=
  ⟨U.U01*U.U13*U.U37, U.U02*U.U23*U.U37, U.U02*U.U26*U.U67,
   U.U04*U.U46*U.U67, U.U04*U.U45*U.U57, U.U01*U.U15*U.U57⟩

theorem faces : U.Sf = U.hex.Sf := by
  have t₁ : cost U.hex.a U.hex.b = action (U.U01*U.U13*U.U23⁻¹*U.U02⁻¹) := by
    rw [cost_action]; congr 1; simp only [hex]; group
  have t₂ : cost U.hex.b U.hex.c = action (U.U23*U.U37*U.U67⁻¹*U.U26⁻¹) := by
    rw [cost_action, ← action_conj U.U02 (U.U23*_ * _ * _)]; congr 1; simp only [hex]; group
  have t₃ : cost U.hex.c U.hex.d = action (U.U02*U.U26*U.U46⁻¹*U.U04⁻¹) := by
    rw [cost_action]; congr 1; simp only [hex]; group
  have t₄ : cost U.hex.d U.hex.e = action (U.U46*U.U67*U.U57⁻¹*U.U45⁻¹) := by
    rw [cost_action, ← action_conj U.U04 (U.U46*_ * _ * _)]; congr 1; simp only [hex]; group
  have t₅ : cost U.hex.e U.hex.f = action (U.U04*U.U45*U.U15⁻¹*U.U01⁻¹) := by
    rw [cost_action]; congr 1; simp only [hex]; group
  have t₆ : cost U.hex.f U.hex.a = action (U.U15*U.U57*U.U37⁻¹*U.U13⁻¹) := by
    rw [cost_action, ← action_conj U.U01 (U.U15*_ * _ * _)]; congr 1; simp only [hex]; group
  rw [Hex.Sf, t₁,t₂,t₃,t₄,t₅,t₆, Sf]
  ring

theorem equators : U.Sh = U.hex.Sh := by
  have t₁ : cost U.hex.a U.hex.d = action (U.U04*U.U46*U.U67*U.U37⁻¹*U.U13⁻¹*U.U01⁻¹) := by
    rw [cost_comm, cost_action]; congr 1; simp only [hex]; group
  have t₂ : cost U.hex.b U.hex.e = action (U.U04*U.U45*U.U57*U.U37⁻¹*U.U23⁻¹*U.U02⁻¹) := by
    rw [cost_comm, cost_action]; congr 1; simp only [hex]; group
  have t₃ : cost U.hex.c U.hex.f = action (U.U02*U.U26*U.U67*U.U57⁻¹*U.U15⁻¹*U.U01⁻¹) := by
    rw [cost_action]; congr 1; simp only [hex]; group
  have t₄ : 1 - U.hex.W.re = action (U.U46*U.U26⁻¹*U.U23*U.U13⁻¹*U.U15*U.U45⁻¹) := by
    rw [Hex.word_action, ← action_inv, ← action_conj (U.U01*U.U15*U.U45⁻¹) (U.U46*_ * _ * _ * _ * _)]
    congr 1
    simp only [hex]
    group
  rw [Hex.Sh, t₁,t₂,t₃,t₄, Sh]
  ring

theorem p1 : 4*U.Sf - 2*U.Sh = U.hex.Q - U.hex.R := by
  rw [faces, equators, Hex.p1]

theorem p2 : U.Sh ≤ 2*U.Sf + 2/(3*√3) * U.Sf * √U.Sf := by
  rw [faces, equators]
  exact U.hex.p2_sharp

theorem p2_polynomial : (max (U.Sh - 2*U.Sf) 0)^2 ≤ (4/27 : ℝ)*U.Sf^3 := by
  rw [faces, equators]
  exact U.hex.p2_polynomial

theorem p2_global : U.Sh ≤ (8/3 : ℝ)*U.Sf ∧ U.Sh ≤ 2*U.Sf + 2 := by
  rw [faces, equators]
  exact U.hex.p2_global

/-- The two three-edge stars have identity links. -/
def realize (h : Hex) : Cube := ⟨1,1,1,h.a,h.f,h.b,h.c,h.e,h.d,1,1,1⟩

theorem hex_realize (h : Hex) : (realize h).hex = h := by
  simp only [hex, realize, one_mul, mul_one]

def extremizer (u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 1) : Cube := realize (family u hu hu')

theorem p3 (u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 1) :
    (extremizer u hu hu').Sf = 3*u^2 ∧ (extremizer u hu hu').Sh = 6*u^2 + 2*u^3 := by
  rw [faces, equators, extremizer, hex_realize]
  exact ThreeCube.p3 u hu hu'

theorem p3_attains (s : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 3) :
    ∃ U : Cube, U.Sf = s ∧ U.Sh = 2*s + 2/(3*√3)*s*√s := by
  obtain ⟨h,hf,hh⟩ := ThreeCube.p3_attains s hs hs'
  refine ⟨realize h, ?_⟩
  rw [faces, equators, hex_realize, hf, hh, curve_formula s hs]
  exact ⟨rfl,rfl⟩

end Cube
end ThreeCube
