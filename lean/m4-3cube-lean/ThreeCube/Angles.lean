module
public import ThreeCube.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! Supplement to P4 in the angle conventions of prompt_opus_3cube.md.
Opposite face pairs are (a,b), (c,d), (e,f). -/
@[expose] public noncomputable section
namespace ThreeCube
open Real

structure Angles where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  e : ℝ
  f : ℝ

namespace Angles
variable (w : Angles)

def total := w.a + w.b + w.c + w.d + w.e + w.f
def Sf := 6 - ((cos w.a + cos w.b) + (cos w.c + cos w.d) + (cos w.e + cos w.f))
def Sh := 4 - ((cos (w.a+w.c+w.e) + cos (w.a+w.c+w.f)) +
  (cos (w.a+w.d+w.e) + cos (w.a+w.d+w.f)))
def inside (r : ℝ) : Prop :=
  |w.a| < r ∧ |w.b| < r ∧ |w.c| < r ∧ |w.d| < r ∧ |w.e| < r ∧ |w.f| < r

def example₀ : Angles :=
  ⟨11*π/12, -(7*π/12), -(π/12), -(π/12), -(π/12), -(π/12)⟩

theorem example_gap : example₀.Sh - 2*example₀.Sf = √6 + 4*√2 - 8 := by
  have ca : cos (11*π/12) = -cos (π/12) := by
    rw [show 11*π/12 = π - π/12 by ring, cos_pi_sub]
  have cb : cos (7*π/12) = -sin (π/12) := by
    rw [show 7*π/12 = π/12 + π/2 by ring, cos_add_pi_div_two]
  have ch : cos (11*π/12 + -(π/12) + -(π/12)) = - (√2/2) := by
    rw [show 11*π/12 + -(π/12) + -(π/12) = π - π/4 by ring, cos_pi_sub, cos_pi_div_four]
  simp only [Sh, Sf, example₀, ca, ch, cos_neg, cb]
  rw [show π/12 = π/4 - π/6 by ring, cos_sub, sin_sub, cos_pi_div_four, sin_pi_div_four,
    cos_pi_div_six, sin_pi_div_six, show √6 = √2*√3 by rw [← Real.sqrt_mul (by norm_num)]; norm_num]
  ring

theorem counterexample :
    example₀.inside π ∧ example₀.total = 0 ∧ 2*example₀.Sf < example₀.Sh := by
  refine ⟨?_, by unfold total example₀; dsimp; ring, ?_⟩
  · simp only [inside, example₀, abs_lt]
    repeat' constructor
    all_goals linarith [Real.pi_pos]
  · have h₁ : 12/5 < √6 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    have h₂ : 7/5 < √2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    linarith only [h₁,h₂,example_gap]

theorem equator_product (hz : w.total = 0) :
    w.Sh = 4 - 4*cos ((w.a-w.b)/2)*cos ((w.c-w.d)/2)*cos ((w.e-w.f)/2) := by
  unfold total at hz
  have aux (a b c d : ℝ) :
      cos (a+c) + cos (a+d) + (cos (b+c) + cos (b+d)) =
      4*cos ((a+b+c+d)/2)*cos ((a-b)/2)*cos ((c-d)/2) := by
    rw [cos_add_cos, cos_add_cos (b+c),
      show (a+c-(a+d))/2 = (c-d)/2 by ring,
      show (b+c-(b+d))/2 = (c-d)/2 by ring, ← add_mul, ← mul_add, cos_add_cos,
      show ((a+c+(a+d))/2 + (b+c+(b+d))/2)/2 = (a+b+c+d)/2 by ring,
      show ((a+c+(a+d))/2 - (b+c+(b+d))/2)/2 = (a-b)/2 by ring]
    ring
  rw [Sh, aux, show (w.a+w.c+(w.a+w.d)+w.e+w.f)/2 = (w.a-w.b)/2 by linarith,
    show (w.a+w.c-(w.a+w.d))/2 = (w.c-w.d)/2 by ring]

theorem small_zero (hz : w.total = 0)
    (ha : 0 ≤ cos ((w.a-w.b)/2)) (hc : 0 ≤ cos ((w.c-w.d)/2))
    (he : 0 ≤ cos ((w.e-w.f)/2)) : w.Sh ≤ 2*w.Sf := by
  have bound (a b c x y z : ℝ) (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
      (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hx' : x ≤ 1) (hy' : y ≤ 1) (hz' : z ≤ 1) :
      4 - 4*x*y*z ≤ 2*(6 - (2*a*x + 2*b*y + 2*c*z)) := by
    have hxy : x*y ≤ 1 := (mul_le_of_le_one_left hy hx').trans hy'
    linarith only [mul_le_of_le_one_left hx ha, mul_le_of_le_one_left hy hb,
      mul_le_of_le_one_left hz hc, mul_nonneg (sub_nonneg.mpr hx') (sub_nonneg.mpr hy'),
      mul_nonneg (sub_nonneg.mpr hz') (sub_nonneg.mpr hxy)]
  rw [equator_product w hz, Sf, cos_add_cos, cos_add_cos w.c, cos_add_cos w.e]
  exact bound _ _ _ _ _ _ (cos_le_one _) (cos_le_one _) (cos_le_one _) ha hc he
    (cos_le_one _) (cos_le_one _) (cos_le_one _)

theorem below_threshold (h : w.inside (π/3)) (q : ℤ) (hq : w.total = 2*π*q) :
    q = 0 ∧ w.Sh ≤ 2*w.Sf := by
  simp only [inside, abs_lt] at h
  obtain ⟨⟨a₁,a₂⟩,⟨b₁,b₂⟩,⟨c₁,c₂⟩,⟨d₁,d₂⟩,⟨e₁,e₂⟩,⟨f₁,f₂⟩⟩ := h
  unfold total at hq
  have hz : q = 0 := by
    rcases lt_trichotomy q 0 with hq'|hq'|hq'
    · have hneg : (q : ℝ) ≤ -1 := by exact_mod_cast (show q ≤ -1 by omega)
      linarith [mul_le_mul_of_nonneg_left hneg Real.pi_pos.le]
    · exact hq'
    · have hpos : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
      linarith [mul_le_mul_of_nonneg_left hpos Real.pi_pos.le]
  subst q
  simp only [Int.cast_zero, mul_zero] at hq
  refine ⟨rfl, small_zero w hq ?_ ?_ ?_⟩
  all_goals apply cos_nonneg_of_neg_pi_div_two_le_of_le <;> linarith [Real.pi_pos]

def monopole : Angles := ⟨π/3,π/3,π/3,π/3,π/3,π/3⟩

theorem threshold_point :
    monopole.total = 2*π ∧ monopole.Sf = 3 ∧ monopole.Sh = 8 := by
  simp only [total, Sf, Sh, monopole, cos_pi_div_three, show π/3+π/3+π/3 = π by ring, cos_pi]
  constructor
  · ring
  · norm_num

end Angles
end ThreeCube
