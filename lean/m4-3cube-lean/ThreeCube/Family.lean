module
public import ThreeCube.Bounds

/-! A closed-form family with three imaginary vectors spaced by 120 degrees
around a common axis (after conjugating the middle quaternion). -/
@[expose] public noncomputable section
namespace ThreeCube
open Quaternion
open scoped RealInnerProductSpace

/-- Auxiliary real coordinates and the five identities used below. -/
structure Frame (u : ℝ) where
  g : ℝ
  k : ℝ
  l : ℝ
  t : ℝ
  gg : g^2 = 1 - u^2*(3+u)/4
  kk : k^2 = u^2*(2+u)/12
  ll : l^2 = 3*k^2
  tt : t^2 = u^2*(1-u)/12
  volume : 6*k*l*t = g*u^3/2

def frame (u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 1) : Frame u :=
  let p := √((1-u)/12)
  let q := √((2+u)/12)
  let r := √3
  have hp : p^2 = (1-u)/12 := Real.sq_sqrt (by linarith)
  have hq : q^2 = (2+u)/12 := Real.sq_sqrt (by linarith)
  have hr : r^2 = 3 := Real.sq_sqrt (by norm_num)
  { g := (2+u)*r*p
    k := u*q
    l := r*(u*q)
    t := u*p
    gg := by rw [mul_pow, mul_pow, hp, hr]; ring
    kk := by rw [mul_pow, hq]; ring
    ll := by rw [mul_pow, hr]
    tt := by rw [mul_pow, hp]; ring
    volume := by linear_combination 6*r*u^3*p*hq }

theorem re_double (x : ℍ) (hx : normSq x = 1) : (x*x).re = 2*x.re^2 - 1 := by
  rw [normSq_def'] at hx
  rw [Quaternion.re_mul]
  linear_combination -hx

/-- All six local face costs and all four equator costs. -/
def Hex.uniform (h : Hex) (p q : ℝ) : Prop :=
  cost h.a h.b = p ∧ cost h.b h.c = p ∧ cost h.c h.d = p ∧
  cost h.d h.e = p ∧ cost h.e h.f = p ∧ cost h.f h.a = p ∧
  cost h.a h.d = q ∧ cost h.b h.e = q ∧ cost h.c h.f = q ∧ 1 - h.W.re = q

namespace Frame
variable {u : ℝ} (s : Frame u)

def x : ℍ := ⟨s.g, 2*s.k, 0, s.t⟩
def y : ℍ := ⟨s.g, s.k, -s.l, -s.t⟩
def z : ℍ := ⟨s.g, -s.k, -s.l, s.t⟩

theorem unit_x : normSq s.x = 1 := by
  simp only [x, normSq_def']
  linear_combination s.gg + 4*s.kk + s.tt
theorem unit_y : normSq s.y = 1 := by
  simp only [y, normSq_def']
  linear_combination s.gg + 4*s.kk + s.ll + s.tt
theorem unit_z : normSq s.z = 1 := by
  simp only [z, normSq_def']
  linear_combination s.gg + 4*s.kk + s.ll + s.tt

def hex : Hex :=
  let a := mkUnit s.x s.unit_x
  let b := mkUnit s.y s.unit_y
  let c := mkUnit s.z s.unit_z
  ⟨a,b,c,a⁻¹,b⁻¹,c⁻¹⟩

theorem triple_re : (s.x * star s.y * s.z).re = s.g := by
  simp only [x, y, z, Quaternion.re_mul, imI_mul, imJ_mul, imK_mul,
    Quaternion.re_star, imI_star, imJ_star, imK_star]
  linear_combination s.g*s.gg + 6*s.g*s.kk + s.g*s.ll - 3*s.g*s.tt - s.volume

theorem hex_re : s.hex.W.re = 2*s.g^2 - 1 := by
  change (s.x * star s.y * s.z * star (star s.x) * star s.y * star (star s.z)).re = _
  rw [star_star, star_star, mul_assoc (s.x * star s.y * s.z * s.x),
    mul_assoc (s.x * star s.y * s.z), ← mul_assoc s.x (star s.y) s.z]
  rw [re_double _ (by rw [map_mul, map_mul, normSq_star, s.unit_x, s.unit_y, s.unit_z, one_mul, one_mul]),
    s.triple_re]

theorem uniform : s.hex.uniform (u^2/2) (u^2*(3+u)/2) := by
  have h₁ : s.g^2 + 2*s.k^2 - s.t^2 = 1 - u^2/2 := by
    linear_combination s.gg + 2*s.kk - s.tt
  have h₂ : s.g^2 - s.k^2 + s.l^2 - s.t^2 = 1 - u^2/2 := by
    linear_combination h₁ + s.ll
  have hf : 1 - s.hex.W.re = u^2*(3+u)/2 := by
    rw [s.hex_re]
    linear_combination -2*s.gg
  have hd (x : ℍ) (hx : normSq x = 1) (hr : x.re = s.g) :
      1 - ⟪x, star x⟫ = u^2*(3+u)/2 := by
    rw [Quaternion.inner_def, star_star, re_double x hx, hr]
    linear_combination -2*s.gg
  refine ⟨?_,?_,?_,?_,?_,?_, hd s.x s.unit_x rfl, hd s.y s.unit_y rfl, hd s.z s.unit_z rfl, hf⟩
  · change 1 - ⟪s.x,s.y⟫ = _
    simp only [Quaternion.inner_def, x, y, Quaternion.re_mul, Quaternion.re_star, imI_star, imJ_star, imK_star]
    linear_combination -h₁
  · change 1 - ⟪s.y,s.z⟫ = _
    simp only [Quaternion.inner_def, y, z, Quaternion.re_mul, Quaternion.re_star, imI_star, imJ_star, imK_star]
    linear_combination -h₂
  · change 1 - ⟪s.z,star s.x⟫ = _
    simp only [Quaternion.inner_def, star_star, x, z, Quaternion.re_mul]
    linear_combination -h₁
  · change 1 - ⟪star s.x,star s.y⟫ = _
    simp only [Quaternion.inner_def, star_star, x, y, Quaternion.re_mul, Quaternion.re_star, imI_star, imJ_star, imK_star]
    linear_combination -h₁
  · change 1 - ⟪star s.y,star s.z⟫ = _
    simp only [Quaternion.inner_def, star_star, y, z, Quaternion.re_mul, Quaternion.re_star, imI_star, imJ_star, imK_star]
    linear_combination -h₂
  · change 1 - ⟪star s.z,s.x⟫ = _
    simp only [Quaternion.inner_def, x, z, Quaternion.re_mul, Quaternion.re_star, imI_star, imJ_star, imK_star]
    linear_combination -h₁

theorem actions : s.hex.Sf = 3*u^2 ∧ s.hex.Sh = 6*u^2 + 2*u^3 := by
  obtain ⟨a,b,c,d,e,f,g,h,i,j⟩ := s.uniform
  constructor
  · rw [Hex.Sf, a,b,c,d,e,f]; ring
  · rw [Hex.Sh, g,h,i,j]; ring

end Frame

def family (u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 1) : Hex := (frame u hu hu').hex

theorem p3 (u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 1) :
    (family u hu hu').Sf = 3*u^2 ∧ (family u hu hu').Sh = 6*u^2 + 2*u^3 :=
  (frame u hu hu').actions

theorem p3_attains (s : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 3) :
    ∃ h : Hex, h.Sf = s ∧ h.Sh = curve s := by
  let u := √(s/3)
  have hu : 0 ≤ u := Real.sqrt_nonneg _
  have he : u^2 = s/3 := Real.sq_sqrt (by positivity)
  have hu' : u ≤ 1 := (sq_le_sq₀ hu (by norm_num)).mp (by linarith)
  obtain ⟨hf,hh⟩ := p3 u hu hu'
  refine ⟨family u hu hu', by linarith, ?_⟩
  rw [hh, ← curve_param u hu, show 3*u^2 = s by linarith]

theorem Hex.equality (h : Hex) (he : h.Sh = curve h.Sf) :
    h.Q = 0 ∧ h.R = 4*h.N0*h.N1*h.N2 := by
  unfold curve at he
  constructor <;> linarith only [he, h.p1, h.key_lemma, h.product_amgm, h.Q_nonneg]

theorem p3_saturates (u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 1) :
    let h := family u hu hu'
    h.Q = 0 ∧ h.R = 4*h.N0*h.N1*h.N2 := by
  apply Hex.equality
  obtain ⟨hf,hh⟩ := p3 u hu hu'
  rw [hf, hh, curve_param u hu]

theorem p3_endpoint :
    (family 1 zero_le_one le_rfl).Sf = 3 ∧
    (family 1 zero_le_one le_rfl).Sh = 8 := by
  have h := p3 1 zero_le_one le_rfl
  norm_num at h
  exact h

end ThreeCube
