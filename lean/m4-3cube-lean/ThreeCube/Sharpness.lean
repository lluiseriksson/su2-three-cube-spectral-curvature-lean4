module
public import ThreeCube.Cube

/-! Continuity, the starting point and optimality of the constants. -/
@[expose] public noncomputable section
namespace ThreeCube
open Quaternion

def Hex.links (h : Hex) : ℍ × ℍ × ℍ × ℍ × ℍ × ℍ :=
  (h.a,h.b,h.c,h.d,h.e,h.f)

theorem quat_continuous {X : Type*} [TopologicalSpace X] {g x y z : X → ℝ}
    (hg : Continuous g) (hx : Continuous x) (hy : Continuous y) (hz : Continuous z) :
    Continuous (fun i => (⟨g i, x i, y i, z i⟩ : ℍ)) := by
  have he (a b c d : ℝ) : (⟨a,b,c,d⟩ : ℍ) =
      a • (⟨1,0,0,0⟩ : ℍ) + b • (⟨0,1,0,0⟩ : ℍ) +
      c • (⟨0,0,1,0⟩ : ℍ) + d • (⟨0,0,0,1⟩ : ℍ) := by
    ext <;> simp
  simp_rw [he (g _) (x _) (y _) (z _)]
  exact (((hg.smul continuous_const).add (hx.smul continuous_const)).add
    (hy.smul continuous_const)).add (hz.smul continuous_const)

theorem p3_continuous :
    Continuous (fun u : Set.Icc (0:ℝ) 1 => (family u u.property.1 u.property.2).links) := by
  let s := fun u : Set.Icc (0:ℝ) 1 => frame u u.property.1 u.property.2
  have hg : Continuous (fun u => (s u).g) := by unfold s frame; dsimp; fun_prop
  have hk : Continuous (fun u => (s u).k) := by unfold s frame; dsimp; fun_prop
  have hl : Continuous (fun u => (s u).l) := by unfold s frame; dsimp; fun_prop
  have ht : Continuous (fun u => (s u).t) := by unfold s frame; dsimp; fun_prop
  have ha : Continuous (fun u => (s u).x) :=
    quat_continuous hg (continuous_const.mul hk) continuous_const ht
  have hb : Continuous (fun u => (s u).y) := quat_continuous hg hk hl.neg ht.neg
  have hc : Continuous (fun u => (s u).z) := quat_continuous hg hk.neg hl.neg ht
  exact ha.prodMk (hb.prodMk (hc.prodMk (ha.star.prodMk (hb.star.prodMk hc.star))))

theorem p3_zero : (family 0 le_rfl zero_le_one).links = (1,1,1,1,1,1) := by
  let s := frame 0 le_rfl zero_le_one
  have hg : s.g = 1 := by
    have hg₀ : 0 ≤ s.g := by unfold s frame; dsimp; positivity
    nlinarith only [s.gg, hg₀]
  have hk : s.k = 0 := by nlinarith only [s.kk]
  have hl : s.l = 0 := by nlinarith only [s.ll,hk]
  have ht : s.t = 0 := by nlinarith only [s.tt]
  have hx : s.x = 1 := by ext <;> simp [Frame.x,hg,hk,ht]
  have hy : s.y = 1 := by ext <;> simp [Frame.y,hg,hk,hl,ht]
  have hz : s.z = 1 := by ext <;> simp [Frame.z,hg,hk,hl,ht]
  change (s.x,s.y,s.z,star s.x,star s.y,star s.z) = _
  rw [hx,hy,hz,star_one]

theorem Cube.optimal (C : ℝ) (hC : ∀ U : Cube, U.Sh ≤ 2*U.Sf + C*U.Sf*√U.Sf) :
    2/(3*√3) ≤ C := by
  have ht := hC (Cube.extremizer 1 zero_le_one le_rfl)
  obtain ⟨hf,hh⟩ := Cube.p3 1 zero_le_one le_rfl
  norm_num at hf hh
  rw [hf,hh] at ht
  apply (div_le_iff₀ (by positivity)).mpr
  linarith only [ht]

theorem key_optimal (C : ℝ) (hC : ∀ h : Hex, h.R ≤ C*h.N0*h.N1*h.N2) : 4 ≤ C := by
  let h := family 1 zero_le_one le_rfl
  have sat : h.Q = 0 ∧ h.R = 4*h.N0*h.N1*h.N2 := p3_saturates 1 zero_le_one le_rfl
  have he : h.Sf = 3 ∧ h.Sh = 8 := p3_endpoint
  have hp : h.N0*h.N1*h.N2 = 1 := by linarith only [sat.1,sat.2,he.1,he.2,h.p1]
  have ht := hC h
  rw [sat.2] at ht
  linarith only [ht, hp, congrArg (fun x => C*x) hp]

theorem amgm3_equal (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (he : 27*x*y*z = (x+y+z)^3) : x = y ∧ y = z := by
  rcases hz.eq_or_lt with h | h
  · rw [← h] at he ⊢
    have e : (x+y)^3 = 0 := by simpa using he.symm
    have e' := eq_zero_of_pow_eq_zero e
    constructor <;> linarith
  · have e : (4*(x+y)+z)*(x+y-2*z)^2 + 27*z*(x-y)^2 = 0 := by
      linear_combination -4 * he
    have ha : 0 ≤ (4*(x+y)+z)*(x+y-2*z)^2 := by positivity
    have hb : 0 ≤ 27*z*(x-y)^2 := by positivity
    have ha' := (mul_eq_zero.mp (ha.antisymm (by linarith) |>.symm)).resolve_left
      (show 4*(x+y)+z ≠ 0 by positivity)
    have hb' := (mul_eq_zero.mp (hb.antisymm (by linarith) |>.symm)).resolve_left
      (show 27*z ≠ 0 by positivity)
    constructor <;> linarith only [eq_zero_of_pow_eq_zero ha', eq_zero_of_pow_eq_zero hb']

theorem Hex.equality_pairs (h : Hex) (he : h.Sh = curve h.Sf) :
    h.N0 = h.N1 ∧ h.N1 = h.N2 := by
  unfold curve at he
  have hp : h.N0*h.N1*h.N2 = (√(h.Sf/3))^3 := by
    linarith only [he, h.p1, h.key_lemma, h.product_amgm, h.Q_nonneg]
  have hs := h.Sf_nonneg
  have e := congrArg (fun r : ℝ => r^2) hp
  rw [← pow_mul, Nat.mul_comm 3 2, pow_mul, Real.sq_sqrt (by positivity), face_sum] at e
  obtain ⟨e₁,e₂⟩ := amgm3_equal _ _ _ (sq_nonneg h.N0) (sq_nonneg h.N1) (sq_nonneg h.N2)
    (by linarith only [e])
  have hn₀ : 0 ≤ h.N0 := Real.sqrt_nonneg _
  have hn₁ : 0 ≤ h.N1 := Real.sqrt_nonneg _
  have hn₂ : 0 ≤ h.N2 := Real.sqrt_nonneg _
  exact ⟨(sq_eq_sq₀ hn₀ hn₁).mp e₁, (sq_eq_sq₀ hn₁ hn₂).mp e₂⟩

end ThreeCube
