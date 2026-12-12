/-
Copyright (c) 2026 Lluis Eriksson. All rights reserved.
Released under the AGPL-3.0 license (GNU Affero General Public License v3.0).
Authors: Lluis Eriksson
-/
import Mathlib.Algebra.Quaternion
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Real / commutative-ring lift of the M4 spectral-shadow identities

The Init-only certificate `SpectralShadows.lean` (namespace `YangMills.M4`) proves its
quaternionic and polynomial identities over `Rat` only, for a hand-rolled structure `Quat Rat`.
There, "SU(2)" therefore means *unit quaternions with rational coordinates*.

This file closes that gap with Mathlib.  Every statement is re-proved for Mathlib's quaternions
`ℍ[R] = Quaternion R` over an arbitrary commutative ring `R` (identities) or an arbitrary
linearly ordered commutative ring / field (inequalities), and then specialised to `ℝ`.
Unit quaternions over `ℝ` (`Quaternion.normSq q = 1`) are exactly the group `SU(2) ≅ Sp(1)`,
with `1 - q.re = 1 - (1/2) tr U` the Wilson cost, so the `ℝ` corollaries are statements about
genuine `SU(2)`.

This file does **not** import the Init-only file; it is logically independent of it.

## Main results

* `twoLine_block_identity` (any `CommRing`): for unit quaternions `a b c d`,
  `4 * (S2 a b c d - Scoarse c d) = normSq (residual (a*b) (c*d)) + normSq (residual c (c*d))`.
* `twoLine_block_bound` (any linearly ordered commutative ring, in particular `ℝ`):
  `Scoarse c d ≤ S2 a b c d` for unit quaternions.
* `cube_divergence` (any `CommRing`) and `cube_bound` (any linearly ordered commutative ring).
* `D3_certificate` (any `Field` in which `3 ≠ 0`) and `D3_nonneg` (any linearly ordered field);
  only the upper bounds `a, b, c ≤ 1` are needed.
* `edge_star` (any `CommRing`, `List` version mirroring `pairs` / `qsum` of the `Rat` file) and
  `edge_star_finset` (`Finset` version, `Σ_{i<j}` over a linearly ordered index type).
* `…_real` corollaries: the specialisations to `ℝ`.

All theorems depend only on the axioms `propext`, `Classical.choice`, `Quot.sound`
(see the `#print axioms` block at the end of the file).
-/

namespace YangMills.M4.RealLift

open Quaternion

/-! ## Quaternion algebra over a commutative ring -/

section CommRing

variable {R : Type*} [CommRing R]

/-- The Euclidean inner product of two quaternions, in coordinates. -/
def qdot (a b : ℍ[R]) : R :=
  a.re * b.re + a.imI * b.imI + a.imJ * b.imJ + a.imK * b.imK

/-- `Quaternion.normSq` in the four coordinates. -/
theorem normSq_coord (a : ℍ[R]) :
    normSq a = a.re ^ 2 + a.imI ^ 2 + a.imJ ^ 2 + a.imK ^ 2 :=
  Quaternion.normSq_def' a

theorem re_mul_star (a b : ℍ[R]) : (a * star b).re = qdot a b := by
  simp only [qdot, Quaternion.re_mul, Quaternion.re_star, Quaternion.imI_star,
    Quaternion.imJ_star, Quaternion.imK_star]
  ring

theorem normSq_add (a b : ℍ[R]) :
    normSq (a + b) = normSq a + 2 * qdot a b + normSq b := by
  simp only [normSq_coord, qdot, Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add,
    Quaternion.imK_add]
  ring

theorem qdot_add_right (a b c : ℍ[R]) : qdot a (b + c) = qdot a b + qdot a c := by
  simp only [qdot, Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add,
    Quaternion.imK_add]
  ring

theorem qdot_zero_right (a : ℍ[R]) : qdot a 0 = 0 := by
  simp [qdot]

theorem qdot_self (a : ℍ[R]) : qdot a a = normSq a := by
  simp only [qdot, normSq_coord]
  ring

theorem qdot_mul_self_left (c d : ℍ[R]) : qdot c (c * d) = normSq c * d.re := by
  simp only [qdot, normSq_coord, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
    Quaternion.imK_mul]
  ring

/-! ## The two-line block -/

/-- The fine two-line action: four Wilson costs `1 - re`. -/
def S2 (a b c d : ℍ[R]) : R :=
  (1 - (a * b).re) + (1 - (a * b * star (c * d)).re) + (1 - c.re) + (1 - d.re)

/-- The coarse action: one Wilson cost. -/
def Scoarse (c d : ℍ[R]) : R := 1 - (c * d).re

/-- `2u - v - 1`, with `1` the scalar quaternion. -/
def residual (u v : ℍ[R]) : ℍ[R] := 2 * u - v - 1

theorem residual_normSq (u v : ℍ[R]) :
    normSq (residual u v) =
      4 * normSq u + normSq v + 1 - 4 * qdot u v - 4 * u.re + 2 * v.re := by
  simp only [residual, two_mul, normSq_coord, qdot, Quaternion.re_sub, Quaternion.imI_sub,
    Quaternion.imJ_sub, Quaternion.imK_sub, Quaternion.re_add, Quaternion.imI_add,
    Quaternion.imJ_add, Quaternion.imK_add, Quaternion.re_one, Quaternion.imI_one,
    Quaternion.imJ_one, Quaternion.imK_one]
  ring

/-- **Two-line block identity** over an arbitrary commutative ring. -/
theorem twoLine_block_identity (a b c d : ℍ[R])
    (ha : normSq a = 1) (hb : normSq b = 1) (hc : normSq c = 1) (hd : normSq d = 1) :
    4 * (S2 a b c d - Scoarse c d) =
      normSq (residual (a * b) (c * d)) + normSq (residual c (c * d)) := by
  have hab : normSq (a * b) = 1 := by rw [map_mul, ha, hb, mul_one]
  have hcd : normSq (c * d) = 1 := by rw [map_mul, hc, hd, mul_one]
  unfold S2 Scoarse
  rw [re_mul_star, residual_normSq, residual_normSq, qdot_mul_self_left, hab, hcd, hc]
  ring

/-! ## Linearized cube -/

/-- Fine quadratic form of the linearized cube. -/
def Sf2 (a b c d x : R) : R :=
  a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + (x - c) ^ 2 + (a + d - b - x) ^ 2

/-- Coarse quadratic form of the linearized cube. -/
def Sh2 (a b c d x : R) : R :=
  (b + x) ^ 2 + (a + d - c) ^ 2 + (x - d) ^ 2 + (a - b - c) ^ 2

/-- **Linearized cube identity** over an arbitrary commutative ring. -/
theorem cube_divergence (a b c d x : R) :
    2 * Sf2 a b c d x - Sh2 a b c d x =
      (a + c - x) ^ 2 + (b - d) ^ 2 + (a + c - x - b + d) ^ 2 := by
  unfold Sf2 Sh2
  ring

/-! ## Edge stars -/

/-- Sum of a list of quaternions (mirrors `qsum` of the `Rat` file). -/
def qsum : List ℍ[R] → ℍ[R]
  | [] => 0
  | p :: ps => p + qsum ps

theorem qsum_eq_sum (ps : List ℍ[R]) : qsum ps = ps.sum := by
  induction ps with
  | nil => rfl
  | cons p ps ih => rw [qsum, ih, List.sum_cons]

/-- Sum over positions, preserving multiplicities even for equal values. -/
def sumOn {A : Type*} (f : A → R) : List A → R
  | [] => 0
  | p :: ps => f p + sumOn f ps

theorem sumOn_eq_sum {A : Type*} (f : A → R) (ps : List A) : sumOn f ps = (ps.map f).sum := by
  induction ps with
  | nil => rfl
  | cons p ps ih => rw [sumOn, ih, List.map_cons, List.sum_cons]

/-- Sum over `i < j`, taking each head against its entire tail. -/
def pairs {A : Type*} (f : A → A → R) : List A → R
  | [] => 0
  | p :: ps => sumOn (f p) ps + pairs f ps

/-- The Wilson cost `1 - re (p * star q)` of a pair of quaternions. -/
def cost (p q : ℍ[R]) : R := 1 - (p * star q).re

theorem cost_row (p : ℍ[R]) (ps : List ℍ[R]) :
    sumOn (cost p) ps = (ps.length : R) - qdot p (qsum ps) := by
  induction ps with
  | nil => simp [sumOn, qsum, qdot_zero_right]
  | cons q qs ih =>
    rw [sumOn, ih, cost, re_mul_star, qsum, qdot_add_right, List.length_cons]
    push_cast
    ring

/-- **Edge-star identity** (list version) over an arbitrary commutative ring:
`2 * Σ_{i<j} (1 - re (p_i * star p_j)) = n^2 - normSq (Σ p_i)` for unit quaternions. -/
theorem edge_star (ps : List ℍ[R]) (unit : ∀ p ∈ ps, normSq p = 1) :
    2 * pairs cost ps = (ps.length : R) ^ 2 - normSq (qsum ps) := by
  induction ps with
  | nil => simp [pairs, qsum]
  | cons p ps ih =>
    have hp := unit p List.mem_cons_self
    have ht := ih (fun q h => unit q (List.mem_cons_of_mem _ h))
    rw [pairs, cost_row, qsum, normSq_add, hp, List.length_cons]
    push_cast
    linear_combination ht

/-! ### Finset version -/

theorem cost_row_finset {ι : Type*} (q : ℍ[R]) (s : Finset ι) (p : ι → ℍ[R]) :
    ∑ j ∈ s, cost q (p j) = (s.card : R) - qdot q (∑ j ∈ s, p j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [qdot_zero_right]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha, ih,
      qdot_add_right, cost, re_mul_star]
    push_cast
    ring

/-- **Edge-star identity** (`Finset` version) over an arbitrary commutative ring: for a family
of unit quaternions indexed by a finite subset `s` of a linearly ordered type,
`2 * Σ_{i<j} (1 - re (p_i * star p_j)) = |s|^2 - normSq (Σ p_i)`. -/
theorem edge_star_finset {ι : Type*} [LinearOrder ι] (s : Finset ι) (p : ι → ℍ[R])
    (unit : ∀ i ∈ s, normSq (p i) = 1) :
    2 * ∑ i ∈ s, ∑ j ∈ s with i < j, cost (p i) (p j) =
      (s.card : R) ^ 2 - normSq (∑ i ∈ s, p i) := by
  induction s using Finset.induction_on_min with
  | empty => simp
  | insert a s ha ih =>
    have hnot : a ∉ s := fun h => lt_irrefl a (ha a h)
    have hp := unit a (Finset.mem_insert_self a s)
    have ht := ih (fun i hi => unit i (Finset.mem_insert_of_mem hi))
    have hhead : (insert a s).filter (fun j => a < j) = s := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | h, hlt⟩
        · exact absurd hlt (lt_irrefl _)
        · exact h
      · exact fun h => ⟨Or.inr h, ha j h⟩
    have htail : ∀ i ∈ s, (insert a s).filter (fun j => i < j) = s.filter (fun j => i < j) := by
      intro i hi
      ext j
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | h, hlt⟩
        · exact absurd hlt (not_lt.mpr (ha i hi).le)
        · exact ⟨h, hlt⟩
      · exact fun h => ⟨Or.inr h.1, h.2⟩
    have hsum : ∑ i ∈ s, ∑ j ∈ insert a s with i < j, cost (p i) (p j) =
        ∑ i ∈ s, ∑ j ∈ s with i < j, cost (p i) (p j) :=
      Finset.sum_congr rfl (fun i hi => by rw [htail i hi])
    rw [Finset.sum_insert hnot, Finset.sum_insert hnot, Finset.card_insert_of_notMem hnot, hhead,
      hsum, cost_row_finset, normSq_add, hp]
    push_cast
    linear_combination ht

end CommRing

/-! ## Inequalities over a linearly ordered commutative ring -/

section Ordered

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

theorem normSq_nonneg' (a : ℍ[R]) : 0 ≤ normSq a := by
  rw [normSq_coord]
  positivity

/-- **Two-line block bound** over any linearly ordered commutative ring:
the coarse action is dominated by the fine one on unit quaternions. -/
theorem twoLine_block_bound (a b c d : ℍ[R])
    (ha : normSq a = 1) (hb : normSq b = 1) (hc : normSq c = 1) (hd : normSq d = 1) :
    Scoarse c d ≤ S2 a b c d := by
  have h := twoLine_block_identity a b c d ha hb hc hd
  have h0 : 0 ≤ 4 * (S2 a b c d - Scoarse c d) := by
    rw [h]
    exact add_nonneg (normSq_nonneg' _) (normSq_nonneg' _)
  have h4 : (0 : R) < 4 := by norm_num
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h0 h4)

/-- **Linearized cube bound** over any linearly ordered commutative ring. -/
theorem cube_bound (a b c d x : R) : Sh2 a b c d x ≤ 2 * Sf2 a b c d x := by
  rw [← sub_nonneg, cube_divergence]
  positivity

end Ordered

/-! ## Constant-flux spectral transition -/

section D3

/-- The `d = 3` spectral gap polynomial. -/
def D3 {K : Type*} [Field K] (a b c : K) : K :=
  2 / 3 * ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) + 4 * (a * b * c - ((a + b + c) / 3) ^ 3)

/-- **D3 certificate** over any field in which `3 ≠ 0`.
Set `u = 1-a`, `v = 1-b` and `w = 1-c`. -/
theorem D3_certificate {K : Type*} [Field K] (h3 : (3 : K) ≠ 0) (a b c : K) :
    D3 a b c =
      let u := 1 - a
      let v := 1 - b
      let w := 1 - c
      (1 / 27) * ((4 * (u + v) + w) * (u + v - 2 * w) ^ 2 + 27 * w * (u - v) ^ 2) := by
  have h27 : (27 : K) ≠ 0 := by
    have : (27 : K) = 3 ^ 3 := by norm_num
    rw [this]
    exact pow_ne_zero 3 h3
  unfold D3
  field_simp
  ring

/-- **D3 nonnegativity** over any linearly ordered field.
Only the upper bounds `a, b, c ≤ 1` are needed. -/
theorem D3_nonneg {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (a b c : K)
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1) : 0 ≤ D3 a b c := by
  have u : 0 ≤ 1 - a := sub_nonneg.mpr ha
  have v : 0 ≤ 1 - b := sub_nonneg.mpr hb
  have w : 0 ≤ 1 - c := sub_nonneg.mpr hc
  rw [D3_certificate (by norm_num)]
  positivity

end D3

/-! ## Specialisation to `ℝ`: genuine `SU(2)` -/

section Real

/-- Two-line block identity for genuine `SU(2)` (unit real quaternions). -/
theorem twoLine_block_identity_real (a b c d : ℍ[ℝ])
    (ha : normSq a = 1) (hb : normSq b = 1) (hc : normSq c = 1) (hd : normSq d = 1) :
    4 * (S2 a b c d - Scoarse c d) =
      normSq (residual (a * b) (c * d)) + normSq (residual c (c * d)) :=
  twoLine_block_identity a b c d ha hb hc hd

/-- Two-line block bound for genuine `SU(2)` (unit real quaternions). -/
theorem twoLine_block_bound_real (a b c d : ℍ[ℝ])
    (ha : normSq a = 1) (hb : normSq b = 1) (hc : normSq c = 1) (hd : normSq d = 1) :
    Scoarse c d ≤ S2 a b c d :=
  twoLine_block_bound a b c d ha hb hc hd

theorem cube_divergence_real (a b c d x : ℝ) :
    2 * Sf2 a b c d x - Sh2 a b c d x =
      (a + c - x) ^ 2 + (b - d) ^ 2 + (a + c - x - b + d) ^ 2 :=
  cube_divergence a b c d x

theorem cube_bound_real (a b c d x : ℝ) : Sh2 a b c d x ≤ 2 * Sf2 a b c d x :=
  cube_bound a b c d x

theorem D3_certificate_real (a b c : ℝ) :
    D3 a b c =
      (1 / 27) * ((4 * ((1 - a) + (1 - b)) + (1 - c)) * ((1 - a) + (1 - b) - 2 * (1 - c)) ^ 2
        + 27 * (1 - c) * ((1 - a) - (1 - b)) ^ 2) :=
  D3_certificate (by norm_num) a b c

theorem D3_nonneg_real (a b c : ℝ) (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1) : 0 ≤ D3 a b c :=
  D3_nonneg a b c ha hb hc

/-- Edge-star identity for genuine `SU(2)` (unit real quaternions). -/
theorem edge_star_real (ps : List ℍ[ℝ]) (unit : ∀ p ∈ ps, normSq p = 1) :
    2 * pairs cost ps = (ps.length : ℝ) ^ 2 - normSq (qsum ps) :=
  edge_star ps unit

/-- Edge-star identity (`Finset` version) for genuine `SU(2)` (unit real quaternions). -/
theorem edge_star_finset_real {ι : Type*} [LinearOrder ι] (s : Finset ι) (p : ι → ℍ[ℝ])
    (unit : ∀ i ∈ s, normSq (p i) = 1) :
    2 * ∑ i ∈ s, ∑ j ∈ s with i < j, cost (p i) (p j) =
      (s.card : ℝ) ^ 2 - normSq (∑ i ∈ s, p i) :=
  edge_star_finset s p unit

end Real

/-! ## Axiom audit -/

#print axioms twoLine_block_identity
#print axioms twoLine_block_bound
#print axioms cube_divergence
#print axioms cube_bound
#print axioms D3_certificate
#print axioms D3_nonneg
#print axioms edge_star
#print axioms edge_star_finset
#print axioms twoLine_block_identity_real
#print axioms twoLine_block_bound_real
#print axioms cube_divergence_real
#print axioms cube_bound_real
#print axioms D3_certificate_real
#print axioms D3_nonneg_real
#print axioms edge_star_real
#print axioms edge_star_finset_real

end YangMills.M4.RealLift
