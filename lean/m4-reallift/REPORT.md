# RealLift.lean — report

File: `/srv/work/pc-main/ym-m4-m5/m4-reallift/RealLift.lean` (namespace `YangMills.M4.RealLift`).
It does not import the Init-only `SpectralShadows.lean`; it is logically independent of it.

## Compile command

```
cd /srv/work/pc-main/eriksson-prog-spine/spine-m5-os-wightman && lake env lean /srv/work/pc-main/ym-m4-m5/m4-reallift/RealLift.lean
```

Toolchain `leanprover/lean4:v4.29.0-rc6` with the Mathlib already built in that project. `lake build` was not run.

## Result

Exit code 0, **0 errors, 0 warnings**. The only output is the `#print axioms` block below.
The file contains no `sorry`, `admit`, `native_decide` or `axiom` (checked by grep).

## Axiom output (verbatim)

```
'YangMills.M4.RealLift.twoLine_block_identity' depends on axioms: [propext, Quot.sound]
'YangMills.M4.RealLift.twoLine_block_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.M4.RealLift.cube_divergence' depends on axioms: [propext, Quot.sound]
'YangMills.M4.RealLift.cube_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.M4.RealLift.D3_certificate' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.M4.RealLift.D3_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.M4.RealLift.edge_star' depends on axioms: [propext, Quot.sound]
'YangMills.M4.RealLift.edge_star_finset' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.M4.RealLift.twoLine_block_identity_real' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.M4.RealLift.twoLine_block_bound_real' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.M4.RealLift.cube_divergence_real' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.M4.RealLift.cube_bound_real' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.M4.RealLift.D3_certificate_real' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.M4.RealLift.D3_nonneg_real' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.M4.RealLift.edge_star_real' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.M4.RealLift.edge_star_finset_real' depends on axioms: [propext, Classical.choice, Quot.sound]
```

All are within `[propext, Classical.choice, Quot.sound]`.

## What is proved, and in what generality

| Theorem | Setting | Statement |
|---|---|---|
| `twoLine_block_identity` | `CommRing R`, `ℍ[R]` | for `normSq a = normSq b = normSq c = normSq d = 1`: `4 * (S2 a b c d - Scoarse c d) = normSq (residual (a*b) (c*d)) + normSq (residual c (c*d))` |
| `twoLine_block_bound` | `CommRing R`, `LinearOrder R`, `IsStrictOrderedRing R` | `Scoarse c d ≤ S2 a b c d` for unit quaternions |
| `cube_divergence` | `CommRing R` | `2 * Sf2 - Sh2 = (a+c-x)^2 + (b-d)^2 + (a+c-x-b+d)^2` |
| `cube_bound` | linearly ordered commutative ring | `Sh2 ≤ 2 * Sf2` |
| `D3_certificate` | `Field K` with hypothesis `(3 : K) ≠ 0` | `D3 a b c = (1/27) * ((4*(u+v)+w)*(u+v-2*w)^2 + 27*w*(u-v)^2)`, `u = 1-a`, `v = 1-b`, `w = 1-c` |
| `D3_nonneg` | linearly ordered field | `a ≤ 1 → b ≤ 1 → c ≤ 1 → 0 ≤ D3 a b c` |
| `edge_star` | `CommRing R`, `List ℍ[R]` | `2 * pairs cost ps = (ps.length : R)^2 - normSq (qsum ps)` for unit quaternions |
| `edge_star_finset` | `CommRing R`, `Finset ι` with `LinearOrder ι` | `2 * ∑ i ∈ s, ∑ j ∈ s with i < j, cost (p i) (p j) = (s.card : R)^2 - normSq (∑ i ∈ s, p i)` |
| `*_real` | `ℝ` / `ℍ[ℝ]` | specialisations of all of the above to genuine SU(2) |

Definitions: `S2`, `Scoarse`, `residual u v := 2 * u - v - 1`, `Sf2`, `Sh2`, `D3`, `cost p q := 1 - (p * star q).re`,
`qsum`, `sumOn`, `pairs` (mirroring the `Rat` file), with `qsum_eq_sum` and `sumOn_eq_sum` linking them to `List.sum`.

## Notes

- `LinearOrderedCommRing` / `LinearOrderedField` are expressed in the current Mathlib form
  `[CommRing R] [LinearOrder R] [IsStrictOrderedRing R]` (resp. `[Field K] …`).
- `D3_certificate` needs only `3 ≠ 0`; characteristic 2 is not excluded.
- `D3_nonneg` uses only the upper bounds `a, b, c ≤ 1`. The lower bounds `-1 ≤ a, b, c` in the `Rat` file are not needed.
- The edge-star identity holds over any commutative ring, not only `ℝ`.
- `edge_star_finset` and the `*_real` corollaries are additions beyond the seven required names.
