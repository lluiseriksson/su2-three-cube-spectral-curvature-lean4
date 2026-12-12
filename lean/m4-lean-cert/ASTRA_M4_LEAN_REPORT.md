# M4 Spectral Shadows

`M4SpectralShadows.lean` imports only `Init`. It uses exact natural counts and rational arithmetic throughout.

## Verification

**Passed with exit code 0, zero warnings and zero errors** on Lean 4.36.0 (commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`). Reproduce with `lean M4SpectralShadows.lean` in this directory.

All 62 named theorems have matching `#print axioms` output, including the eight private branch proofs. The source contains no `sorry`, `admit`, `native_decide` or custom axioms. The audit contains neither `sorryAx` nor `Lean.ofReduceBool`.

All 35 walk and counting theorems use at most `propext` and `Quot.sound`. The 27 rational theorems also depend on `Classical.choice`. The file checks `Rat.add` and `Rat.mul` separately to show that Lean 4.36.0 already uses this axiom in both operations.

## Closed walks

| Dimension | Length | Closed | Trivial | Plaquette¹ | Rectangle | Chair | Twisted | Other |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 2 | 4 | 36 | 28 | 8 | 0 | 0 | 0 | 0 |
| 3 | 4 | 90 | 66 | 24 | 0 | 0 | 0 | 0 |
| 4 | 4 | 168 | 120 | 48 | 0 | 0 | 0 | 0 |
| 2 | 6 | 400 | 232 | 144 | 24 | 0 | 0 | 0 |
| 3 | 6 | 1,860 | 876 | 720 | 72 | 144 | 48 | 0 |
| 4 | 6 | 5,120 | 2,192 | 2,016 | 144 | 576 | 192 | 0 |

¹ At length six this column counts decorated plaquettes. Each rooted, oriented word counts separately. Cyclic reduction determines its shape.

`M4.Walk.census_correct` proves that the optimized count equals an exhaustive traversal of `Fin (2*d)` words for every dimension and length. Closure means each letter occurs as often as its opposite. Kernel reduction checks all six rows, splitting the 4D length-six case into eight branches. `shape_polynomials` proves the five binomial-to-polynomial identities for every d ≥ 2 by Pascal recursion. `agreement` links the formulas to the enumerations in dimensions 2, 3 and 4.

## Rational identities

- **Edge stars.** `edge_star` and `edge_star_centered` hold for arbitrary lists of unit quaternions. `global_eom` uses dN stars of size 2(d−1) with zero total scalar deviation. Equal transverse-axis labels select rectangles and unequal labels select chairs. The gap below the bound is exactly half the summed scalar and vector squared defects.
- **Block averaging.** `balaban_identity` writes four times the action gap as two squared quaternion norms. `balaban_bound` uses only the four unit hypotheses.
- **Spectral transition.** `D3_certificate` and `D3_nonneg` prove nonnegativity by a weighted sum of squares in the variables 1−cᵢ. `self_dual` gives the mean, zero variance and the reduced cubic on the dual-pair subspace. `instanton` checks the mean 1/3, zero variance and D₄ = −448/27 < 0 in plane order 01, 02, 03, 12, 13, 23.
- **Linearized cube.** `cube_divergence` gives the three-square decomposition of 2 Sf2 − Sh2. `cube_bound` proves the inequality for all five rational inputs.
