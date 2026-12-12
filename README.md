# ARR-2026-4A9TXTTCS18BWV2A v1 — Verification & Artifact Summary

- **Canonical PDF SHA-256:** `d753b1cd9f2b3ff21e0730a4b20710393a6e86e3394d596348828fe9695abe20`
- **GitHub MIT Repository (`v1.0.0`):** https://github.com/lluiseriksson/su2-three-cube-spectral-curvature-lean4
- **Lean 4.36.0:** `ThreeCube` (110/110 clean axioms), `RealLift_v436.lean` (16/16 clean axioms), `M4SpectralShadows.lean` (Init-only, 63/63 clean axioms); 0 `sorry`/`admit`/`native_decide`/custom axioms.
- **Zero-Float Exact Python:** `src/python/verify_zero_float.py` 144/144 PASS, `AST=(0,0,0)`; `pytest -W error tests/` 36/36 PASS.
- **Independent Blind Audits:** Google/gemini-4-neon (7.50/10 primary, 8.50/10 independent secondary, 0 UMOs).
- **Scope Honesty:** Finite-lattice gauge-theory inequalities only; continuum limit, mass gap, and Clay Yang-Mills remain OPEN.
