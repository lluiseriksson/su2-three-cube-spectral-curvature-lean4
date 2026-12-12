#!/bin/bash
# Re-verifies all three Lean layers from the copies in this directory. Lean 4.36.0 + Mathlib v4.36.0.
set -u
HERE="$(cd "$(dirname "$0")" && pwd)"
LOG="$HERE/../logs"
mkdir -p "$LOG"
cd "$HERE/m4-3cube-lean"
{ lean --version; lake --version; } > "$LOG/lean_versions.log" 2>&1
lake build > "$LOG/threecube_build.log" 2>&1; echo "EXIT=$?" >> "$LOG/threecube_build.log"
lake env lean Audit.lean > "$LOG/threecube_axioms.log" 2>&1; echo "EXIT=$?" >> "$LOG/threecube_axioms.log"
lake env lean "$HERE/m4-reallift/RealLift.lean" > "$LOG/reallift.log" 2>&1; echo "EXIT=$?" >> "$LOG/reallift.log"
cd "$HERE/m4-lean-cert"
lean M4SpectralShadows.lean > "$LOG/m4spectralshadows.log" 2>&1; echo "EXIT=$?" >> "$LOG/m4spectralshadows.log"
grep -rnE '\bsorry\b|\badmit\b|native_decide|^\s*axiom\s' "$HERE"/m4-3cube-lean/ThreeCube "$HERE"/m4-3cube-lean/*.lean "$HERE"/m4-reallift/RealLift.lean "$HERE"/m4-lean-cert/M4SpectralShadows.lean > "$LOG/forbidden_tokens.log" 2>&1; echo "GREP_EXIT=$? (1 = no matches)" >> "$LOG/forbidden_tokens.log"
echo DONE
