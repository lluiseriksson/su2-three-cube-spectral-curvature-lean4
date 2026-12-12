import Init

/-!
Exact spectral shadows, in standalone Lean. All finite tests use kernel reduction.
-/

namespace M4

/-! ## Closed walks on the integer lattice -/

namespace Walk

abbrev Step (d : Nat) := Fin (2*d)
variable {d : Nat}

/-- The two signs of axis i are 2*i and 2*i+1. -/
def axis (s : Step d) := s.val / 2

def inverse (s t : Step d) : Bool :=
  axis s == axis t && s.val != t.val

/-- Cancel one inverse anywhere in the remaining multiset of steps.
This tests abelian closure, independently of the cyclic word reduction. -/
def removeInverse (s : Step d) : List (Step d) → Option (List (Step d))
  | [] => none
  | t :: ts => if inverse s t then some ts else (removeInverse s ts).map (t :: ·)

def update (s : Step d) (pending : List (Step d)) : List (Step d) :=
  match removeInverse s pending with
  | none => s :: pending
  | some rest => rest

def push (stack : List (Step d)) (s : Step d) : List (Step d) :=
  match stack with
  | [] => [s]
  | t :: ts => if inverse s t then ts else s :: stack

def strip : Nat → List (Step d) → List (Step d)
  | 0, w => w
  | _+1, [] => []
  | n+1, s :: ss =>
    match ss.reverse with
    | [] => [s]
    | t :: ts => if inverse s t then strip n ts.reverse else s :: ss

/-- Stack cancellation first, then cancellation across the cut of the cycle.
The fuel bounds the number of pairs that can be removed across the cut. -/
def cyclicReduce (w : List (Step d)) :=
  strip (w.length / 2) (w.foldl push []).reverse

structure Counts where
  trivial : Nat
  plaquette : Nat
  rectangle : Nat
  chair : Nat
  twisted : Nat
  other : Nat
  deriving DecidableEq, Repr

def Counts.total (h : Counts) :=
  h.trivial + h.plaquette + h.rectangle + h.chair + h.twisted + h.other

def empty : Counts := ⟨0,0,0,0,0,0⟩

def plus (a b : Counts) : Counts :=
  ⟨a.trivial+b.trivial, a.plaquette+b.plaquette, a.rectangle+b.rectangle,
   a.chair+b.chair, a.twisted+b.twisted, a.other+b.other⟩

/-- Classify a closed word of length four or six. With three axes each
appears twice, once in each sign. A chair has one antipodal inverse pair
and a twisted hexagon has three. The last bin records every unmatched case. -/
def classify (w : List (Step d)) : Counts :=
  match cyclicReduce w with
  | [] => ⟨1,0,0,0,0,0⟩
  | [_,_,_,_] => ⟨0,1,0,0,0,0⟩
  | [a,b,c,e,f,g] =>
    match ([a,b,c,e,f,g].map axis).eraseDups.length with
    | 2 => ⟨0,0,1,0,0,0⟩
    | 3 =>
      match (inverse a e).toNat + (inverse b f).toNat + (inverse c g).toNat with
      | 1 => ⟨0,0,0,1,0,0⟩
      | 3 => ⟨0,0,0,0,1,0⟩
      | _ => ⟨0,0,0,0,0,1⟩
    | _ => ⟨0,0,0,0,0,1⟩
  | _ => ⟨0,0,0,0,0,1⟩

def opposite (s : Step d) : Step d :=
  if h : s.val % 2 = 0 then ⟨s.val+1, by omega⟩ else ⟨s.val-1, by omega⟩

/-- Unmatched letters represent the displacement in the free abelian group.
Each additional step removes at most one. A branch with more unmatched
letters than steps left therefore has no closed completion. -/
def enumerate : Nat → List (Step d) → List (Step d) → Counts
  | 0, w, [] => classify w
  | 0, _, _ :: _ => empty
  | 1, w, [s] => classify (opposite s :: w)
  | 1, _, _ => empty
  | n+2, w, pending =>
    if pending.length > n+2 then empty else
    (List.finRange (2*d)).foldr
      (fun s acc => plus (enumerate (n+1) (s :: w) (update s pending)) acc) empty

def census (d k : Nat) := enumerate (d := d) k [] []

section Correctness

-- Use the direct decidable equality on Fin for the multiset counts.
local instance {n : Nat} : DecidableEq (Fin n) := instDecidableEqFin n
local instance {n : Nat} : BEq (Fin n) := ⟨fun a b => decide (a = b)⟩
local instance {n : Nat} : LawfulBEq (Fin n) where
  eq_of_beq := of_decide_eq_true
  rfl := decide_eq_true rfl

local instance : LawfulBEq Nat where
  eq_of_beq := of_decide_eq_true
  rfl := decide_eq_true rfl

/-! ### Correctness of the search

The reference search branches over every letter at every depth. Its only
closure test compares the multiplicities of each step and its opposite.
The next lemmas justify both pruning and the forced final letter.
-/

def Closed (w : List (Step d)) := ∀ s : Step d, w.count s = w.count (opposite s)

instance (w : List (Step d)) : Decidable (Closed w) := by
  unfold Closed
  infer_instance

def exhaustive : Nat → List (Step d) → Counts
  | 0, w => if Closed w then classify w else empty
  | n+1, w => (List.finRange (2*d)).foldr
      (fun s acc => plus (exhaustive n (s :: w)) acc) empty

theorem inverse_iff (s t : Step d) : inverse s t = true ↔ t = opposite s := by
  simp only [inverse, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, axis, opposite, Fin.ext_iff]
  split <;> simp only <;> constructor <;> intro hst
  · omega
  · constructor <;> omega
  · omega
  · constructor <;> omega

theorem flip_eq (s t : Step d) : opposite s = t ↔ s = opposite t := by
  rw [← inverse_iff, eq_comm, ← inverse_iff]
  simp only [inverse, Bool.and_eq_true, beq_iff_eq, bne_iff_ne]
  exact and_congr eq_comm ne_comm

theorem flip_ne (s : Step d) : s ≠ opposite s := by
  intro h
  have inv := (inverse_iff s s).mpr h
  simp only [inverse, Bool.and_eq_true, bne_iff_ne] at inv
  exact inv.2 rfl

theorem remove_none (s : Step d) (p : List (Step d)) :
    removeInverse s p = none ↔ opposite s ∉ p := by
  induction p with
  | nil => simp [removeInverse]
  | cons t ts ih =>
    simp only [removeInverse, inverse_iff, List.mem_cons]
    rw [show opposite s = t ↔ t = opposite s from eq_comm]
    split <;> simp_all

theorem remove_some (s : Step d) (p r : List (Step d)) (h : removeInverse s p = some r) :
    p.Perm (opposite s :: r) := by
  induction p generalizing r with
  | nil => simp [removeInverse] at h
  | cons t ts ih =>
    simp only [removeInverse, inverse_iff] at h
    split at h
    · simp_all
    · cases e : removeInverse s ts with
      | none => simp [e] at h
      | some u =>
        simp only [e, Option.map_some, Option.some.injEq] at h
        subst r
        exact ((ih u e).cons t).trans (.swap _ _ _)

/-- No cancellations remain, and each signed coordinate is preserved. -/
def Represents (w p : List (Step d)) : Prop :=
  (∀ t ∈ p, opposite t ∉ p) ∧
  ∀ t, w.count t + p.count (opposite t) = w.count (opposite t) + p.count t

theorem update_correct (s : Step d) {w p : List (Step d)} (h : Represents w p) :
    Represents (s :: w) (update s p) := by
  unfold update
  cases e : removeInverse s p with
  | none =>
    have absent := (remove_none s p).mp e
    constructor
    · intro t ht
      simp only [List.mem_cons] at ht ⊢
      rcases ht with rfl | ht
      · exact fun he => he.elim (Ne.symm (flip_ne _)) absent
      · exact fun he => he.elim (fun eq => absent ((flip_eq _ _).mp eq ▸ ht)) (h.1 t ht)
    · intro t
      have eq := h.2 t
      simp only [List.count_cons]
      omega
  | some r =>
    have perm := remove_some s p r e
    constructor
    · intro t ht ho
      exact h.1 t (perm.mem_iff.mpr (.tail _ ht)) (perm.mem_iff.mpr (.tail _ ho))
    · intro t
      have eq := h.2 t
      rw [perm.count_eq, perm.count_eq] at eq
      simp only [List.count_cons, beq_iff_eq, flip_eq s,
        show opposite (opposite t) = t from (flip_eq _ _).mpr rfl] at eq ⊢
      omega

theorem closed_iff {w p : List (Step d)} (h : Represents w p) : Closed w ↔ p = [] := by
  constructor
  · intro hc
    cases p with
    | nil => rfl
    | cons s ss =>
      have eq := h.2 s
      rw [hc s, List.count_eq_zero.mpr (h.1 s List.mem_cons_self), List.count_cons_self] at eq
      omega
  · rintro rfl s
    simpa using h.2 s

def search : Nat → List (Step d) → List (Step d) → Counts
  | 0, w, p => if p = [] then classify w else empty
  | n+1, w, p => (List.finRange (2*d)).foldr
      (fun s acc => plus (search n (s :: w) (update s p)) acc) empty

theorem search_correct (n : Nat) (w p : List (Step d)) (h : Represents w p) :
    search n w p = exhaustive n w := by
  induction n generalizing w p with
  | zero => simp only [search, exhaustive, closed_iff h]
  | succ n ih =>
    rw [search, exhaustive]
    simp only [fun s => ih (s :: w) _ (update_correct s h)]

theorem plus_empty (x : Counts) : plus empty x = x ∧ plus x empty = x := by
  cases x
  simp [plus, empty]

theorem zero_fold (l : List (Step d)) :
    l.foldr (fun _ acc => plus empty acc) empty = empty := by
  induction l with
  | nil => rfl
  | cons _ l ih => rw [List.foldr_cons, ih]; rfl

theorem too_far (n : Nat) (w p : List (Step d)) (h : n < p.length) :
    search n w p = empty := by
  induction n generalizing w p with
  | zero =>
    have hn : p ≠ [] := by intro he; simp [he] at h
    simp [search, hn]
  | succ n ih =>
    have drop (s : Step d) : n < (update s p).length := by
      unfold update
      cases he : removeInverse s p with
      | none => simp only [List.length_cons]; omega
      | some r =>
        have len := (remove_some s p r he).length_eq
        rw [List.length_cons] at len
        rw [len] at h
        exact Nat.lt_of_succ_lt_succ h
    rw [search]
    simp only [fun s => ih (s :: w) _ (drop s), zero_fold]

/-- `(List.finRange n).Nodup`, proved inline (core v4.29 has no `List.nodup_finRange`). -/
theorem finRange_nodup (n : Nat) : (List.finRange n).Nodup := by
  rw [List.Nodup, List.pairwise_iff_getElem]
  intro i j hi hj hij
  simp only [List.getElem_finRange, ne_eq, Fin.ext_iff, Fin.val_cast]
  omega

theorem unique_fold (f : Step d → Counts) (s : Step d) (l : List (Step d)) (h : l.Nodup) :
    l.foldr (fun t acc => plus (if t = s then f t else empty) acc) empty =
      if s ∈ l then f s else empty := by
  induction l with
  | nil => simp
  | cons t l ih =>
    obtain ⟨absent, nd⟩ := List.nodup_cons.mp h
    rw [List.foldr_cons, ih nd]
    by_cases he : t = s
    · subst t
      simp [absent, (plus_empty _).2]
    · simp [he, Ne.symm he, (plus_empty _).1]

theorem last_letter (w p : List (Step d)) : enumerate 1 w p = search 1 w p := by
  cases p with
  | nil =>
    rw [search]
    simp only [update, removeInverse, search, List.cons_ne_nil, ↓reduceIte, zero_fold]
    rfl
  | cons s p =>
    cases p with
    | nil =>
      have step (t : Step d) :
          search 0 (t :: w) (update t [s]) = if t = opposite s then classify (t :: w) else empty := by
        simp only [search, update, removeInverse, inverse_iff, ← flip_eq t s, eq_comm (a := opposite t)]
        by_cases he : s = opposite t <;> simp only [he, ↓reduceIte] <;> rfl
      rw [search]
      simp only [step]
      rw [unique_fold (fun t => classify (t :: w)) _ _ (finRange_nodup _),
        ite_eq_left (List.mem_finRange _)]
      rfl
    | cons t p =>
      rw [too_far (h := by simp)]
      rfl

theorem enumerate_eq (n : Nat) (w p : List (Step d)) : enumerate n w p = search n w p := by
  induction n generalizing w p with
  | zero => cases p <;> rfl
  | succ n ih =>
    cases n with
    | zero => exact last_letter w p
    | succ n =>
      rw [enumerate]
      split
      · exact (too_far _ _ _ (by assumption)).symm
      · rw [search]
        simp only [ih]

theorem census_correct (d k : Nat) : census d k = exhaustive (d := d) k [] := by
  rw [census, enumerate_eq, search_correct]
  simp [Represents]

end Correctness

/-! ### Kernel counts -/

section CountsProofs

set_option maxHeartbeats 3000000

theorem four2 : census 2 4 = ⟨28,8,0,0,0,0⟩ := by decide +kernel
theorem four3 : census 3 4 = ⟨66,24,0,0,0,0⟩ := by decide +kernel
theorem four4 : census 4 4 = ⟨120,48,0,0,0,0⟩ := by decide +kernel

theorem six2 : census 2 6 = ⟨232,144,24,0,0,0⟩ := by decide +kernel
theorem six3 : census 3 6 = ⟨876,720,72,144,48,0⟩ := by decide +kernel

-- Split by the first chosen letter. Each of the eight branches is checked.
def branch (s : Step 4) := enumerate 5 [s] [s]
def slice4 : Counts := ⟨274,252,18,72,24,0⟩
private theorem branch0 : branch 0 = slice4 := by decide +kernel
private theorem branch1 : branch 1 = slice4 := by decide +kernel
private theorem branch2 : branch 2 = slice4 := by decide +kernel
private theorem branch3 : branch 3 = slice4 := by decide +kernel
private theorem branch4 : branch 4 = slice4 := by decide +kernel
private theorem branch5 : branch 5 = slice4 := by decide +kernel
private theorem branch6 : branch 6 = slice4 := by decide +kernel
private theorem branch7 : branch 7 = slice4 := by decide +kernel

theorem six4 : census 4 6 = ⟨2192,2016,144,576,192,0⟩ := by
  have directions : List.finRange (2*4) = [0,1,2,3,4,5,6,7] := by decide +kernel
  rw [census, enumerate, directions]
  simp only [List.length_nil, Nat.not_lt_zero, ↓reduceIte, List.foldr_cons, List.foldr_nil]
  have first (s : Step 4) : enumerate 5 [s] (update s []) = branch s := rfl
  simp only [first, branch0, branch1, branch2, branch3, branch4, branch5, branch6, branch7]
  decide +kernel

end CountsProofs

/-! ### Binomial identities via Pascal recursion -/

def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1, k+1 => binom n k + binom n (k+1)

theorem binom_one (d : Nat) : binom d 1 = d := by
  induction d with
  | zero => rfl
  | succ n ih => rw [binom, ih, binom, Nat.add_comm]

theorem binom_two (d : Nat) : 2 * binom d 2 = d * (d-1) := by
  induction d with
  | zero => rfl
  | succ n ih =>
    rw [binom, binom_one, Nat.mul_add, ih, Nat.add_sub_cancel, Nat.add_mul, Nat.one_mul]
    cases n with
    | zero => rfl
    | succ k =>
      rw [Nat.add_sub_cancel, Nat.mul_add (k+1) k, Nat.mul_one]
      omega

theorem binom_three (d : Nat) : 6 * binom d 3 = d * (d-1) * (d-2) := by
  induction d with
  | zero => rfl
  | succ n ih =>
    rw [binom, Nat.mul_add, ih, Nat.add_sub_cancel, Nat.succ_sub_succ_eq_sub,
       show 6 = 3*2 from rfl, Nat.mul_assoc 3 2, binom_two]
    have h : (n+1)*n*(n-1) = n*(n-1)*(n+1) := by
      rw [Nat.mul_assoc (n+1), Nat.mul_comm (n+1)]
    rw [h]
    cases n with
    | zero => rfl
    | succ n =>
      cases n with
      | zero => rfl
      | succ k =>
        rw [show k+1+1-2 = k from rfl, show k+1+1+1 = k+3 from rfl,
            Nat.mul_add _ k 3, Nat.mul_comm _ 3, Nat.add_comm]

theorem shape_polynomials (d : Nat) (_hd : 2 ≤ d) :
    8 * binom d 2 = 4*d*(d-1) ∧
    48*(2*d-1)*binom d 2 = 24*d*(d-1)*(2*d-1) ∧
    24 * binom d 2 = 12*d*(d-1) ∧
    144 * binom d 3 = 24*d*(d-1)*(d-2) ∧
    48 * binom d 3 = 8*d*(d-1)*(d-2) := by
  have pair (k : Nat) : k*2*binom d 2 = k*d*(d-1) := by
    rw [Nat.mul_assoc, binom_two, Nat.mul_assoc]
  have triple (k : Nat) : k*6*binom d 3 = k*d*(d-1)*(d-2) := by
    rw [Nat.mul_assoc, binom_three, ← Nat.mul_assoc, ← Nat.mul_assoc]
  refine ⟨pair 4, ?_, pair 12, triple 24, triple 8⟩
  rw [Nat.mul_right_comm, ← pair 24]

def prediction (d : Nat) :=
  (8 * binom d 2, 48*(2*d-1)*binom d 2, 24 * binom d 2,
   144 * binom d 3, 48 * binom d 3)

def observed (d : Nat) :=
  let h := census d 6
  ((census d 4).plaquette, h.plaquette, h.rectangle, h.chair, h.twisted)

theorem agreement :
    observed 2 = prediction 2 ∧ observed 3 = prediction 3 ∧ observed 4 = prediction 4 := by
  unfold observed
  rw [four2, four3, four4, six2, six3, six4]
  decide

theorem totals :
    (census 2 4).total = 36 ∧ (census 3 4).total = 90 ∧ (census 4 4).total = 168 ∧
    (census 2 6).total = 400 ∧ (census 3 6).total = 1860 ∧ (census 4 6).total = 5120 := by
  rw [four2, four3, four4, six2, six3, six4]
  decide

/-! ### Axiom audit for the walk proofs -/

#print axioms inverse_iff
#print axioms flip_eq
#print axioms flip_ne
#print axioms remove_none
#print axioms remove_some
#print axioms update_correct
#print axioms closed_iff
#print axioms search_correct
#print axioms plus_empty
#print axioms zero_fold
#print axioms too_far
#print axioms unique_fold
#print axioms last_letter
#print axioms enumerate_eq
#print axioms finRange_nodup
#print axioms census_correct
#print axioms four2
#print axioms four3
#print axioms four4
#print axioms six2
#print axioms six3
#print axioms branch0
#print axioms branch1
#print axioms branch2
#print axioms branch3
#print axioms branch4
#print axioms branch5
#print axioms branch6
#print axioms branch7
#print axioms six4
#print axioms binom_one
#print axioms binom_two
#print axioms binom_three
#print axioms shape_polynomials
#print axioms agreement
#print axioms totals

end Walk

/-! ## Quaternion algebra and edge stars -/

structure Quat (R : Type) where
  w : R
  x : R
  y : R
  z : R

abbrev Q := Quat Rat

def qmul (a b : Q) : Q :=
  ⟨a.w*b.w - a.x*b.x - a.y*b.y - a.z*b.z,
   a.w*b.x + a.x*b.w + a.y*b.z - a.z*b.y,
   a.w*b.y - a.x*b.z + a.y*b.w + a.z*b.x,
   a.w*b.z + a.x*b.y - a.y*b.x + a.z*b.w⟩

def qconj (a : Q) : Q := ⟨a.w, -a.x, -a.y, -a.z⟩
def qdot (a b : Q) := a.w*b.w + a.x*b.x + a.y*b.y + a.z*b.z
def vectorSq (a : Q) := a.x^2 + a.y^2 + a.z^2
def qnormSq (a : Q) := a.w^2 + vectorSq a

def qadd (a b : Q) : Q := ⟨a.w+b.w, a.x+b.x, a.y+b.y, a.z+b.z⟩
def qzero : Q := ⟨0,0,0,0⟩

theorem qnormSq_mul (a b : Q) : qnormSq (qmul a b) = qnormSq a * qnormSq b := by
  simp only [qnormSq, vectorSq, qmul]
  grind

theorem dot_mul_right (a b c : Q) : qdot (qmul a b) c = qdot a (qmul c (qconj b)) := by
  simp only [qdot, qmul, qconj]
  grind

theorem dot_mul_left (a b c : Q) : qdot (qmul a b) c = qdot b (qmul (qconj a) c) := by
  simp only [qdot, qmul, qconj]
  grind

theorem scalar_mul_conj (a b : Q) : (qmul a (qconj b)).w = qdot a b := by
  simp only [qdot, qmul, qconj]
  grind

theorem rat_sq_nonneg (a : Rat) : 0 ≤ a^2 := by
  rcases Rat.nonneg_total a with h | h
  · exact Rat.pow_nonneg h
  · rw [show a^2 = (-a)^2 by grind]
    exact Rat.pow_nonneg h

theorem vector_nonneg (a : Q) : 0 ≤ vectorSq a :=
  Rat.add_nonneg (Rat.add_nonneg (rat_sq_nonneg _) (rat_sq_nonneg _)) (rat_sq_nonneg _)

theorem qnormSq_nonneg (a : Q) : 0 ≤ qnormSq a :=
  Rat.add_nonneg (rat_sq_nonneg _) (vector_nonneg _)

theorem qnormSq_add (a b : Q) :
    qnormSq (qadd a b) = qnormSq a + 2*qdot a b + qnormSq b := by
  simp only [qnormSq, vectorSq, qdot, qadd]
  grind

def qsum : List Q → Q
  | [] => qzero
  | p :: ps => qadd p (qsum ps)

/-- Sum over positions, preserving multiplicities even for equal values. -/
def sumOn {A : Type} (f : A → Rat) : List A → Rat
  | [] => 0
  | p :: ps => f p + sumOn f ps

/-- Sum over i < j, taking each head against its entire tail. -/
def pairs {A : Type} (f : A → A → Rat) : List A → Rat
  | [] => 0
  | p :: ps => sumOn (f p) ps + pairs f ps

def cost (p q : Q) := 1 - (qmul p (qconj q)).w
def deviation (m : Rat) (ps : List Q) := sumOn (fun p => p.w - m) ps

theorem cost_row (p : Q) (ps : List Q) :
    sumOn (cost p) ps = (ps.length : Rat) - qdot p (qsum ps) := by
  induction ps with
  | nil => simp only [sumOn, List.length_nil, qsum, qzero, qdot]; grind
  | cons q qs ih =>
    rw [sumOn, ih, cost, scalar_mul_conj, qsum, List.length_cons, Rat.natCast_add]
    simp only [qdot, qadd]
    grind

theorem edge_star (ps : List Q) (unit : ∀ p ∈ ps, qnormSq p = 1) :
    2 * pairs cost ps = (ps.length : Rat)^2 - qnormSq (qsum ps) := by
  induction ps with
  | nil => decide +kernel
  | cons p ps ih =>
    have hp := unit p List.mem_cons_self
    have ht := ih (fun q h => unit q (List.mem_cons_of_mem _ h))
    rw [pairs, cost_row, qsum, qnormSq_add, hp, List.length_cons, Rat.natCast_add]
    grind

theorem scalar_sum (ps : List Q) (m : Rat) :
    (qsum ps).w = deviation m ps + (ps.length : Rat)*m := by
  unfold deviation
  induction ps with
  | nil => simp only [qsum, qzero, sumOn, List.length_nil]; grind
  | cons p ps ih =>
    simp only [qsum, qadd, sumOn, List.length_cons, Rat.natCast_add, ih]
    grind

theorem edge_star_centered (ps : List Q) (m : Rat) (unit : ∀ p ∈ ps, qnormSq p = 1) :
    2 * pairs cost ps =
      (ps.length : Rat)^2 * (1-m^2) - (deviation m ps)^2 -
        2*(ps.length : Rat)*m*deviation m ps - vectorSq (qsum ps) := by
  rw [edge_star ps unit, qnormSq, scalar_sum ps m]
  grind

/-- The label identifies the transverse direction, ignoring its sign. -/
abbrev Star := List (Nat × Q)

def rectCost (a b : Nat × Q) := if a.1 = b.1 then cost a.2 b.2 else 0
def chairCost (a b : Nat × Q) := if a.1 = b.1 then 0 else cost a.2 b.2

theorem row_split (a : Nat × Q) (s : Star) :
    sumOn (rectCost a) s + sumOn (chairCost a) s = sumOn (cost a.2) (s.map Prod.snd) := by
  induction s with
  | nil => exact Rat.add_zero _
  | cons b s ih =>
    simp only [List.map_cons, sumOn]
    rw [Rat.add_assoc, ← Rat.add_assoc (sumOn (rectCost a) s), Rat.add_comm (sumOn (rectCost a) s),
        Rat.add_assoc (chairCost a b), ih, ← Rat.add_assoc]
    unfold rectCost chairCost
    split <;> grind

theorem pair_split (s : Star) :
    pairs rectCost s + pairs chairCost s = pairs cost (s.map Prod.snd) := by
  induction s with
  | nil => decide +kernel
  | cons a s ih =>
    simp only [List.map_cons, pairs]
    rw [← ih, ← row_split]
    grind

def R_rect := sumOn (pairs rectCost)
def R_chair := sumOn (pairs chairCost)
def delta (m : Rat) (s : Star) := deviation m (s.map Prod.snd)
/-- Squared norm of the sum of the imaginary components, i.e. of D*F. -/
def divergenceSq (s : Star) := vectorSq (qsum (s.map Prod.snd))
def defect (m : Rat) (s : Star) := (delta m s)^2 + divergenceSq s

theorem defect_nonneg (m : Rat) (edges : List Star) : 0 ≤ sumOn (defect m) edges := by
  induction edges with
  | nil => exact Rat.le_refl
  | cons s es ih =>
    exact Rat.add_nonneg (Rat.add_nonneg (rat_sq_nonneg _) (vector_nonneg _)) ih

/-- All edge stars have the same size k. -/
def Regular (k : Nat) (edges : List Star) : Prop :=
  ∀ s ∈ edges, s.length = k ∧ ∀ p ∈ s.map Prod.snd, qnormSq p = 1

theorem sum_stars (k : Nat) (m : Rat) (edges : List Star) (h : Regular k edges) :
    2 * (R_rect edges + R_chair edges) =
      (edges.length : Rat)*k^2*(1-m^2) - sumOn (defect m) edges -
        2*k*m*sumOn (delta m) edges := by
  unfold R_rect R_chair
  induction edges with
  | nil => simp only [sumOn, List.length_nil]; grind
  | cons s es ih =>
    obtain ⟨len, unit⟩ := h s List.mem_cons_self
    have tail := ih (fun t ht => h t (List.mem_cons_of_mem _ ht))
    have head := edge_star_centered (s.map Prod.snd) m unit
    rw [List.length_map, len, ← pair_split] at head
    simp only [sumOn, List.length_cons, Rat.natCast_add]
    change 2*(pairs rectCost s + pairs chairCost s) =
      (k : Rat)^2*(1-m^2) - (delta m s)^2 - 2*k*m*delta m s - divergenceSq s at head
    rw [defect]
    grind

def envelope (d N : Nat) (m : Rat) : Rat :=
  2 * (d : Rat) * ((d : Rat)-1)^2 * N * (1-m^2)

/-- There are d*N edges and two incident plaquettes per transverse axis.
Only the sum of deviations over all the stars is required to vanish. -/
theorem edgeStar_global_identity (d N : Nat) (hd : 1 ≤ d) (m : Rat) (edges : List Star)
    (size : edges.length = d*N) (stars : Regular (2*(d-1)) edges)
    (centered : sumOn (delta m) edges = 0) :
    R_rect edges + R_chair edges = envelope d N m - (1/2)*sumOn (defect m) edges ∧
    R_rect edges + R_chair edges ≤ envelope d N m := by
  have cast : ((d-1 : Nat) : Rat) = (d : Rat)-1 := by
    have t := Rat.natCast_add (d-1) 1
    rw [Nat.sub_add_cancel hd] at t
    grind
  have h := sum_stars _ m edges stars
  rw [size, Rat.natCast_mul, Rat.natCast_mul, cast, centered] at h
  have eq : R_rect edges + R_chair edges = envelope d N m - (1/2)*sumOn (defect m) edges := by
    unfold envelope
    grind
  refine ⟨eq, ?_⟩
  rw [eq, Rat.le_iff_sub_nonneg, show ∀ a b : Rat, a - (a - b) = b by intros; grind]
  exact Rat.mul_nonneg (by decide +kernel) (defect_nonneg m edges)

/-! ## The two-line block -/

def S2 (a b c d : Q) :=
  (1 - (qmul a b).w) + (1 - (qmul (qmul a b) (qconj (qmul c d))).w) +
  (1 - c.w) + (1 - d.w)

def Scoarse (c d : Q) := 1 - (qmul c d).w

/-- 2u - v - 1, with 1 the scalar quaternion. -/
def residual (u v : Q) : Q :=
  ⟨2*u.w-v.w-1, 2*u.x-v.x, 2*u.y-v.y, 2*u.z-v.z⟩

theorem residual_norm (u v : Q) :
    qnormSq (residual u v) =
      4*qnormSq u + qnormSq v + 1 - 4*qdot u v - 4*u.w + 2*v.w := by
  simp only [qnormSq, vectorSq, residual, qdot]
  grind

theorem dot_factor (c d : Q) : qdot c (qmul c d) = qnormSq c * d.w := by
  simp only [qdot, qmul, qnormSq, vectorSq]
  grind

theorem twoLine_block_identity (a b c d : Q)
    (ha : qnormSq a = 1) (hb : qnormSq b = 1)
    (hc : qnormSq c = 1) (hd : qnormSq d = 1) :
    4 * (S2 a b c d - Scoarse c d) =
      qnormSq (residual (qmul a b) (qmul c d)) + qnormSq (residual c (qmul c d)) := by
  unfold S2 Scoarse
  rw [scalar_mul_conj, residual_norm, residual_norm, dot_factor, qnormSq_mul, qnormSq_mul,
      ha, hb, hc, hd]
  grind

theorem twoLine_block_bound (a b c d : Q)
    (ha : qnormSq a = 1) (hb : qnormSq b = 1)
    (hc : qnormSq c = 1) (hd : qnormSq d = 1) :
    Scoarse c d ≤ S2 a b c d := by
  rw [Rat.le_iff_sub_nonneg]
  apply Rat.le_of_mul_le_mul_left (c := 4) _ (by decide +kernel)
  rw [Rat.mul_zero, twoLine_block_identity a b c d ha hb hc hd]
  exact Rat.add_nonneg (qnormSq_nonneg _) (qnormSq_nonneg _)

/-! ## Constant-flux spectral transition -/

def D3 (a b c : Rat) :=
  2/3*((a-b)^2 + (b-c)^2 + (c-a)^2) + 4*(a*b*c - ((a+b+c)/3)^3)

/-- Set u = 1-a, v = 1-b and w = 1-c. The gap is four times
the difference between the cube of their mean and their product. -/
theorem D3_certificate (a b c : Rat) :
    D3 a b c =
      let u := 1-a
      let v := 1-b
      let w := 1-c
      (1/27)*((4*(u+v)+w)*(u+v-2*w)^2 + 27*w*(u-v)^2) := by
  unfold D3
  grind

theorem D3_nonneg (a b c : Rat)
    (ha : -1 ≤ a ∧ a ≤ 1) (hb : -1 ≤ b ∧ b ≤ 1) (hc : -1 ≤ c ∧ c ≤ 1) :
    0 ≤ D3 a b c := by
  have u := (Rat.le_iff_sub_nonneg _ _).mp ha.2
  have v := (Rat.le_iff_sub_nonneg _ _).mp hb.2
  have w := (Rat.le_iff_sub_nonneg _ _).mp hc.2
  rw [D3_certificate]
  exact Rat.mul_nonneg (by decide +kernel) (Rat.add_nonneg
    (Rat.mul_nonneg (Rat.add_nonneg (Rat.mul_nonneg (by decide +kernel)
      (Rat.add_nonneg u v)) w) (rat_sq_nonneg _))
    (Rat.mul_nonneg (Rat.mul_nonneg (by decide +kernel) w) (rat_sq_nonneg _)))

def mean4 (c01 c02 c03 c12 c13 c23 : Rat) :=
  (c01+c02+c03+c12+c13+c23)/6

/-- Each of the four directions sees two copies of each incident plane. -/
def c_var4 (c01 c02 c03 c12 c13 c23 : Rat) :=
  let m := mean4 c01 c02 c03 c12 c13 c23
  (2*(c01+c02+c03)-6*m)^2 + (2*(c01+c12+c13)-6*m)^2 +
  (2*(c02+c12+c23)-6*m)^2 + (2*(c03+c13+c23)-6*m)^2

def p_cubes (c01 c02 c03 c12 c13 c23 : Rat) :=
  c01*c02*c12 + c01*c03*c13 + c02*c03*c23 + c12*c13*c23

def D4 (c01 c02 c03 c12 c13 c23 : Rat) :=
  (1/2)*c_var4 c01 c02 c03 c12 c13 c23 +
    4*(p_cubes c01 c02 c03 c12 c13 c23 - 4*(mean4 c01 c02 c03 c12 c13 c23)^3)

theorem self_dual (m α β γ : Rat) (h : α + β + γ = 0) :
    mean4 (m+α) (m+β) (m+γ) (m+γ) (m+β) (m+α) = m ∧
    c_var4 (m+α) (m+β) (m+γ) (m+γ) (m+β) (m+α) = 0 ∧
    D4 (m+α) (m+β) (m+γ) (m+γ) (m+β) (m+α) =
      16 * (-m/2 * (α^2 + β^2 + γ^2) + α*β*γ) := by
  have hm : mean4 (m+α) (m+β) (m+γ) (m+γ) (m+β) (m+α) = m := by
    unfold mean4
    grind
  have hv : c_var4 (m+α) (m+β) (m+γ) (m+γ) (m+β) (m+α) = 0 := by
    simp only [c_var4, hm]
    grind
  refine ⟨hm, hv, ?_⟩
  rw [D4, hv, hm, p_cubes]
  grind

/-- Constant Z2 flux through the complementary planes 01 and 23 (self-dual only in the
sense c_{mu nu} = c_{dual}); NOT an instanton (not localized, no topological charge).
D4 is a proxy polynomial: negativity shows the d = 3 certificate does not lift to d = 4. -/
theorem constant_Z2_flux_D4_neg :
    mean4 (-1) 1 1 1 1 (-1) = 1/3 ∧ c_var4 (-1) 1 1 1 1 (-1) = 0 ∧
    D4 (-1) 1 1 1 1 (-1) = -448/27 ∧ D4 (-1) 1 1 1 1 (-1) < 0 := by
  decide +kernel

/-! ## Linearized cube -/

def Sf2 (a b c d x : Rat) :=
  a^2 + b^2 + c^2 + d^2 + (x-c)^2 + (a+d-b-x)^2

def Sh2 (a b c d x : Rat) :=
  (b+x)^2 + (a+d-c)^2 + (x-d)^2 + (a-b-c)^2

theorem cube_divergence (a b c d x : Rat) :
    2 * Sf2 a b c d x - Sh2 a b c d x =
      (a+c-x)^2 + (b-d)^2 + (a+c-x-b+d)^2 := by
  unfold Sf2 Sh2
  grind

theorem cube_bound (a b c d x : Rat) : Sh2 a b c d x ≤ 2 * Sf2 a b c d x := by
  rw [Rat.le_iff_sub_nonneg, cube_divergence]
  exact Rat.add_nonneg (Rat.add_nonneg (rat_sq_nonneg _) (rat_sq_nonneg _)) (rat_sq_nonneg _)

/-! ## Axiom audit for rational arithmetic and all algebraic proofs -/

#print axioms Rat.add
#print axioms Rat.mul
#print axioms qnormSq_mul
#print axioms dot_mul_right
#print axioms dot_mul_left
#print axioms scalar_mul_conj
#print axioms rat_sq_nonneg
#print axioms vector_nonneg
#print axioms qnormSq_nonneg
#print axioms qnormSq_add
#print axioms cost_row
#print axioms edge_star
#print axioms scalar_sum
#print axioms edge_star_centered
#print axioms row_split
#print axioms pair_split
#print axioms defect_nonneg
#print axioms sum_stars
#print axioms edgeStar_global_identity
#print axioms residual_norm
#print axioms dot_factor
#print axioms twoLine_block_identity
#print axioms twoLine_block_bound
#print axioms D3_certificate
#print axioms D3_nonneg
#print axioms self_dual
#print axioms constant_Z2_flux_D4_neg
#print axioms cube_divergence
#print axioms cube_bound

end M4
