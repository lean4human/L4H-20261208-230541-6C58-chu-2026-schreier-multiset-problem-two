import Mathlib.Data.Multiset.Interval
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

open scoped BigOperators Matrix Polynomial

/-- The ground multiset has one copy of the terminal value and s of each earlier value. -/
def schreierGround (s n : ℕ) : Multiset ℕ :=
  ((Finset.Icc 1 (n - 1)).val.bind fun i => Multiset.replicate s i) + {n}

/-- Each admissible submultiset is counted once, and its size counts multiplicity. -/
def schreierFamily (s p q n : ℕ) : Finset (Multiset ℕ) :=
  (schreierGround s n).powerset.toFinset.filter fun F =>
    ∃ h : n ∈ F, p * F.card ≤ q * F.toFinset.min' ⟨n, Multiset.mem_toFinset.2 h⟩

def schreierWeight (p q : ℕ) {s : ℕ} (j : Fin (s + 1)) : ℕ :=
  q + p * j.val

/-- The first row selects the part sizes and the subdiagonal consists of ones. -/
def schreierCompanion (s p q : ℕ) : Matrix (Fin (q + p * s)) (Fin (q + p * s)) ℤ :=
  fun i j => if i.val = 0 then
    if ∃ k : Fin (s + 1), j.val + 1 = schreierWeight p q k then 1 else 0
  else if i.val = j.val + 1 then 1 else 0

/-- Ordered composition counts by increasing nonnegative total. -/
def schreierCompositionsNat (s p q : ℕ) (hq : 0 < q) : ℕ → ℕ
  | 0 => 1
  | m + 1 => ∑ j : Fin (s + 1),
      if schreierWeight p q j ≤ m + 1 then
        schreierCompositionsNat s p q hq (m + 1 - schreierWeight p q j)
      else 0
termination_by m => m
decreasing_by
  exact Nat.sub_lt (Nat.succ_pos _) (hq.trans_le (Nat.le_add_right _ _))

/-- Extend the composition counts by zero at negative totals. -/
def schreierCompositions (s p q : ℕ) (hq : 0 < q) (m : ℤ) : ℕ :=
  if 0 ≤ m then schreierCompositionsNat s p q hq m.toNat else 0

/-- Chu et al., Problem 2, with explicit coefficients and initial values. -/
def wishpool_target_prop : Prop :=
  ∀ (s p q : ℕ) (_hs : 0 < s) (_hp : 0 < p) (hq : 0 < q),
    let d := q + p * s
    let P := Matrix.det (1 - (Polynomial.X : ℤ[X]) •
      ((schreierCompanion s p q) ^ q).map Polynomial.C)
    let a (n : ℕ) := (schreierFamily s p q n).card
    P.coeff 0 = 1 ∧ P.natDegree ≤ d ∧
    (∀ n : ℕ, d < n →
      (a n : ℤ) = -∑ i ∈ Finset.Icc 1 d, P.coeff i * (a (n - i) : ℤ)) ∧
    (∀ n : ℕ, 0 < n → n ≤ d →
      a n = ∑ r : Fin q, schreierCompositions s p q hq ((q : ℤ) * n - p - r.val))
