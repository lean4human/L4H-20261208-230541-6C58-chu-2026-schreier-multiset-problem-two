-- trureturing-ref: 28ebd83de70cc263bb273b1f5140cffafc25301c
import Target
import D5.S1.Recurrence.SchreierMultisets.ChuSchreierMultisetProblemTwo

open scoped BigOperators Polynomial
open D5.S1.Recurrence.SchreierMultisets.ChuSchreierMultisetProblemTwo

private theorem schreierCompositions_eq
    (s p q : ℕ) (hq : 0 < q)
    (hzero : c s p q hq 0 = 1)
    (hnegative : ∀ m : ℤ, m < 0 → c s p q hq m = 0)
    (hstep : ∀ m : ℕ, 0 < m →
      c s p q hq (m : ℤ) = ∑ j : Fin (s + 1), c s p q hq ((m : ℤ) - weight p q j))
    (m : ℤ) : schreierCompositions s p q hq m = c s p q hq m := by
  by_cases hm : 0 ≤ m
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hm
    clear hm
    simp only [schreierCompositions, Int.natCast_nonneg, ite_true, Int.toNat_natCast]
    induction n using Nat.strong_induction_on with
    | h n ih =>
      cases n with
      | zero => simp [schreierCompositionsNat, hzero]
      | succ n =>
        rw [schreierCompositionsNat, hstep _ (Nat.succ_pos _)]
        apply Finset.sum_congr rfl
        intro j _
        by_cases hj : schreierWeight p q j ≤ n + 1
        · rw [ite_eq_left hj]
          have hweight : 0 < schreierWeight p q j :=
            hq.trans_le (Nat.le_add_right _ _)
          have hlt := Nat.sub_lt (Nat.succ_pos n) hweight
          calc
            _ = c s p q hq (↑(n + 1 - schreierWeight p q j) : ℤ) := ih _ hlt
            _ = _ := by
              rw [Nat.cast_sub hj]
              rfl
        · rw [ite_eq_right hj, hnegative]
          change (n + 1 : ℤ) - (↑(q + p * j.val) : ℤ) < 0
          unfold schreierWeight at hj
          omega
  · simp [schreierCompositions, hm, hnegative _ (lt_of_not_ge hm)]

theorem wishpool_solution : wishpool_target_prop := by
  intro s p q hs hp hq
  obtain ⟨hdet, hconstant, hdegree, hrecurrence, _, _, hvalues, hzero, hnegative, hstep⟩ :=
    problem2_positive s p q hs hp hq
  dsimp only [order] at hdegree hrecurrence
  dsimp only
  have hpolynomial : D s p q =
      Matrix.det (1 - (Polynomial.X : ℤ[X]) •
        ((schreierCompanion s p q) ^ q).map Polynomial.C) := hdet
  rw [← hpolynomial]
  refine ⟨hconstant, hdegree, hrecurrence, ?_⟩
  intro n hn _
  calc
    (schreierFamily s p q n).card = a s p q n := by
      simp [a, hn.ne', schreierFamily, family, schreierGround, ground]
    _ = ∑ r : Fin q, c s p q hq ((q : ℤ) * n - p - r.val) := hvalues n
    _ = ∑ r : Fin q, schreierCompositions s p q hq ((q : ℤ) * n - p - r.val) := by
      simp only [schreierCompositions_eq s p q hq hzero hnegative hstep]
