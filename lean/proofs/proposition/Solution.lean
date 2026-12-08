-- trureturing-ref: 2c59c13aa5f9f7bccf16b802de9a1d3fc22cc71f
import Target
import D5.S1.Recurrence.Residue.IterateProductFourFiveEighthModEight

open PowerSeries
open D5.S1.Recurrence.Invariants.CompositionalIterateCongruence (iterate)
open D5.S1.Recurrence.Residue.IterateProductFourFiveEighthModEight (generatingSeries result)
open private product_contract iterate_constant coeff_eq_of_dvd from
  D5.S1.Recurrence.Invariants.ThreeFourIterateProductModSix

private theorem a396798_iterate_eq (A : PowerSeries ℤ) (k : ℕ) :
    A396798Eighth.iterate A k = iterate A k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (A396798Eighth.iterate A k).subst A = (iterate A k).subst A
    rw [ih]

private theorem a396798_eq_generatingSeries (A : PowerSeries ℤ)
    (h₀ : constantCoeff A = 0) (heq : A = X + iterate A 4 * iterate A 5) :
    A = generatingSeries := by
  let step (f : PowerSeries ℤ) := X + iterate f 4 * iterate f 5
  let approx (d : ℕ) := step^[d] 0
  have approx_succ (d : ℕ) : approx (d + 1) = step (approx d) :=
    Function.iterate_succ_apply' step d 0
  have approx_agrees (d : ℕ) :
      constantCoeff (approx d) = 0 ∧ (X : PowerSeries ℤ) ^ d ∣ A - approx d := by
    induction d with
    | zero => simp [approx]
    | succ d ih =>
      rw [approx_succ]
      constructor
      · simp only [step, map_add, constantCoeff_X, map_mul,
          iterate_constant _ ih.1, mul_zero, add_zero]
      · have h := product_contract h₀ ih.1 ih.2 4 5
        change X ^ (d + 1) ∣ step A - step (approx d) at h
        rwa [← show A = step A from heq] at h
  ext n
  change coeff n A = coeff n (mk fun k => coeff k (approx (k + 1)))
  rw [coeff_mk]
  exact coeff_eq_of_dvd (approx_agrees (n + 1)).2 (Nat.lt_succ_self n)

theorem wishpool_solution : wishpool_target_prop := by
  intro A h₀ heq n hn
  simp only [a396798_iterate_eq] at heq ⊢
  rw [a396798_eq_generatingSeries A h₀ heq]
  exact result n hn
