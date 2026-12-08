import Mathlib.RingTheory.PowerSeries.Substitution

/-- A^{∘k}, with the identity series in degree of iteration zero. -/
noncomputable def A396798Eighth.iterate (A : PowerSeries ℤ) : ℕ → PowerSeries ℤ
  | 0 => PowerSeries.X
  | k + 1 => (A396798Eighth.iterate A k).subst A

/-- OEIS A396798, eighth conjecture, with the source equation from formula (1.a). -/
def wishpool_target_prop : Prop :=
  ∀ A : PowerSeries ℤ, PowerSeries.constantCoeff A = 0 →
    A = PowerSeries.X + A396798Eighth.iterate A 4 * A396798Eighth.iterate A 5 →
    ∀ n : ℕ, 1 < n → (8 : ℤ) ∣ PowerSeries.coeff n (A396798Eighth.iterate A 8)
