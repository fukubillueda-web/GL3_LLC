import GL3LLC.CyclicRestriction

/-!
# Removing the scalar obstruction in determinant descent

After the intertwiners have the prescribed determinants, the scalar
two-cocycle takes values in the `n`th roots of unity. A product over the
finite quotient and Bézout's identity give a correcting cochain with values
in the same roots of unity.
-/

namespace GL3LLC.DeterminantDescent

/-- A cocycle valued in the `n`th roots of unity is a coboundary there
when the group order is coprime to `n`. -/
theorem coboundary {H : Type} [Group H] [Finite H] (n : ℕ)
    (hcop : (Nat.card H).Coprime n) (c : H → H → ℂˣ)
    (hc : ∀ g h k, c g h * c (g * h) k = c h k * c g (h * k))
    (hn : ∀ g h, c g h ^ n = 1) :
    ∃ q : H → ℂˣ, (∀ g, q g ^ n = 1) ∧ ∀ g h, c g h = q g * q h / q (g * h) := by
  letI := Fintype.ofFinite H
  let p (g : H) := ∏ k, c g k
  have hp (g h : H) : c g h ^ Nat.card H = p g * p h / p (g * h) := by
    have hperm : ∏ k, c g (h * k) = p g := Equiv.prod_comp (Equiv.mulLeft h) (c g)
    have hprod := Finset.prod_congr (s₁ := Finset.univ) rfl (fun k _ => hc g h k)
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Finset.prod_mul_distrib, hperm, mul_comm (∏ k, c h k)] at hprod
    rw [eq_div_iff_mul_eq', Nat.card_eq_fintype_card]
    exact hprod
  let v := Nat.gcdA (Nat.card H) n
  let u := Nat.gcdB (Nat.card H) n
  have hbez : 1 = (Nat.card H : ℤ) * v + (n : ℤ) * u := by
    simpa only [hcop.gcd_eq_one, Nat.cast_one] using Nat.gcd_eq_gcd_ab (Nat.card H) n
  refine ⟨fun g => p g ^ v, ?_, ?_⟩
  · intro g
    have hpn : p g ^ n = 1 := by simp [p, ← Finset.prod_pow, hn]
    rw [← zpow_natCast, zpow_comm, zpow_natCast, hpn, one_zpow]
  · intro g h
    calc
      c g h = c g h ^ ((Nat.card H : ℤ) * v + (n : ℤ) * u) := by rw [← hbez, zpow_one]
      _ = p g ^ v * p h ^ v / p (g * h) ^ v := by
        rw [zpow_add, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast, hn, one_zpow,
          mul_one, hp, div_zpow, mul_zpow]

end GL3LLC.DeterminantDescent
