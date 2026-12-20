import GL3LLC.StrictCoordinates

/-!
# Perturbation of a minimal cubic stratum

Bushnell and Henniart, Local Langlands correspondence and ramification
for Carayol representations, §6.1 Proposition (1)–(2), §6.2 Proposition,
p. 64 of https://arxiv.org/pdf/1611.09258, published pp. 2005–2006.
The rank is p = 3 and the stratum is minimal. The first proposition
identifies the simple-character sets after a perturbation in the
indicated power of the radical. The second gives equality of the wild
differents for m > 2w. As in ClassicalParameterAdjustment, the two
regular representations may have different chain bases.

No compatibility of uniformizers, correction characters, or logarithm
phases enters the cited result. We prove the simultaneous choice of
normalized uniformizers using the matrix estimates and Hensel lifting.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.CubicParameter

open GodementJacquet Section17IwahoriPowers

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {m : ℕ} (A : CubicParameter F m)
  (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1) (hchar : residueCharacteristic F = 3)
  (hp : ¬ 3 ∣ m)

namespace ClassicalAdjustment

/-- BH19Car §§6.1–6.2, in rank three. -/
axiom vary [CharZero F] [Algebra.IsSeparable F A.E]
    (hψ : ψ.conductor = -1) (hchar : residueCharacteristic F = 3) (hp : ¬ 3 ∣ m) (hmin : A.Minimal) (hs : A.IsSimple ψ)
    (w : ℕ) (hdiff : A.HasDifferent w)
    (j : ℕ) (hj : j ≤ m/2) (Z : Mat F) (hz : InIwahoriPower F (-(j:ℤ)) Z) :
    ∃ (D : CubicParameter F m) (g : Group3 F), A.SameAt D g ∧ D.IsSimple ψ ∧
      (2*w < m → D.HasDifferent w) ∧ D.embedAt g D.β = A.matrix + Z

include hψ hchar hp in
/-- In the strict range the different-stability conclusion applies. -/
theorem perturb (hmin : A.Minimal) (hs : A.IsSimple ψ)
    (w : ℕ) (hdiff : A.HasDifferent w) (hmw : 2*w < m)
    (j : ℕ) (hj : j ≤ m/2) (Z : Mat F) (hz : InIwahoriPower F (-(j:ℤ)) Z) :
    ∃ (D : CubicParameter F m) (g : Group3 F), A.SameAt D g ∧ D.IsSimple ψ ∧
      D.HasDifferent w ∧ D.embedAt g D.β = A.matrix + Z := by
  obtain ⟨D, g, ht, hsD, hw, he⟩ := vary A ψ hψ hchar hp hmin hs w hdiff j hj Z hz
  exact ⟨D, g, ht, hsD, hw hmw, he⟩

end ClassicalAdjustment

include hψ hchar hp in
/-- A simultaneous change of normalized parameter in the common chain
order. The conclusion retains the full precision of the perturbation. -/
theorem perturb_normalized (hs : A.IsSimple ψ)
    (w : ℕ) (hdiff : A.HasDifferent w) (hmw : 2*w < m)
    (a : ResidueField F) (ha : a ≠ 0) (hn : A.Normalized a)
    (j : ℕ) (hj : j ≤ m/2) (Z : Mat F) (hz : InIwahoriPower F (-(j:ℤ)) Z) :
    ∃ (B : CubicParameter F m) (t : Group3 F), A.SameAt B t ∧ B.IsSimple ψ ∧
      B.HasDifferent w ∧ B.Normalized a ∧ B.embedAt t B.β = A.matrix + Z ∧
      InIwahoriPower F ((m:ℤ)-j+1) (A.embed (A.pi : A.E) - B.embedAt t (B.pi : B.E)) := by
  obtain ⟨D, g, hAD, hsD, hdD, he⟩ := ClassicalAdjustment.perturb A ψ hψ hchar hp
    (A.minimal hp) hs w hdiff hmw j hj Z hz
  have hsub : InIwahoriPower F ((m:ℤ)-j-m) (A.matrix - D.embedAt g D.β) := by
    rw [he, sub_add_cancel_left, show (m:ℤ)-j-m = -(j:ℤ) by omega]
    exact IwahoriUnits.neg_mem F hz
  obtain ⟨B, t, hAB, hsB, hdB, hnB, heB, hc⟩ :=
    A.normalize_change D ψ hψ hchar hp g hAD a ha hn ((m:ℤ)-j) (by omega) hsub hsD w hdD
  exact ⟨B, t, hAB, hsB, hdB, hnB, heB.trans he, hc⟩

end GL3LLC.CubicParameter
