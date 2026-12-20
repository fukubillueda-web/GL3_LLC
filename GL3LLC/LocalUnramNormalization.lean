import GL3LLC.OddGroupPairs
import GL3LLC.CubicInductionDeterminant

/-!
# Determinant of the wild extension at odd depth

After removing the tame factor the restriction to Γ has character one
away from the identity. The inversion-invariant character on this odd
group has trivial determinant. This avoids dividing by the residue
characteristic or choosing a generator of the cyclic group.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.LocalUnram

noncomputable section
open CategoryTheory CubicInductionConstant FiniteGaloisRepresentations

theorem determinant_one {G : Type} [Group G] [Finite G]
    (ho : Odd (Nat.card G)) (V : FDRep ℂ G) (h : ∀ g, g ≠ 1 → V.character g = 1) :
    determinantCharacter V = 1 := by
  apply MonoidHom.ext
  intro g
  apply OddGroupPairs.eval ho (fun W => determinantCharacter W g)
  · rintro A B ⟨e⟩
    apply Units.ext
    change LinearMap.det (A.ρ g) = LinearMap.det (B.ρ g)
    rw [FDRep.Iso.conj_ρ e]
    exact (LinearMap.det_conj _ (FDRep.isoToLinearEquiv e)).symm
  · intro A B
    apply Units.ext
    exact LinearMap.det_prodMap (A.ρ g) (B.ρ g)
  · apply Units.ext
    change LinearMap.det ((1:ℂ) • (LinearMap.id : Module.End ℂ ℂ)) = (1:ℂ)
    rw [one_smul, LinearMap.det_id]
  · intro A
    apply Units.ext
    change LinearMap.det (A.ρ g) * LinearMap.det (A.ρ g⁻¹).dualMap = (1:ℂ)
    rw [LinearMap.det_dualMap, ← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one]
  · intro x
    by_cases hx : x = 1
    · rw [hx, inv_one]
    · rw [h x hx, h x⁻¹ (inv_ne_one.mpr hx)]

variable (F L : Type) [Field F] [Field L]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra F L] [ValuativeExtension F L]

abbrev tameScalars : (ResidueField F)ˣ →* (ResidueField L)ˣ :=
  Units.map (algebraMap (ResidueField F) (ResidueField L)).toMonoidHom

abbrev Gamma := (ResidueField L)ˣ ⧸ (tameScalars F L).range

theorem gamma_card (hres : residueDegree F L = 3) :
    Nat.card (Gamma F L) = 1 + residueCard F + residueCard F ^ 2 := by
  letI := residueFieldFintype L
  letI := residueFieldFintype F
  have hq : 1 < residueCard F := Fintype.one_lt_card (α := ResidueField F)
  have hF : Nat.card (ResidueField F) = residueCard F := Nat.card_eq_fintype_card
  have hL : Nat.card (ResidueField L) = residueCard F ^ 3 := by
    rw [← hres, residueDegree_eq_finrank_residueField, ← hF]
    exact Module.natCard_eq_pow_finrank
  have hi : Function.Injective (tameScalars F L) := by
    intro u v he
    exact Units.ext ((algebraMap (ResidueField F) (ResidueField L)).injective
      (congrArg Units.val he))
  have hc : Nat.card (tameScalars F L).range = Nat.card (ResidueField F)ˣ :=
    (Nat.card_congr (Equiv.ofInjective _ hi)).symm
  have he := (tameScalars F L).range.card_mul_index
  rw [Subgroup.index_eq_card, hc, Nat.card_units, Nat.card_units, hF, hL] at he
  apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < residueCard F - 1)
  rw [show (residueCard F-1) * Nat.card (Gamma F L) = _ from he]
  have e : (residueCard F:ℤ)^3 - 1 =
      ((residueCard F:ℤ)-1) * (1 + residueCard F + (residueCard F:ℤ)^2) := by ring
  have h3 : 1 ≤ residueCard F ^ 3 := (one_lt_pow₀ hq (by decide)).le
  zify [h3,hq.le]
  exact e

theorem gamma_odd (hres : residueDegree F L = 3) : Odd (Nat.card (Gamma F L)) := by
  rw [gamma_card F L hres, Nat.odd_iff, pow_two, Nat.add_mod,
    Nat.add_mod 1 (residueCard F), Nat.mul_mod]
  rcases Nat.mod_two_eq_zero_or_one (residueCard F) with h|h <;> rw [h]

theorem wild_determinant (hres : residueDegree F L = 3) (W : FDRep ℂ (Gamma F L))
    (h : ∀ g, g ≠ 1 → W.character g = 1) : determinantCharacter W = 1 := by
  letI := residueFieldFintype L
  exact determinant_one (gamma_odd F L hres) W h

end
end GL3LLC.LocalUnram
