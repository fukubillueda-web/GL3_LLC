import GL3LLC.CyclicWeilSign
import GL3LLC.CubicWeilFactors

/-!
# Weil factors for the unramified cubic family

In odd Galois degree the determinant of induction of the trivial character
is trivial. The cubic induction formula thus has no scalar correction.
For an unramified extension, surjectivity of trace on the residue fields
preserves the additive conductor. Comparing exponents then gives the
factor of three in the Swan conductor.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.LocalWeil

open MonomialInduction CubicInductionConstant EpsilonPower ArtinTraceCharacter

variable (F L : Type) [Field F] [Field L]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra F L] [ValuativeExtension F L] [Module.Finite F L] [IsGalois F L]

/-- Trace preserves conductor minus one in an unramified extension,
including when the residue characteristic divides the degree. -/
theorem unramified_trace_conductor (hunr : ramificationIndex F L = 1)
    (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1) :
    (traceAddCharData F L ψ).conductor = -1 := by
  apply (traceAddCharData F L ψ).isConductor.unique
  apply IsAdditiveConductor.of_boundary
  · rw [neg_neg]
    intro x hx
    rw [traceAddCharData_apply]
    apply (ψ.trivialOnLattice_iff 1).mpr (by omega)
    exact trace_mem_lattice F L hunr 1 hx
  · rw [neg_neg, sub_self]
    intro hv
    obtain ⟨x, hx, hne⟩ := ψ.isConductor.exists_ne_one_of_lt (r := 0) (by omega)
    obtain ⟨y, hy⟩ := integralTrace_surjective F L hunr ⟨x, (mem_lattice_zero_iff F).mp hx⟩
    have ht : Algebra.trace F L (y:L) = x := by
      rw [← trace_apply, ← coe_integralTrace, hy]
    apply hne
    rw [← ht, ← traceAddCharData_apply]
    exact hv _ ((mem_lattice_zero_iff L).mpr y.property)

omit [IsGalois F L] [Module.Finite F L] in
/-- Writing an upstairs factor in terms of the base residue cardinality. -/
theorem power_residueDegree (n : ℤ) (s : ℂ) :
    power L n s = power F ((residueDegree F L : ℤ) * n) s := by
  have hcard : residueCard L = residueCard F ^ residueDegree F L := by
    have h : Nat.card (ResidueField L) = Nat.card (ResidueField F) ^ residueDegree F L := by
      rw [residueDegree_eq_finrank_residueField]
      exact Module.natCard_eq_pow_finrank
    letI := residueFieldFintype L
    letI := residueFieldFintype F
    rwa [residueCard, residueCard, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
  unfold power
  rw [hcard, Nat.cast_pow, Int.cast_mul, Int.cast_natCast, mul_assoc,
    Complex.natCast_cpow_natCast_mul]

/-- In the cyclic cubic case the discriminant character and hence the
Langlands constant are trivial. -/
theorem cyclic_cubic_lambda (hdeg : Module.finrank F L = 3)
    (hchar : residueCharacteristic F = 3) (ψ : LocalAddCharData F) :
    (langlandsConstant F L ψ : ℂ) = 1 := by
  let δ := canonicalLocalQuasiCharData F (discriminantDet F L)
  have hδ : δ.character = 1 :=
    discriminantDet_eq_one_of_odd F L (by rw [hdeg]; decide)
  have ht : δ = trivialQuasiCharData F := LocalQuasiCharData.eq_of_character_eq hδ
  have hc : δ.conductor = 0 := by rw [ht]; rfl
  obtain ⟨Γ⟩ := AdmissibleGamma.exists_admissible (F := F) (χ := δ) (ψ := ψ)
  rw [langlandsConstant_eq_deltaFinite_det F L hdeg
    (CubicDiscriminantCharacter.residue_char_ne_two F hchar) ψ Γ,
    deltaFinite_conductor_zero F δ hc ψ Γ, hδ]
  rfl

/-- The twisted epsilon factor for the unramified cubic family. The
character formula in fact uses only that the cubic extension is Galois. -/
theorem unramified_cubic_epsilon (hdeg : Module.finrank F L = 3)
    (_hres : residueDegree F L = 3) (hchar : residueCharacteristic F = 3)
    (ψ : LocalAddCharData F) (ξ : ContinuousQuasiChar L) (ν : ContinuousQuasiChar F)
    (Γ : AdmissibleGamma L (canonicalLocalQuasiCharData L (ξ * ν.compNorm))
      (traceAddCharData F L ψ)) (s : ℂ) :
    epsilon F (twist (induced F L ξ) (lift F ν)) ψ s =
      lineEpsilon L (canonicalLocalQuasiCharData L (ξ * ν.compNorm))
        (traceAddCharData F L ψ) Γ s := by
  let χ := canonicalLocalQuasiCharData L (ξ * ν.compNorm)
  obtain ⟨i⟩ := twist_induced F L ξ ν
  rw [epsilon_iso F _ _ (smooth_twist F _ _ (smooth_induced F L ξ))
    (smooth_induced F L χ.character) i, epsilon_induced F L ψ χ Γ,
    cyclic_cubic_lambda F L hdeg hchar ψ, one_mul]

/-- The conductor of an irreducible unramified cubic induction is measured
in the base residue cardinality, giving three times the inducing Swan. -/
theorem unramified_cubic_swan (hdeg : Module.finrank F L = 3)
    (hres : residueDegree F L = 3) (hchar : residueCharacteristic F = 3)
    (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1) (ξ : LocalQuasiCharData L)
    (hξ : 0 < ξ.conductor) (hi : Irreducible F (induced F L ξ.character)) :
    swan F (induced F L ξ.character) = 3 * (ξ.conductor - 1) := by
  have hunr : ramificationIndex F L = 1 := by
    rw [finrank_eq_ramificationIndex_mul_residueDegree, hres] at hdeg
    omega
  have hc := unramified_trace_conductor F L hunr ψ hψ
  obtain ⟨Γ⟩ := AdmissibleGamma.exists_admissible (F := L) (χ := ξ) (ψ := traceAddCharData F L ψ)
  have he (s : ℂ) : epsilon F (induced F L ξ.character) ψ s =
      deltaFinite ξ (traceAddCharData F L ψ) Γ *
        power F ((3 * (ξ.conductor - 1) : ℕ) : ℤ) s := by
    rw [epsilon_induced F L ψ ξ Γ, cyclic_cubic_lambda F L hdeg hchar ψ, one_mul,
      lineEpsilon, power_residueDegree F L, hres, hc]
    congr 2
    omega
  have ha := artin_of_power F _ ψ hψ _ (3 * (ξ.conductor - 1)) he
  rw [swan_of_irreducible F _ hi (by rw [induced_finrank, hdeg]; decide), ha,
    Nat.add_sub_cancel]

end GL3LLC.LocalWeil
