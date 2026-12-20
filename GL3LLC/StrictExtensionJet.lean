import GL3LLC.StationaryFieldFormalEvaluation
import GL3LLC.CubicResidueData

/-!
# Comparing the extension jets by traces of inverse powers

The coefficient at index `i` is determined by testing the trace of the
uniformizer to the power `-(w+i)` against all base-field Teichmüller lifts.
Consequently a congruence of the two traces modulo the maximal ideal
identifies the two coefficients in the common residue field.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.StrictCubicKappa

open CubicResidueData ArtinTraceCharacter CorrectionFieldJets
open StationaryFieldFormalEvaluation LocalCorrectionCharacter

variable (F E : Type*) [Field F] [Field E] [CharZero F] [CharZero E]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [ValuativeExtension F E] [Module.Finite F E]
  [Algebra.IsSeparable F E] [CharP (ResidueField E) 3]

/-- Test one extension coefficient against any residue class of the base. -/
theorem extensionJet_test
    (hdeg : Module.finrank F E = 3) (hres : residueDegree F E = 1)
    (e : ℤ) (he : 0 < e) (h3 : ord E (3 : E) = ((3 * e : ℤ) : WithTop ℤ))
    (w R : ℕ) (hprec : ((R + 1 : ℕ) : ℤ) ≤ e)
    (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1)
    (Ψ : FiniteAddChar (ResidueField E)) (hΨ : Ψ ≠ 1)
    (hcompat : ∀ z, Ψ (commonResidue F E hdeg hres z) = basePsi F ψ hψ z)
    (hcond : (traceAddCharData F E ψ).conductor = (w : ℤ) - 1)
    (pi : ringOfIntegers E) (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
    (i : Fin (R + 1)) (z : ResidueField F) :
    basePsi F ψ hψ ((commonResidue F E hdeg hres).symm
      (canonicalExtensionJet E e he h3 w R hprec Ψ hΨ (traceAddCharData F E ψ)
        hcond pi hpi i) * z) =
      (ψ.character ((teichmuller F z : F) *
        Algebra.trace F E ((pi : E) ^ (-((w : ℤ) + i.val)))) : ℂ) := by
  have hteich : (teichmuller E (commonResidue F E hdeg hres z) : E) =
      algebraMap F E (teichmuller F z : F) := by
    exact congrArg (fun a : ringOfIntegers E => (a : E))
      (teichmuller_algebraMap_eq_of_residue_char_three F E hres inferInstance z).symm
  have hpow : (pi : E) ^ (R - i.val) / (pi : E) ^ (w + R) =
      (pi : E) ^ (-((w : ℤ) + i.val)) := by
    rw [show -((w : ℤ) + i.val) = ((R - i.val : ℕ) : ℤ) - ((w + R : ℕ) : ℤ) by omega,
      zpow_sub₀ hpi.ne_zero, zpow_natCast, zpow_natCast]
  rw [← hcompat, map_mul, RingEquiv.apply_symm_apply, canonicalExtensionJet,
    extensionJetCoefficient_spec, hteich, hpow, traceAddCharData_apply, ← Algebra.smul_def,
    map_smul, smul_eq_mul]

variable (L : Type*) [Field L] [CharZero L]
  [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra F L] [ValuativeExtension F L] [Module.Finite F L]
  [Algebra.IsSeparable F L] [CharP (ResidueField L) 3]

/-- The extension coefficients agree after residue identification whenever
the corresponding traces agree modulo the maximal ideal. -/
theorem extensionJet_eq_of_trace_sub_mem
    (hdegE : Module.finrank F E = 3) (hresE : residueDegree F E = 1)
    (hdegL : Module.finrank F L = 3) (hresL : residueDegree F L = 1)
    (e : ℤ) (he : 0 < e)
    (h3E : ord E (3 : E) = ((3 * e : ℤ) : WithTop ℤ))
    (h3L : ord L (3 : L) = ((3 * e : ℤ) : WithTop ℤ))
    (w R : ℕ) (hprec : ((R + 1 : ℕ) : ℤ) ≤ e)
    (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1)
    (ΨE : FiniteAddChar (ResidueField E)) (hΨE : ΨE ≠ 1)
    (ΨL : FiniteAddChar (ResidueField L)) (hΨL : ΨL ≠ 1)
    (hcompatE : ∀ z, ΨE (commonResidue F E hdegE hresE z) = basePsi F ψ hψ z)
    (hcompatL : ∀ z, ΨL (commonResidue F L hdegL hresL z) = basePsi F ψ hψ z)
    (hcondE : (traceAddCharData F E ψ).conductor = (w : ℤ) - 1)
    (hcondL : (traceAddCharData F L ψ).conductor = (w : ℤ) - 1)
    (pi : ringOfIntegers E) (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
    (pi' : ringOfIntegers L) (hpi' : (ValuativeRel.valuation L).IsUniformizer (pi' : L))
    (i : Fin (R + 1))
    (htrace : Algebra.trace F E ((pi : E) ^ (-((w : ℤ) + i.val))) -
      Algebra.trace F L ((pi' : L) ^ (-((w : ℤ) + i.val))) ∈ lattice F 1) :
    (commonResidue F E hdegE hresE).symm
      (canonicalExtensionJet E e he h3E w R hprec ΨE hΨE (traceAddCharData F E ψ)
        hcondE pi hpi i) =
    (commonResidue F L hdegL hresL).symm
      (canonicalExtensionJet L e he h3L w R hprec ΨL hΨL (traceAddCharData F L ψ)
        hcondL pi' hpi' i) := by
  letI := residueFieldFintype F
  have hinj : Function.Injective (AddChar.mulShift (basePsi F ψ hψ)) := by
    intro a b hab
    have h := basePsi_ne_one F ψ hψ
    exact (finiteAddCharCoefficient_unique _ h _ (a := a) rfl).symm.trans
      (finiteAddCharCoefficient_unique _ h _ hab.symm)
  apply hinj
  ext z
  rw [AddChar.mulShift_apply, AddChar.mulShift_apply,
    extensionJet_test F E hdegE hresE e he h3E w R hprec ψ hψ ΨE hΨE hcompatE hcondE pi hpi,
    extensionJet_test F L hdegL hresL e he h3L w R hprec ψ hψ ΨL hΨL hcompatL hcondL pi' hpi']
  have hz := (mem_lattice_zero_iff F).mpr (teichmuller F z).property
  have hmem := mul_mem_lattice F hz htrace
  rw [zero_add, mul_sub] at hmem
  have htriv := (ψ.trivialOnLattice_iff 1).mpr (by omega) _ hmem
  have hsub {x y : F} (h : ψ.character (x - y) = 1) : ψ.character x = ψ.character y := by
    rw [← sub_add_cancel x y, ContinuousAddChar.map_add_eq_mul, h, one_mul]
  exact congrArg Units.val (hsub htriv)

end GL3LLC.StrictCubicKappa
