import GL3LLC.StrictDescent
import GL3LLC.StationaryLeadingTrace

/-!
# Leading unit and conductor of the cubic correction

The constant extension coefficient is the residue of the normalized
derivative. This identifies the top-layer correction with a nontrivial
residue character, also when `m = 2*w`.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.CubicParameter

open CubicResidueData StrictCubicKappa CorrectionCharacter CorrectionFieldJets
open ResidualCharThree ArtinTraceCharacter CubicStationaryArithmetic
open StationaryFieldFormalEvaluation StationaryCanonicalCharacterNormalization
open StationaryLeadingTrace

variable {F : Type} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharP (ResidueField F) 3]
  {m : ℕ} (A : CubicParameter F m)
  (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1) (hψ₀ : NormalizedPsi F ψ)
  (hp : ¬ 3 ∣ m) (w : ℕ) (hdiff : A.HasDifferent w) (hm3w : m < 3*w)
  (a : ResidueField F) (ha : a ≠ 0) (k : ContinuousQuasiChar A.E)
  (hk : A.IsCorrection ψ hψ w a k)

local notation "p₃" => (ringChar.eq (ResidueField F) 3)

include hψ hψ₀ in
/-- The leading jet coefficient equals the derivative residue at the
chosen uniformizer. -/
theorem correction_jet_zero (e : ℤ) (he : 0 < e)
    (h3 : ord A.E (3 : A.E) = ((3 * e : ℤ) : WithTop ℤ))
    (R : ℕ) (hprec : ((R + 1 : ℕ) : ℤ) ≤ e)
    (hP : letI := A.residue_three p₃
          absoluteTraceAddCharThree (ResidueField A.E) standardPsi0 ≠ 1)
    (hcond : (traceAddCharData F A.E ψ).conductor = (w : ℤ) - 1) :
    letI := A.char_zero
    letI := A.residue_three p₃
    canonicalExtensionJet A.E e he h3 w R hprec
      (absoluteTraceAddCharThree (ResidueField A.E) standardPsi0) hP (traceAddCharData F A.E ψ)
      hcond A.pi A.uniformizer ⟨0, Nat.zero_lt_succ R⟩ =
        leadingDerivativeResidue F A.E w A.pi A.uniformizer hdiff := by
  letI := A.char_zero
  letI := A.residue_three p₃
  unfold canonicalExtensionJet
  apply extensionJetCoefficient_eq_of_evaluation
  intro z
  have hpow : (A.pi : A.E) ^ (R - 0) / (A.pi : A.E) ^ (w + R) =
      (A.pi : A.E) ^ (-(w : ℤ)) := by
    rw [Nat.sub_zero, pow_add, zpow_neg, zpow_natCast]
    field_simp [A.uniformizer.ne_zero]
  rw [hpow]
  exact (character_teichmuller_uniformizer_neg_w F A.E A.degree
    (ramification_three F A.E A.degree A.res) A.res w A.pi A.uniformizer hdiff
    ψ hψ (traceAddCharData F A.E ψ) rfl (basePsi F ψ hψ)
    (absoluteTraceAddCharThree (ResidueField A.E) standardPsi0) A.resEquiv
    (commonResidue_apply F A.E A.degree A.res) (basePsi_normalization F ψ hψ)
    (A.compatible_standard ψ hψ hψ₀) z).symm

include hψ₀ hp hdiff hm3w ha hk

/-- Top-layer value in the common residue field, including the boundary case. -/
theorem correction_top_value (z : ResidueField F) (u : A.Eˣ)
    (hu : (u : A.E) = 1 + algebraMap F A.E (teichmuller F z : F) * (A.pi : A.E)^(3*w-m)) :
    letI := A.residue_three p₃
    k u = absoluteTraceAddCharThreeUnits (ResidueField A.E) standardPsi0
      (A.resEquiv z / (A.resEquiv a *
        (leadingDerivativeResidue F A.E w A.pi A.uniformizer hdiff) ^ 3)) := by
  letI := A.char_zero
  letI := A.residue_three p₃
  obtain ⟨e, he, h3F, h3, hprec, hP, hc, p, hu', W, D, _, rfl, rfl, hn, ht, hH, ho, rfl⟩ := hk
  let R := corrR m w
  let P := absoluteTraceAddCharThree (ResidueField A.E) standardPsi0
  let W := canonicalBaseJetAtRadius F e he h3F R hprec (basePsi F ψ hψ)
    (basePsi_ne_one F ψ hψ) ψ hψ p hu'
  let D := canonicalExtensionJet A.E e he h3 w R hprec P hP
    (traceAddCharData F A.E ψ) hc A.pi A.uniformizer
  have hW : (A.resEquiv ∘ W) ⟨0, Nat.zero_lt_succ R⟩ = 1 := by
    rw [Function.comp_apply, show W ⟨0, Nat.zero_lt_succ R⟩ = 1 from
      canonicalBaseJetAtRadius_zero_eq_one F e he h3F R hprec (basePsi F ψ hψ)
        (basePsi_ne_one F ψ hψ) ψ hψ p hu' (basePsi_normalization F ψ hψ), map_one]
  have hD := A.correction_jet_zero ψ hψ hψ₀ w hdiff e he h3 R hprec hP hc
  have hDne := leadingDerivativeResidue_ne_zero F A.E w A.pi A.uniformizer hdiff
  have hae := (map_ne_zero_iff _ A.resEquiv.injective).mpr ha
  have hcast : ((3*w-m : ℕ) : ℤ) = 3*(w:ℤ) - m := by omega
  rw [A.teich_base p₃] at hu
  rw [continuousKappa_principal _ _ _ _ _ _ _ _ _ _ _ _ _ _ hn _ u hu,
    dilateLaurentThree_finiteJet, StrictJetStability.transport_dilated, correctionValue, hcast]
  exact congrArg (absoluteTraceAddCharThreeUnits (ResidueField A.E) standardPsi0)
    (manuscriptCorrectionExponent_leadingUnit m w R (by exact_mod_cast hp)
      _ _ hae hDne (A.resEquiv ∘ W) D hW hD (by omega) (A.resEquiv z))

/-- The conductor exponent is the Swan exponent plus one. -/
theorem correction_conductor : IsMultiplicativeConductor A.E k (3*w-m+1) := by
  letI := A.residue_three p₃
  apply IsMultiplicativeConductor.of_succ_boundary
  · exact A.corrector_trivial ψ hψ p₃ w a standardPsi0 k hk _ (by omega)
  intro htriv
  apply basePsi_ne_one F ψ hψ
  ext t
  let d := A.resEquiv a * (leadingDerivativeResidue F A.E w A.pi A.uniformizer hdiff)^3
  have hd : d ≠ 0 := mul_ne_zero ((map_ne_zero_iff _ A.resEquiv.injective).mpr ha)
    (pow_ne_zero _ (leadingDerivativeResidue_ne_zero F A.E w A.pi A.uniformizer hdiff))
  let z := A.resEquiv.symm (A.resEquiv t * d)
  let x := algebraMap F A.E (teichmuller F z : F) * (A.pi : A.E)^(3*w-m)
  have hx : x ∈ lattice A.E (((3*w-m-1 : ℕ)+1 : ℕ) : ℤ) := by
    dsimp only [x]
    rw [A.teich_base p₃, show 3*w-m-1+1 = 3*w-m by omega]
    have hz := (mem_lattice_zero_iff A.E).mpr (teichmuller A.E (A.resEquiv z)).property
    have hpwr : (A.pi : A.E) ^ (3*w-m) ∈ lattice A.E ((3*w-m : ℕ) : ℤ) := by
      rw [mem_lattice, ord_pow, ord_uniformizer A.E A.uniformizer]
      simp
    simpa only [zero_add] using mul_mem_lattice A.E hz hpwr
  let u := principalUnitOf A.E (3*w-m-1) x hx
  have hu : u ∈ unitFiltration A.E (3*w-m) := by
    simpa only [show 3*w-m-1+1 = 3*w-m by omega] using principalUnitOf_mem A.E (3*w-m-1) x hx
  have hval := A.correction_top_value ψ hψ hψ₀ hp w hdiff hm3w a ha k hk z u rfl
  rw [htriv u hu, show A.resEquiv z = A.resEquiv t * d from A.resEquiv.apply_symm_apply _,
    mul_div_cancel_right₀ _ hd] at hval
  rw [← A.compatible_standard ψ hψ hψ₀, AddChar.one_apply]
  exact congrArg Units.val hval.symm

end GL3LLC.CubicParameter
