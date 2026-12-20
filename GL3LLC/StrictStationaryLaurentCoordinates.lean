import GL3LLC.StrictStationaryCoordinates

open scoped BigOperators LaurentSeries PowerSeries
open LanglandsFirstMainLemma
open HahnSeries

namespace GL3LLC.StrictStationaryLaurentCoordinates

open GL3LLC.CorrectionCharacter
open GL3LLC.CorrectionFieldJets
open GL3LLC.LocalCorrectionCharacter
open GL3LLC.ManuscriptCorrectionCharacter
open GL3LLC.TruncatedCorrection
open GL3LLC.LaurentSupport
open GL3LLC.FormalResidue
open GL3LLC.StrictStationaryCoordinates

/-!
The normalized-cubic stationary calculation uses only a finite Laurent jet.
This file records that jet, its cubic dilation, and the finite-DVR coordinate
calculation which transports it from a base uniformizer to the cube of an
extension uniformizer.  The only non-formal input used below is the approved
truncated-DVR equivalence from `Trusted.lean` (through
`truncatedDVREquiv_*`).
-/

/-- The finite Laurent polynomial used for a coefficient expansion in the
manuscript.  The index `i` is the exponent of the formal parameter `U`. -/
noncomputable def finiteLaurentExpansion
    {k : Type*} [Field k]
    (R : Nat) (c : Fin (R + 1) → k) : k⸨X⸩ :=
  finiteJet R c

@[simp] theorem finiteLaurentExpansion_coeff_zero
    {k : Type*} [Field k]
    (R : Nat) (c : Fin (R + 1) → k) :
    (finiteLaurentExpansion R c).coeff 0 = c ⟨0, Nat.zero_lt_succ R⟩ := by
  exact finiteJet_coeff_zero R c

theorem finiteLaurentExpansion_order_zero
    {k : Type*} [Field k]
    (R : Nat) (c : Fin (R + 1) → k)
    (hc0 : c ⟨0, Nat.zero_lt_succ R⟩ ≠ 0) :
    (finiteLaurentExpansion R c).order = 0 := by
  exact finiteJet_order_zero R c hc0

theorem finiteLaurentExpansion_dilated_cube
    {k : Type*} [Field k] [CharP k 3]
    (R : Nat) (c : Fin (R + 1) → k) :
    (finiteLaurentExpansion R c) ^ 3 =
      dilatedFiniteJet R (fun i => (c i) ^ 3) := by
  classical
  letI : CharP (k⸨X⸩) 3 :=
    CharP.of_ringHom_of_ne_zero (HahnSeries.C : k →+* k⸨X⸩) 3 (by norm_num)
  let F : k⸨X⸩ →+* k⸨X⸩ := {
    toFun := fun z => z ^ 3
    map_one' := by simp
    map_mul' := by intro x y; simp [mul_pow]
    map_zero' := by simp
    map_add' := by
      intro x y
      have hthree : (3 : k⸨X⸩) = 0 :=
        CharP.cast_eq_zero k⸨X⸩ 3
      ring_nf
      simp [hthree]
  }
  have hsum := map_sum F (s := Finset.univ)
    (fun i : Fin (R + 1) => HahnSeries.single (i.1 : ℤ) (c i))
  change F (∑ i : Fin (R + 1),
    HahnSeries.single (i.1 : ℤ) (c i)) = _
  rw [hsum]
  change (∑ i : Fin (R + 1),
      (HahnSeries.single (i.1 : ℤ) (c i)) ^ 3) = _
  apply Finset.sum_congr rfl
  intro i hi
  simp [finiteLaurentExpansion, dilatedFiniteJet, pow_mul]

/-! A finite Laurent expansion with a prescribed cube root.  This is the
coordinate-level form of the manuscript choices `A^3 = W` and
`C^3 = c_form(U^3)`. -/

noncomputable def normalizedCubicCoordinate
    {k : Type*} [Field k]
    (A C D : k⸨X⸩) : k⸨X⸩ := C * A / D

theorem normalizedCubicCoordinate_cube
    {k : Type*} [Field k] [CharP k 3]
    (A C D W cform : k⸨X⸩)
    (hA : A ^ 3 = W) (hC : C ^ 3 = cform) (hD : D ≠ 0) :
    (normalizedCubicCoordinate A C D) ^ 3 = cform * W / D ^ 3 := by
  dsimp [normalizedCubicCoordinate]
  rw [div_pow, mul_pow, hC, hA]

/-! The finite-DVR coordinate theorem.  It is stated for an arbitrary finite
polynomial because this is exactly the finite Laurent expansion `c_form`.
The extension coordinate is obtained after replacing `Nm(pi_E)` by
`pi_E^3`; the replacement itself is supplied as a congruence, not as an
added coordinate equality. -/

theorem truncatedDVR_finiteLaurent_coordinate_map
    (F E : Type*) [Field F] [Field E] [CharZero F] [CharZero E]
    [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E]
    [Algebra F E] [ValuativeExtension F E]
    (eE : ℤ) (heE : 0 < eE)
    (h3E : ord E (3 : E) = (eE : WithTop ℤ))
    (N L : ℕ) (hN : 0 < N) (hNE : (N : ℤ) ≤ eE)
    (hLi : ∀ i < L, 3 * i < N)
    (pi : ringOfIntegers E)
    (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
    (rho : ringOfIntegers F)
    (p : Polynomial (ResidueField F))
    (hrho : algebraMap (ringOfIntegers F) (ringOfIntegers E) rho - pi ^ 3 ∈
      IsLocalRing.maximalIdeal (ringOfIntegers E) ^ N)
    (hteich : ∀ z : ResidueField F,
      algebraMap (ringOfIntegers F) (ringOfIntegers E) (teichmuller F z) =
        teichmuller E (extensionResidueMap F E z)) :
    truncatedDVREquiv E eE heE h3E N hN hNE pi hpi
        (Ideal.Quotient.mk
          (IsLocalRing.maximalIdeal (ringOfIntegers E) ^ N)
          (algebraMap (ringOfIntegers F) (ringOfIntegers E)
            (ringPolynomialOfPolynomial F L rho p))) =
      Ideal.Quotient.mk (truncationIdeal (ResidueField E) N)
        (∑ i ∈ Finset.range L,
          PowerSeries.C (extensionResidueMap F E (p.coeff i)) *
            PowerSeries.X ^ (3 * i)) := by
  have hsub := algebraMap_ringPolynomial_sub_dilated_mem
    F E L N rho pi p hteich hrho
  have hmk := (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).2 hsub
  have hcoord := truncatedDVREquiv_dilatedRingPolynomial
    F E eE heE h3E N L hN hNE hLi pi hpi p
  calc
    truncatedDVREquiv E eE heE h3E N hN hNE pi hpi
        (Ideal.Quotient.mk
          (IsLocalRing.maximalIdeal (ringOfIntegers E) ^ N)
          (algebraMap (ringOfIntegers F) (ringOfIntegers E)
            (ringPolynomialOfPolynomial F L rho p))) =
        truncatedDVREquiv E eE heE h3E N hN hNE pi hpi
          (Ideal.Quotient.mk
            (IsLocalRing.maximalIdeal (ringOfIntegers E) ^ N)
            (dilatedRingPolynomial F E L pi p)) := by
      exact congrArg
        (truncatedDVREquiv E eE heE h3E N hN hNE pi hpi) hmk
    _ = _ := hcoord

/-! The preceding congruence is supplied at the manuscript precision by the
different calculation already proved by Worker 18. -/

theorem truncatedDVR_finiteLaurent_coordinate_map_at_correction_depth
    (F E : Type*) [Field F] [Field E] [CharZero F] [CharZero E]
    [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E]
    [Algebra F E] [ValuativeExtension F E]
    [Module.Finite F E] [Module.Free F E] [Algebra.IsSeparable F E]
    (hdegree : Module.finrank F E = 3)
    (hres : residueDegree F E = 1)
    (hchar : residueCharacteristic F = 3)
    (h3ne : (3 : F) ≠ 0)
    (pi : ringOfIntegers E)
    (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
    (d : ℤ)
    (hderiv :
      ord E (Polynomial.aeval (pi : E)
        (Polynomial.derivative (minpoly F (pi : E)))) =
        (d : WithTop ℤ))
    (w m : ℕ) (hlo : 2 * w < m) (hhi : m < 3 * w)
    (hwd : (w : ℤ) = d - 2)
    (hm : ¬ (3 : ℤ) ∣ (m : ℤ))
    (eE : ℤ) (heE : 0 < eE)
    (h3E : ord E (3 : E) = (eE : WithTop ℤ))
    (L : ℕ)
    (hprec : ((correctionDepth w m + 1 : ℕ) : ℤ) ≤ eE)
    (hLi : ∀ i < L, 3 * i < correctionDepth w m + 1)
    (p : Polynomial (ResidueField F))
    (hteich : ∀ z : ResidueField F,
      algebraMap (ringOfIntegers F) (ringOfIntegers E) (teichmuller F z) =
        teichmuller E (extensionResidueMap F E z)) :
    ∃ rho : ringOfIntegers F,
      (ValuativeRel.valuation F).IsUniformizer (rho : F) ∧
      truncatedDVREquiv E eE heE h3E (correctionDepth w m + 1)
          (by dsimp [correctionDepth]; omega) hprec pi hpi
          (Ideal.Quotient.mk
            (IsLocalRing.maximalIdeal (ringOfIntegers E) ^
              (correctionDepth w m + 1))
            (algebraMap (ringOfIntegers F) (ringOfIntegers E)
              (ringPolynomialOfPolynomial F L rho p))) =
        Ideal.Quotient.mk
          (truncationIdeal (ResidueField E) (correctionDepth w m + 1))
          (∑ i ∈ Finset.range L,
            PowerSeries.C (extensionResidueMap F E (p.coeff i)) *
              PowerSeries.X ^ (3 * i)) := by
  obtain ⟨rho, hrho, hcongr⟩ :=
    norm_uniformizer_replacement_at_correction_depth
      F E hdegree hres hchar h3ne pi hpi d hderiv w m hlo hhi hwd hm
  refine ⟨rho, hrho, ?_⟩
  exact truncatedDVR_finiteLaurent_coordinate_map
    F E eE heE h3E (correctionDepth w m + 1) L
      (by dsimp [correctionDepth]; omega) hprec hLi pi hpi rho p
      hcongr hteich

/-! A primitive field evaluation is obtained from the trace certificate used by
finite duality.  This is the field side of the q_c-to-Q calculation, and does
not assume the target character value as a premise. -/

theorem primitive_qc_field_evaluation
    (F E : Type*) [Field F] [Field E]
    [Algebra F E] [Module.Free F E] [Module.Finite F E]
    [TopologicalSpace F] [IsTopologicalRing F]
    [TopologicalSpace E] [IsModuleTopology F E]
    (psiF : ContinuousAddChar F) (psiE : ContinuousAddChar E)
    (htrace : psiE = psiF.compTrace)
    (q_c : E) (c : F) (X : Set E)
    (hcertificate : ∀ x ∈ X,
      Algebra.trace F E (q_c * x) = c * Algebra.norm F x) :
    ∀ x ∈ X, psiE (q_c * x) = psiF (c * Algebra.norm F x) := by
  intro x hx
  rw [htrace, ContinuousAddChar.compTrace_apply, hcertificate x hx]

/-! The coefficient quotient used by `exists_strict_qc_separable` has
coefficient depth `1-w` and variable depths `j,d+1`.  Thus the coordinate
identity is an injectivity statement for the finite-duality pairing.  The
premise below is only the field evaluation on the stationary lattice; the
conclusion is the quotient-class identity, so it does not assume `q_c = Q`
or insert that equality as a coordinate hypothesis. -/

theorem qc_to_Q_finite_duality_class
    (E : Type*) [Field E]
    [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E]
    (psiE : LocalAddCharData E)
    (w d j : ℤ) (hcond : psiE.conductor = w - 1)
    (hjd : j ≤ d + 1)
    (q_c Q : E)
    (hqc : ∀ x : E, x ∈ lattice E j →
      psiE.character (q_c * x) = psiE.character (Q * x))
    (hqc_mem : q_c ∈ lattice E ((1 - w) - (d + 1)))
    (hQ_mem : Q ∈ lattice E ((1 - w) - (d + 1))) :
    latticeQuotientMk E (sub_le_sub_left hjd (1 - w))
        ⟨q_c, hqc_mem⟩ =
      latticeQuotientMk E (sub_le_sub_left hjd (1 - w))
        ⟨Q, hQ_mem⟩ := by
  have hGamma : ord E (1 : E) =
      ((1 - w + psiE.conductor : ℤ) : WithTop ℤ) := by
    rw [hcond]
    simp
  apply lamprechtPairingLeft_injective E psiE hjd (1 : Eˣ) hGamma
  apply AddChar.ext
  intro x
  obtain ⟨x0, hx0⟩ := latticeQuotientMk_surjective E hjd x
  rw [← hx0]
  rw [lamprechtPairingLeft_apply]
  rw [lamprechtPairing_mk_mk]
  rw [lamprechtPairingLeft_apply]
  rw [lamprechtPairing_mk_mk]
  have heval := hqc (x0 : E) x0.property
  simpa using congrArg (fun z : ℂˣ => (z : ℂ)) heval

end GL3LLC.StrictStationaryLaurentCoordinates
