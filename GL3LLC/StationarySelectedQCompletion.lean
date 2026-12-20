import GL3LLC.StationaryMonomialEvaluation
import GL3LLC.StationaryFiniteSumBridge
import GL3LLC.MixedStrictStationaryQC
import Mathlib.Tactic

open LanglandsFirstMainLemma
open scoped BigOperators LaurentSeries PowerSeries
open HahnSeries

namespace GL3LLC.StationarySelectedQCompletion

open GL3LLC.CorrectionCharacter
open GL3LLC.LocalCorrectionCharacter
open GL3LLC.StrictKappaTransportCompatibility
open GL3LLC.StationaryFieldFormalEvaluation
open GL3LLC.StationaryFiniteSumBridge
open GL3LLC.MixedStrictStationaryQC
open GL3LLC.CubicStationaryArithmetic

set_option maxHeartbeats 5000000

theorem base_character_eq_of_coefficient_remainder_local
    (F : Type*) [Field F]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (psiF : LocalAddCharData F) (hcondF : psiF.conductor = -1)
    (j : Nat) (c cModel u : F)
    (hrem : c - cModel ∈ lattice F (1 - (j : Int)))
    (hu : u ∈ lattice F (j : Int)) :
    (psiF.character (c * u) : Complex) =
      (psiF.character (cModel * u) : Complex) := by
  have herr : (c - cModel) * u ∈ lattice F 1 := by
    have hmul := mul_mem_lattice F hrem hu
    simpa using hmul
  have htriv : psiF.character ((c - cModel) * u) = 1 := by
    apply psiF.isConductor.trivial
    simpa [hcondF] using herr
  rw [show c * u = cModel * u + (c - cModel) * u by ring,
    ContinuousAddChar.map_add_eq_mul, htriv]
  simp

/-!
The selected-Q character is evaluated on the stationary lattice without a
field/formal equality.  The only comparison made at the finite level is the
coefficientwise monomial comparison; the passage to the lattice is the
finite-sum bridge.
-/
theorem selectedQFieldAtRadius_model_evaluation_of_strict_norm_phase
    (F E : Type*) [Field F] [Field E] [CharZero F] [CharZero E]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [Algebra F E] [ValuativeExtension F E] [Module.Free F E]
    [Module.Finite F E] [FiniteDimensional F E] [Algebra.IsSeparable F E]
    (m w d R : Nat)
    (hw : 0 < w) (hmw : 2 * w ≤ m) (hm3w : m < 3 * w)
    (hprime : ¬ 3 ∣ m) (hj : statDepth m w d ≤ d)
    (hdeg : Module.finrank F E = 3)
    (hres : residueDegree F E = 1)
    (hcharE : CharP (ResidueField E) 3)
    (e : Int) (he : 0 < e)
    (h3F : ord F (3 : F) = (e : WithTop Int))
    (h3E : ord E (3 : E) = ((3 * e : Int) : WithTop Int))
    (hprec : (((R + 1 : Nat) : Int)) ≤ e)
    (hR : d - statDepth m w d ≤ R)
    (PsiF : FiniteAddChar (ResidueField F)) (hPsiF : PsiF ≠ 1)
    (PsiE : FiniteAddChar (ResidueField E)) (hPsiE : PsiE ≠ 1)
    (psiF : LocalAddCharData F) (hcondF : psiF.conductor = -1)
    (psiE : LocalAddCharData E)
    (hcondE : psiE.conductor = (w : Int) - 1)
    (rhoF : ringOfIntegers F)
    (hrhoF : (ValuativeRel.valuation F).IsUniformizer (rhoF : F))
    (pi : ringOfIntegers E)
    (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
    (hnormrho : (rhoF : F) = Algebra.norm F (pi : E))
    (c : F) (hc : ord F c = ((-(d : Int)) : WithTop Int))
    (c0 W0 : (ResidueField F)⸨X⸩)
    (D Q C A : (ResidueField E)⸨X⸩)
    (hc0ord : c0.order = -((d : Nat) : Int))
    (hcrem : c - selectedCFieldAtRadius F d (statDepth m w d) R rhoF c0 ∈
      lattice F (1 - (statDepth m w d : Int)))
    (hQord : Q.order = -((w + d : Nat) : Int))
    (hD :
      D = shiftedFiniteJet (w : Int) R
        (canonicalExtensionJet E e he h3E w R hprec
          PsiE hPsiE psiE hcondE pi hpi))
    (hW :
      W0 = finiteJet R
        (canonicalBaseJetAtRadius F e he h3F R hprec
          PsiF hPsiF psiF hcondF rhoF hrhoF))
    (r : ResidueField F ≃+* ResidueField E)
    (hr : ∀ z : ResidueField F, r z = extensionResidueMap F E z)
    (hcompat : ∀ z : ResidueField F, PsiE (r z) = PsiF z)
    (hcube : ∀ z : ResidueField E, PsiE (z ^ 3) = PsiE z)
    (hDQ : D * Q = C * A)
    (hC : C ^ 3 = residueLaurentTransport r (dilateLaurentThree c0))
    (hA : A ^ 3 = residueLaurentTransport r (dilateLaurentThree W0))
    (δ : Int)
    (hδ : δ = (w : Int) + 2)
    (hδord : ord E (Polynomial.aeval (pi : E)
        (Polynomial.derivative (minpoly F (pi : E)))) =
      (δ : WithTop Int)) :
    ∀ x : E, x ∈ lattice E (statDepth m w d : Int) →
      (psiE.character
        (selectedQFieldAtRadius E w d (statDepth m w d) R pi Q * x) : Complex) =
        (psiF.character (c * Algebra.norm F x) : Complex) := by
  let j : Nat := statDepth m w d
  have hcross : ∀ x y : E,
      x ∈ lattice E (j : Int) → y ∈ lattice E (j : Int) →
      Algebra.norm F x * Algebra.trace F E (y / x) ∈
          lattice F ((d + 1 : Nat) : Int) ∧
      Algebra.norm F y * Algebra.trace F E (x / y) ∈
          lattice F ((d + 1 : Nat) : Int) := by
    intro x y hx hy
    dsimp [j] at hx hy ⊢
    exact norm_cross_term_mem_lattice_separable F E hw hmw hm3w hprime hj
      hdeg hres pi hpi δ hδ hδord hx hy
  have hnormDeep : ∀ z : E,
      z ∈ lattice E ((d + 1 : Nat) : Int) →
      Algebra.norm F z ∈ lattice F ((d + 1 : Nat) : Int) := by
    intro z hz
    rw [mem_lattice, ord_norm, hres, one_nsmul]
    rw [mem_lattice] at hz
    exact hz
  have hphase := strict_norm_phase_additive (m := m) (w := w) (d := d)
    F E hdeg psiF hcondF c hc
    hcross hnormDeep
  let phi : E → Complex := fun x =>
    (psiE.character
      (selectedQFieldAtRadius E w d j R pi Q * x) : Complex)
  let psi : E → Complex := fun x =>
    (psiF.character (c * Algebra.norm F x) : Complex)
  have hphi0 : phi 0 = 1 := by simp [phi]
  have hpsi0 : psi 0 = 1 := by simp [psi]
  have hphiAdd : ∀ x y : E,
      x ∈ lattice E (j : Int) → y ∈ lattice E (j : Int) →
      phi (x + y) = phi x * phi y := by
    intro x y _ _
    simp only [phi, mul_add, ContinuousAddChar.map_add_eq_mul, Units.val_mul]
  have hpsiAdd : ∀ x y : E,
      x ∈ lattice E (j : Int) → y ∈ lattice E (j : Int) →
      psi (x + y) = psi x * psi y := by
    intro x y hx hy
    exact congrArg (fun u : Complexˣ => (u : Complex))
      (hphase.1 x y (by simpa [j] using hx) (by simpa [j] using hy))
  have hQmem : selectedQFieldAtRadius E w d j R pi Q ∈
      lattice E (-((w + d : Nat) : Int)) := by
    exact selectedQFieldAtRadius_mem_lattice E w d j R hR pi hpi Q
  have hphiTriv : ∀ z : E,
      z ∈ lattice E ((d + 1 : Nat) : Int) → phi z = 1 := by
    intro z hz
    have hprod := mul_mem_lattice E hQmem hz
    have hprod' :
        selectedQFieldAtRadius E w d j R pi Q * z ∈
          lattice E (1 - (w : Int)) := by
      have hdepth :
          -((w + d : Nat) : Int) + ((d + 1 : Nat) : Int) =
            1 - (w : Int) := by
        push_cast
        ring
      rw [hdepth] at hprod
      exact hprod
    have htriv : psiE.character
        (selectedQFieldAtRadius E w d j R pi Q * z) = 1 := by
      apply psiE.isConductor.trivial
      simpa [hcondE] using hprod'
    exact congrArg (fun u : Complexˣ => (u : Complex)) htriv
  have hpsiTriv : ∀ z : E,
      z ∈ lattice E ((d + 1 : Nat) : Int) → psi z = 1 := by
    intro z hz
    exact congrArg (fun u : Complexˣ => (u : Complex))
      (hphase.2 z hz)
  have hmono : ∀ i : Nat, i < d - j + 1 →
      ∀ z : ResidueField E,
      phi ((teichmuller E z : E) * (pi : E) ^ (j + i)) =
        psi ((teichmuller E z : E) * (pi : E) ^ (j + i)) := by
    intro i hi z
    let zF : ResidueField F := r.symm z
    have hil : j ≤ j + i := Nat.le_add_right j i
    have hid : j + i ≤ d := by omega
    have hmodel :=
      selected_Q_C_model_monomial_agreement
        F E hdeg hres hcharE e he h3F h3E w d j R (j + i)
        hprec hil hid hR PsiF hPsiF PsiE hPsiE psiF hcondF psiE hcondE
        rhoF hrhoF pi hpi hnormrho c0 W0 D Q C A hc0ord hQord hD hW
        r hr hcompat hcube hDQ hC hA zF
    have hnorm :=
      teich_monomial_norm_exact F E hdeg hres hcharE zF (pi : E)
        ((j + i : Nat) : Int)
    have hnormZ :
        Algebra.norm F
            ((teichmuller E (r zF) : E) *
              (pi : E) ^ ((j + i : Nat) : Int)) =
          (teichmuller F zF : F) ^ 3 *
            (rhoF : F) ^ ((j + i : Nat) : Int) := by
      rw [hr zF]
      simpa only [hnormrho] using hnorm
    have hnorm' :
        Algebra.norm F
            ((teichmuller E (r zF) : E) * (pi : E) ^ (j + i)) =
          (teichmuller F zF : F) ^ 3 * (rhoF : F) ^ (j + i) := by
      simpa only [zpow_natCast] using hnormZ
    have hteich : (teichmuller F zF : F) ∈ lattice F 0 :=
      (mem_lattice_zero_iff F).2 (teichmuller F zF).property
    have hteich3 : (teichmuller F zF : F) ^ 3 ∈ lattice F 0 := by
      simpa [pow_succ] using
        mul_mem_lattice F (mul_mem_lattice F hteich hteich) hteich
    have hrhopow : (rhoF : F) ^ (j + i) ∈
        lattice F ((j + i : Nat) : Int) := by
      rw [mem_lattice, ord_pow, ord_uniformizer F hrhoF]
      simp
    have hnormMemL :
        Algebra.norm F
            ((teichmuller E (r zF) : E) * (pi : E) ^ (j + i)) ∈
          lattice F ((j + i : Nat) : Int) := by
      rw [hnorm']
      simpa using mul_mem_lattice F hteich3 hrhopow
    have hnormMemJ :
        Algebra.norm F
            ((teichmuller E (r zF) : E) * (pi : E) ^ (j + i)) ∈
          lattice F (j : Int) :=
      lattice_antitone F (by exact_mod_cast hil) hnormMemL
    have hactual :=
      base_character_eq_of_coefficient_remainder_local
        F psiF hcondF j c (selectedCFieldAtRadius F d j R rhoF c0)
          (Algebra.norm F
            ((teichmuller E (r zF) : E) * (pi : E) ^ (j + i)))
          (by simpa using hcrem) hnormMemJ
    have hz : r zF = z := by simp [zF]
    rw [hz] at hmodel hactual
    simpa [phi, psi] using hmodel.trans hactual.symm
  have hprecStationary : (((d - j + 1 : Nat) : Int)) ≤ 3 * e := by
    have hnat : d - j + 1 ≤ R + 1 := by omega
    have hnatZ : (((d - j + 1 : Nat) : Int)) ≤ ((R + 1 : Nat) : Int) := by
      exact_mod_cast hnat
    have hz : (((d - j + 1 : Nat) : Int)) ≤ e :=
      hnatZ.trans hprec
    omega
  have hresult :=
    phase_agreement_on_stationary_lattice_of_monomials
      E (3 * e) (by omega) h3E j d hj hprecStationary pi hpi
      phi psi hphi0 hpsi0 hphiAdd hpsiAdd hphiTriv hpsiTriv hmono
  simpa [phi, psi, j] using hresult

/-! The model evaluation above is the missing input to the existing
finite-duality theorem.  This wrapper exposes the resulting class equality
without taking `hQeval` as a premise. -/
theorem selected_qc_class_of_trace_and_strict_selectedQ_model_evaluation
    (F E : Type*) [Field F] [Field E] [CharZero F] [CharZero E]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [Algebra F E] [ValuativeExtension F E] [Module.Free F E]
    [Module.Finite F E] [FiniteDimensional F E] [Algebra.IsSeparable F E]
    (m w d R : Nat)
    (hw : 0 < w) (hmw : 2 * w ≤ m) (hm3w : m < 3 * w)
    (hprime : ¬ 3 ∣ m) (hj : statDepth m w d ≤ d)
    (hdeg : Module.finrank F E = 3)
    (hres : residueDegree F E = 1)
    (hcharE : CharP (ResidueField E) 3)
    (e : Int) (he : 0 < e)
    (h3F : ord F (3 : F) = (e : WithTop Int))
    (h3E : ord E (3 : E) = ((3 * e : Int) : WithTop Int))
    (hprec : (((R + 1 : Nat) : Int)) ≤ e)
    (hR : d - statDepth m w d ≤ R)
    (PsiF : FiniteAddChar (ResidueField F)) (hPsiF : PsiF ≠ 1)
    (PsiE : FiniteAddChar (ResidueField E)) (hPsiE : PsiE ≠ 1)
    (psiF : LocalAddCharData F) (hcondF : psiF.conductor = -1)
    (psiE : LocalAddCharData E)
    (hcondE : psiE.conductor = (w : Int) - 1)
    (htrace : psiE.character = psiF.character.compTrace)
    (rhoF : ringOfIntegers F)
    (hrhoF : (ValuativeRel.valuation F).IsUniformizer (rhoF : F))
    (pi : ringOfIntegers E)
    (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
    (hnormrho : (rhoF : F) = Algebra.norm F (pi : E))
    (c : F) (hc : ord F c = ((-(d : Int)) : WithTop Int))
    (c0 W0 : (ResidueField F)⸨X⸩)
    (D Q C A : (ResidueField E)⸨X⸩)
    (hc0ord : c0.order = -((d : Nat) : Int))
    (hcrem : c - selectedCFieldAtRadius F d (statDepth m w d) R rhoF c0 ∈
      lattice F (1 - (statDepth m w d : Int)))
    (hQord : Q.order = -((w + d : Nat) : Int))
    (hD :
      D = shiftedFiniteJet (w : Int) R
        (canonicalExtensionJet E e he h3E w R hprec
          PsiE hPsiE psiE hcondE pi hpi))
    (hW :
      W0 = finiteJet R
        (canonicalBaseJetAtRadius F e he h3F R hprec
          PsiF hPsiF psiF hcondF rhoF hrhoF))
    (r : ResidueField F ≃+* ResidueField E)
    (hr : ∀ z : ResidueField F, r z = extensionResidueMap F E z)
    (hcompat : ∀ z : ResidueField F, PsiE (r z) = PsiF z)
    (hcube : ∀ z : ResidueField E, PsiE (z ^ 3) = PsiE z)
    (hDQ : D * Q = C * A)
    (hC : C ^ 3 = residueLaurentTransport r (dilateLaurentThree c0))
    (hA : A ^ 3 = residueLaurentTransport r (dilateLaurentThree W0))
    (δ : Int)
    (hδ : δ = (w : Int) + 2)
    (hδord : ord E (Polynomial.aeval (pi : E)
        (Polynomial.derivative (minpoly F (pi : E)))) =
      (δ : WithTop Int))
    (q_c : E) (X : Set E)
    (hX : ∀ x : E, x ∈ lattice E (statDepth m w d : Int) → x ∈ X)
    (hcertificate : ∀ x ∈ X,
      psiF.character (Algebra.trace F E (q_c * x)) =
        psiF.character (c * Algebra.norm F x))
    (hqc_mem : q_c ∈
      lattice E ((1 - (w : Int)) - (((d + 1 : Nat) : Int))))
    (hjdClass : (statDepth m w d : Int) ≤ (d : Int) + 1) :
    latticeQuotientMk E (sub_le_sub_left hjdClass (1 - (w : Int)))
        ⟨q_c, hqc_mem⟩ =
      latticeQuotientMk E (sub_le_sub_left hjdClass (1 - (w : Int)))
        ⟨selectedQFieldAtRadius E w d (statDepth m w d) R pi Q, by
          have hmem := selectedQFieldAtRadius_mem_lattice E w d
            (statDepth m w d) R hR pi hpi Q
          have hdepth :
              (1 - (w : Int)) - ((d : Int) + 1) =
                -((w + d : Nat) : Int) := by
            push_cast
            ring
          rw [hdepth]
          exact hmem⟩ := by
  have hQeval :=
    selectedQFieldAtRadius_model_evaluation_of_strict_norm_phase
      F E m w d R hw hmw hm3w hprime hj hdeg hres hcharE e he h3F h3E
      hprec hR PsiF hPsiF PsiE hPsiE psiF hcondF psiE hcondE rhoF hrhoF
      pi hpi hnormrho c hc c0 W0 D Q C A hc0ord hcrem hQord hD hW r hr
      hcompat hcube hDQ hC hA δ hδ hδord
  have hQevalUnits : ∀ x : E, x ∈ lattice E (statDepth m w d : Int) →
      psiE.character
          (selectedQFieldAtRadius E w d (statDepth m w d) R pi Q * x) =
        psiF.character (c * Algebra.norm F x) := by
    intro x hx
    apply Units.ext
    exact hQeval x hx
  exact selected_qc_class_of_trace_and_model_evaluation
    F E psiF psiE htrace (w : Int) (d : Int) (statDepth m w d : Int)
      hcondE hjdClass q_c
      (selectedQFieldAtRadius E w d (statDepth m w d) R pi Q) c X hX
      hcertificate hQevalUnits hqc_mem (by
        have hmem := selectedQFieldAtRadius_mem_lattice E w d
          (statDepth m w d) R hR pi hpi Q
        have hdepth :
            (1 - (w : Int)) - ((d : Int) + 1) =
              -((w + d : Nat) : Int) := by
          push_cast
          ring
        rw [hdepth]
        exact hmem)

/-! The same construction can be fed directly to the existing quadratic
phase theorem. -/
theorem trace_and_model_evaluation_imply_negative_quadratic_phase_of_strict_selectedQ
    (F E : Type*) [Field F] [Field E] [CharZero F] [CharZero E]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [Algebra F E] [ValuativeExtension F E] [Module.Free F E]
    [Module.Finite F E] [FiniteDimensional F E] [Algebra.IsSeparable F E]
    (m w d R : Nat)
    (hw : 0 < w) (hmw : 2 * w ≤ m) (hm3w : m < 3 * w)
    (hprime : ¬ 3 ∣ m) (hj : statDepth m w d ≤ d)
    (hdeg : Module.finrank F E = 3)
    (hres : residueDegree F E = 1)
    (hcharE : CharP (ResidueField E) 3)
    (e : Int) (he : 0 < e)
    (h3F : ord F (3 : F) = (e : WithTop Int))
    (h3E : ord E (3 : E) = ((3 * e : Int) : WithTop Int))
    (hprec : (((R + 1 : Nat) : Int)) ≤ e)
    (hR : d - statDepth m w d ≤ R)
    (PsiF : FiniteAddChar (ResidueField F)) (hPsiF : PsiF ≠ 1)
    (PsiE : FiniteAddChar (ResidueField E)) (hPsiE : PsiE ≠ 1)
    (psiF : LocalAddCharData F) (hcondF : psiF.conductor = -1)
    (psiE : LocalAddCharData E)
    (hcondE : psiE.conductor = (w : Int) - 1)
    (htrace : psiE.character = psiF.character.compTrace)
    (rhoF : ringOfIntegers F)
    (hrhoF : (ValuativeRel.valuation F).IsUniformizer (rhoF : F))
    (pi : ringOfIntegers E)
    (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
    (hnormrho : (rhoF : F) = Algebra.norm F (pi : E))
    (c : F) (hc : ord F c = ((-(d : Int)) : WithTop Int))
    (c0 W0 : (ResidueField F)⸨X⸩)
    (D Q C A : (ResidueField E)⸨X⸩)
    (hc0ord : c0.order = -((d : Nat) : Int))
    (hcrem : c - selectedCFieldAtRadius F d (statDepth m w d) R rhoF c0 ∈
      lattice F (1 - (statDepth m w d : Int)))
    (hQord : Q.order = -((w + d : Nat) : Int))
    (hD :
      D = shiftedFiniteJet (w : Int) R
        (canonicalExtensionJet E e he h3E w R hprec
          PsiE hPsiE psiE hcondE pi hpi))
    (hW :
      W0 = finiteJet R
        (canonicalBaseJetAtRadius F e he h3F R hprec
          PsiF hPsiF psiF hcondF rhoF hrhoF))
    (r : ResidueField F ≃+* ResidueField E)
    (hr : ∀ z : ResidueField F, r z = extensionResidueMap F E z)
    (hcompat : ∀ z : ResidueField F, PsiE (r z) = PsiF z)
    (hcube : ∀ z : ResidueField E, PsiE (z ^ 3) = PsiE z)
    (hDQ : D * Q = C * A)
    (hC : C ^ 3 = residueLaurentTransport r (dilateLaurentThree c0))
    (hA : A ^ 3 = residueLaurentTransport r (dilateLaurentThree W0))
    (δ : Int)
    (hδ : δ = (w : Int) + 2)
    (hδord : ord E (Polynomial.aeval (pi : E)
        (Polynomial.derivative (minpoly F (pi : E)))) =
      (δ : WithTop Int))
    (q_c : E) (X : Set E)
    (hX : ∀ x : E, x ∈ lattice E (statDepth m w d : Int) → x ∈ X)
    (hcertificate : ∀ x ∈ X,
      psiF.character (Algebra.trace F E (q_c * x)) =
        psiF.character (c * Algebra.norm F x))
    (hqc_mem : q_c ∈
      lattice E ((1 - (w : Int)) - (((d + 1 : Nat) : Int))))
    (S : Int) (xnu : E)
    (hxnu : ord E xnu = ((-S : Int) : WithTop Int))
    (h2 : ord E (2 : E) = (0 : WithTop Int))
    (hjPhase : (statDepth m w d : Int) ≤ S - (w : Int) - (d : Int)) :
    psiE.character
        (-((selectedQFieldAtRadius E w d (statDepth m w d) R pi Q) ^ 2 /
          ((2 : E) * xnu))) =
      psiE.character (-(q_c ^ 2 / ((2 : E) * xnu))) := by
  have hQeval :=
    selectedQFieldAtRadius_model_evaluation_of_strict_norm_phase
      F E m w d R hw hmw hm3w hprime hj hdeg hres hcharE e he h3F h3E
      hprec hR PsiF hPsiF PsiE hPsiE psiF hcondF psiE hcondE rhoF hrhoF
      pi hpi hnormrho c hc c0 W0 D Q C A hc0ord hcrem hQord hD hW r hr
      hcompat hcube hDQ hC hA δ hδ hδord
  have hQevalUnits : ∀ x : E, x ∈ lattice E (statDepth m w d : Int) →
      psiE.character
          (selectedQFieldAtRadius E w d (statDepth m w d) R pi Q * x) =
        psiF.character (c * Algebra.norm F x) := by
    intro x hx
    apply Units.ext
    exact hQeval x hx
  have hQmem : selectedQFieldAtRadius E w d (statDepth m w d) R pi Q ∈
      lattice E ((1 - (w : Int)) - (((d + 1 : Nat) : Int))) := by
    have hmem := selectedQFieldAtRadius_mem_lattice E w d
      (statDepth m w d) R hR pi hpi Q
    have hdepth :
        (1 - (w : Int)) - ((d : Int) + 1) =
          -((w + d : Nat) : Int) := by
      push_cast
      ring
    have hcast : (((d + 1 : Nat) : Int)) = (d : Int) + 1 := by
      push_cast
      rfl
    rw [hcast]
    rw [hdepth]
    exact hmem
  exact trace_and_model_evaluation_imply_negative_quadratic_phase
    F E psiF psiE htrace (w : Int) (d : Int) S (statDepth m w d : Int)
      hcondE (by omega)
      q_c (selectedQFieldAtRadius E w d (statDepth m w d) R pi Q) xnu c X hX
      hcertificate hQevalUnits hqc_mem hQmem hxnu h2 hjPhase

end GL3LLC.StationarySelectedQCompletion
