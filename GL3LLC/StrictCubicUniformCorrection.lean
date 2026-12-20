import GL3LLC.StrictCubicKappaValue

/-!
# One strict correction character for all twists

The base uniformizer in every stationary witness equals Norm(pi).
Consequently the two canonical jets and the resulting character are
independent of the twist. We construct this character before quantifying
over the twists and prove the formula for every norm-dual representative.
-/

open LanglandsFirstMainLemma
open scoped BigOperators LaurentSeries PowerSeries

namespace GL3LLC.StrictCubicKappa

open GL3LLC.CorrectionCharacter
open GL3LLC.FormalResidue
open GL3LLC.LocalCorrectionCharacter
open GL3LLC.ResidualCharThree
open GL3LLC.ManuscriptCorrectionCharacter
open GL3LLC.StationaryFieldFormalEvaluation
open GL3LLC.StrictKappaTransportCompatibility
open GL3LLC.CubicStationaryArithmetic
open GL3LLC.StationaryNormUniformizerChoice
open GL3LLC.StationaryCanonicalNormalizedCubic
open GL3LLC.StationaryActualKappaEvaluation
open GL3LLC.StationaryCanonicalCharacterNormalization
open StationaryNormalizedCubicKappa StationaryNormalizedCubicLocalConstant
open StationaryActualBetaOrder

set_option maxHeartbeats 1200000 in
theorem exists_uniform_correction
    (F E : Type) [Field F] [Field E] [CharZero F] [CharZero E]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [Algebra F E] [ValuativeExtension F E] [Module.Free F E]
    [Module.Finite F E] [Algebra.IsSeparable F E]
    [IsTopologicalRing F] [IsModuleTopology F E]
    [CharP (ResidueField E) 3] [Fintype (ResidueField E)]
    (hdegree : Module.finrank F E = 3) (hres : residueDegree F E = 1)
    (hchar : residueCharacteristic F = 3)
    (e : ℤ) (he : 0 < e)
    (h3F : ord F (3 : F) = (e : WithTop ℤ))
    (h3E : ord E (3 : E) = ((3 * e : ℤ) : WithTop ℤ))
    (w m : ℕ) (hw : 0 < w) (hmw : 2 * w < m) (hm3w : m < 3 * w)
    (hprime : ¬ 3 ∣ m)
    (PsiF : FiniteAddChar (ResidueField F)) (hPsiF : PsiF ≠ 1)
    (psi0 : FiniteAddChar (ZMod 3))
    (hPsiE : absoluteTraceAddCharThree (ResidueField E) psi0 ≠ 1)
    (psiF : LocalAddCharData F) (hcondF : psiF.conductor = -1)
    (hnormF : ∀ z : ResidueField F,
      (psiF.character (teichmuller F z : F) : ℂ) = PsiF z)
    (psiE : LocalAddCharData E) (hcondE : psiE.conductor = (w : ℤ) - 1)
    (htrace : psiE.character = psiF.character.compTrace)
    (pi : ringOfIntegers E)
    (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
    (hderiv : ord E (Polynomial.aeval (pi : E)
      (Polynomial.derivative (minpoly F (pi : E)))) =
        (((w : ℤ) + 2) : WithTop ℤ))
    (a : ResidueField E) (ha : a ≠ 0)
    (r : ResidueField F ≃+* ResidueField E)
    (hr : ∀ z : ResidueField F, r z = extensionResidueMap F E z)
    (hcompat : ∀ z : ResidueField F,
      absoluteTraceAddCharThree (ResidueField E) psi0 (r z) = PsiF z) :
    let R := corrR m w
    let n := 3 * w - m
    let beta : E := (teichmuller E a : E) * (pi : E) ^ (-(m : ℤ))
    ∃ (hprec : ((R + 1 : ℕ) : ℤ) ≤ e)
      (rho : ringOfIntegers F)
      (hrho : (ValuativeRel.valuation F).IsUniformizer (rho : F))
      (W0 : (ResidueField F)⸨X⸩) (D : (ResidueField E)⸨X⸩),
      (rho : F) = Algebra.norm F (pi : E) ∧
      W0 = finiteJet R (canonicalBaseJetAtRadius
        F e he h3F R hprec PsiF hPsiF psiF hcondF rho hrho) ∧
      W0.coeff 0 = 1 ∧
      D = shiftedFiniteJet (w : ℤ) R (canonicalExtensionJet
        E e he h3E w R hprec (absoluteTraceAddCharThree (ResidueField E) psi0)
          hPsiE psiE hcondE pi hpi) ∧
      ∃ (hn : 0 < n) (hkprec : ((n + 1 : ℕ) : ℤ) ≤ 3 * e)
        (hH : actualNegativeCorrectionCoefficient (m : ℤ) a
          (residueLaurentTransport r (dilateLaurentThree W0)) D ≠ 0)
        (hHord : (actualNegativeCorrectionCoefficient (m : ℤ) a
          (residueLaurentTransport r (dilateLaurentThree W0)) D).order = -(n : ℤ)),
        let k := continuousKappa E (3 * e) (mul_pos (by norm_num) he) h3E pi hpi
          (absoluteTraceAddCharThreeUnits (ResidueField E) psi0)
          (actualNegativeCorrectionCoefficient (m : ℤ) a
            (residueLaurentTransport r (dilateLaurentThree W0)) D)
          n hn hkprec hH hHord
        (∀ t : Fˣ, k (Units.map (algebraMap F E).toMonoidHom t) = 1) ∧
        k (normalizedBetaUnit E pi hpi a ha (m : ℤ)) = 1 ∧
        ∀ (d : ℕ) (c : F),
          ((d = 0 ∧ c = 0) ∨ (0 < d ∧ ord F c = ((-(d : ℤ)) : WithTop ℤ))) →
          ∀ (x : Eˣ), (x : E) = beta + algebraMap F E c →
          ∀ (q : E), q ∈ lattice E (-((w : ℤ) + d)) →
          (∀ y : E, y ∈ lattice E (statDepth m w d : ℤ) →
            psiE.character (q * y) = psiF.character (c * Algebra.norm F y)) →
          (psiE.character (-(q ^ 2 / (2 * (x : E)))) : ℂ) = (k x : ℂ) := by
  dsimp only
  have hweak := le_of_lt hmw
  have hdata := fun (d : ℕ) (c : F) (hc : ord F c = ((-(d : ℤ)) : WithTop ℤ)) =>
    exists_normalized_cubic_stationary_phase_eq_actual_kappa
      F E hdegree hres hchar e he h3F h3E w m d hw hweak hm3w hprime
      PsiF hPsiF psi0 hPsiE psiF hcondF hnormF psiE hcondE htrace
      pi hpi hderiv a ha c hc r hr hcompat
  obtain ⟨hprec, rho, hrho, _, _, W0, D, _, _, _,
      hnorm, _, _, _, _, _, _, hW, hWnorm, hD, _, _, _, _, _, _, _, _, _,
      hn, hkprec, hH, hHord, _, _, _⟩ := hdata 0 1 (by simp)
  refine ⟨hprec, rho, hrho, W0, D, hnorm, hW, hWnorm, hD,
    hn, hkprec, hH, hHord, ?_⟩
  let H := actualNegativeCorrectionCoefficient (m : ℤ) a
    (residueLaurentTransport r (dilateLaurentThree W0)) D
  let P := absoluteTraceAddCharThreeUnits (ResidueField E) psi0
  let k := continuousKappa E (3 * e) (mul_pos (by norm_num) he) h3E pi hpi
    P H (3 * w - m) hn hkprec hH hHord
  let b := normalizedBetaUnit E pi hpi a ha (m : ℤ)
  have hb := normalizedBeta_val E pi hpi a ha m
  have hkF := base_restriction E F hdegree hres hchar e he h3E w m hmw hm3w hprime
    pi hpi hderiv P H hkprec hH hHord
  have hkb : k b = 1 := kappaBeta_normalizedBeta_one E (3 * e) (by omega) h3E
    pi hpi P H _ hn hkprec hH hHord a ha m
  refine ⟨hkF, hkb, ?_⟩
  intro d c hc x hx q hq hdual
  have hfund := finrank_eq_ramificationIndex_mul_residueDegree F E
  have hram : ramificationIndex F E = 3 := by
    rw [hdegree, hres, mul_one] at hfund
    exact hfund.symm
  have hbeta := teichmuller_uniformizer_zpow_order E m pi hpi a ha
  have hxord : ord E (x : E) = ((-(S m d : ℤ) : ℤ) : WithTop ℤ) := by
    rw [hx]
    rcases hc with ⟨rfl, rfl⟩ | ⟨_, hv⟩
    · simpa [S] using hbeta
    · exact StationaryActualDenominatorCompletion.actualStationaryXnu_order
        F E m d hprime hram _ c hbeta hv
  have hj : (statDepth m w d : ℤ) ≤ (S m d : ℤ) - (w : ℤ) - d := by
    have hd := (stationary_basic (d := d) (by omega : 0 < m) hw hweak hprime).1
    have hjNat : statDepth m w d ≤ kstar m w d := Nat.min_le_left _ _
    unfold nstar at hd
    unfold kstar at hjNat
    omega
  have replace_q (q' : E) (hq' : q' ∈ lattice E (-((w : ℤ) + d)))
      (hd' : ∀ y : E, y ∈ lattice E (statDepth m w d : ℤ) →
        psiE.character (q' * y) = psiF.character (c * Algebra.norm F y)) :=
    negative_quadratic_phase_eq_of_pairing_agreement E psiE
      (w : ℤ) (d : ℤ) (S m d : ℤ) (statDepth m w d : ℤ) hcondE
      q' q (x : E) hq' hq (fun y hy => (hdual y hy).trans (hd' y hy).symm)
      hxord (ord_two_eq_zero_of_residue_char_three E) hj
  rcases hc with ⟨_, rfl⟩ | ⟨_, hv⟩
  · have hxb : x = b := by
      apply Units.ext
      rw [hx, map_zero, add_zero]
      exact hb.symm
    rw [replace_q 0 (zero_mem _) (by intros; simp)]
    change (psiE.character (-(0 ^ 2 / (2 * (x : E)))) : ℂ) = (k x : ℂ)
    rw [hxb, hkb]
    simp
  obtain ⟨hp', rho', hrho', _, _, W', D', _, _, q',
      hnorm', _, _, _, _, _, _, hW', _, hD', _, _, _, _, _, _, _, hq', hdual',
      hn', hkprec', hH', hHord', u, hu, hkappa⟩ := hdata d c hv
  have hrhoeq : rho' = rho := Subtype.ext (hnorm'.trans hnorm.symm)
  subst hrhoeq
  have heqW : W' = W0 := hW'.trans hW.symm
  have heqD : D' = D := hD'.trans hD.symm
  subst heqW
  subst heqD
  let t := Units.mk0 c ((ord_ne_top_iff F).mp (by rw [hv]; simp))
  have hx' : (x : E) = (b : E) + algebraMap F E (t : F) := by
    rw [show (b : E) = _ from hb]
    exact hx
  have hu' : ((u : ringOfIntegers E) : E) =
      if 3 * d < m then 1 + algebraMap F E (t : F) / (b : E)
      else 1 + (b : E) / algebraMap F E (t : F) := by
    rw [show (b : E) = _ from hb]
    exact hu
  have hval := on_twisted_parameter E F k b x t hkb (hkF t) hx' m d u hu'
  rw [replace_q q' hq' hdual', hx]
  change _ = (k x : ℂ)
  rw [hval]
  exact hkappa

end GL3LLC.StrictCubicKappa
