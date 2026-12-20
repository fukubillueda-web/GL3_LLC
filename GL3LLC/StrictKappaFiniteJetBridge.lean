import GL3LLC.StrictKappaParameterChange
import Mathlib.Tactic

open LanglandsFirstMainLemma
open scoped LaurentSeries PowerSeries BigOperators

namespace GL3LLC.StrictKappaFiniteJetBridge

open GL3LLC.StrictKappaParameterChange
open GL3LLC.LocalCorrectionCharacter
open GL3LLC.TruncatedCorrection

section LocalJet

variable (K : Type*) [Field K] [CharZero K]
  [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

noncomputable def localFiniteJet (D : KappaData K) (u : Kˣ) :
    TruncatedPowerSeriesUnits (ResidueField K) (D.n + 1) :=
  ringUnitToTruncatedFormal K D.e D.he D.h3 (D.n + 1)
    (Nat.succ_pos D.n) D.hprec D.pi D.hpi
    (unitGroupMulEquivRingOfIntegers K
      (unitGroupUnitPart K D.pi D.hpi u))

noncomputable def localFiniteJetCharacter (D : KappaData K) :
    TruncatedPowerSeriesUnits (ResidueField K) (D.n + 1) →* ℂˣ :=
  truncatedCorrectionCharacter D.Psi D.H D.n D.hH D.hHord

theorem kappaBeta_eq_localFiniteJetCharacter
    (D : KappaData K) (u : Kˣ) :
    KappaData.kappa K D u =
      localFiniteJetCharacter K D (localFiniteJet K D u) := by
  rw [KappaData.kappa, ManuscriptCorrectionCharacter.kappaBeta,
    LocalCorrectionCharacter.correctionCharacterOnUnits_eq_unitPart]
  rfl

end LocalJet

section ResidueIdentification

variable (F E E' : Type*)
  [Field F] [Field E] [Field E'] [CharZero F] [CharZero E] [CharZero E']
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [ValuativeRel E'] [TopologicalSpace E'] [IsNonarchimedeanLocalField E']
  [Algebra F E] [Algebra F E']
  [ValuativeExtension F E] [ValuativeExtension F E']
  [Module.Finite F E] [Module.Finite F E']

noncomputable def residueIdentification_of_cubic
    (hdegree : Module.finrank F E = 3)
    (hdegree' : Module.finrank F E' = 3)
    (hram : ramificationIndex F E = 3)
    (hram' : ramificationIndex F E' = 3) :
    ResidueField E' ≃+* ResidueField E :=
  (CorrectionFieldJets.residueFieldEquiv_of_cubic_totally_ramified
      F E' hdegree' hram').symm.trans
    (CorrectionFieldJets.residueFieldEquiv_of_cubic_totally_ramified
      F E hdegree hram)

theorem residueIdentification_of_cubic_apply_base
    (hdegree : Module.finrank F E = 3)
    (hdegree' : Module.finrank F E' = 3)
    (hram : ramificationIndex F E = 3)
    (hram' : ramificationIndex F E' = 3) (z : ResidueField F) :
    residueIdentification_of_cubic F E E' hdegree hdegree' hram hram'
        ((CorrectionFieldJets.residueFieldEquiv_of_cubic_totally_ramified
          F E' hdegree' hram') z) =
      (CorrectionFieldJets.residueFieldEquiv_of_cubic_totally_ramified
        F E hdegree hram) z := by
  simp [residueIdentification_of_cubic]

end ResidueIdentification

section Transport

variable {k k' : Type*} [Field k] [Field k']

noncomputable def transportPowerSeriesUnits
    (ρ : k' ≃+* k) : (k'⟦X⟧)ˣ →* (k⟦X⟧)ˣ :=
  Units.map (PowerSeries.map ρ.toRingHom).toMonoidHom

noncomputable def transportTruncatedUnits
    (ρ : k' ≃+* k) (N : ℕ) :
    TruncatedPowerSeriesUnits k' N →* TruncatedPowerSeriesUnits k N := by
  let f : (k'⟦X⟧)ˣ →* TruncatedPowerSeriesUnits k N :=
    (QuotientGroup.mk' (truncatedUnitKernel k N)).comp
      (transportPowerSeriesUnits ρ)
  apply QuotientGroup.lift (truncatedUnitKernel k' N) f
  intro u hu
  change QuotientGroup.mk' (truncatedUnitKernel k N)
      (transportPowerSeriesUnits ρ u) = 1
  apply (QuotientGroup.eq_one_iff _).2
  rw [mem_truncatedUnitKernel_iff_X_pow_dvd N u] at hu
  rw [mem_truncatedUnitKernel_iff_X_pow_dvd N]
  obtain ⟨v, hv⟩ := hu
  refine ⟨PowerSeries.map ρ.toRingHom v, ?_⟩
  change PowerSeries.map ρ.toRingHom (u : k'⟦X⟧) - 1 =
    (PowerSeries.X : k⟦X⟧) ^ N * PowerSeries.map ρ.toRingHom v
  have hmap := congrArg (PowerSeries.map ρ.toRingHom) hv
  simpa [map_sub, map_mul, PowerSeries.map_X, map_pow] using hmap

@[simp] theorem transportTruncatedUnits_mk
    (ρ : k' ≃+* k) (N : ℕ) (u : (k'⟦X⟧)ˣ) :
    transportTruncatedUnits ρ N
        (QuotientGroup.mk' (truncatedUnitKernel k' N) u) =
      QuotientGroup.mk' (truncatedUnitKernel k N)
        (transportPowerSeriesUnits ρ u) := by
  change (QuotientGroup.mk' (truncatedUnitKernel k N))
      (transportPowerSeriesUnits ρ u) = _
  rfl

end Transport

section TwoFieldBridge

variable (F E E' A : Type*)
  [Field F] [Field E] [Field E'] [Field A]
  [CharZero F] [CharZero E] [CharZero E'] [CharZero A]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [ValuativeRel E'] [TopologicalSpace E'] [IsNonarchimedeanLocalField E']
  [ValuativeRel A] [TopologicalSpace A] [IsNonarchimedeanLocalField A]
  [Algebra F E] [Algebra F E'] [Algebra F A]

structure CommonFiniteJetInput
    (C : CitedStrictParameterChange F E E' A)
    (D : KappaData E) (D' : KappaData E') where
  hdepth : D'.n = D.n
  residue : ResidueField E' ≃+* ResidueField E

noncomputable def commonFiniteJet
    (B : CommonFiniteJetInput F E E' A C D D') : Eˣ →
      TruncatedPowerSeriesUnits (ResidueField E) (D.n + 1) :=
  localFiniteJet E D

noncomputable def commonFiniteJet'
    (B : CommonFiniteJetInput F E E' A C D D') : E'ˣ →
      TruncatedPowerSeriesUnits (ResidueField E) (D.n + 1) :=
  fun u' => by
    rw [← B.hdepth]
    exact transportTruncatedUnits B.residue (D'.n + 1)
      (localFiniteJet E' D' u')

theorem commonFiniteJet_eq_of_ambient_congruent
    (C : CitedStrictParameterChange F E E' A)
    (D : KappaData E) (D' : KappaData E')
    (B : CommonFiniteJetInput F E E' A C D D')
    (u : Eˣ) (u' : E'ˣ)
    (hcoordinate : ∀ (u : Eˣ) (u' : E'ˣ),
      CongruentAtDepth ((D.n + 1 : ℕ) : ℤ)
        (C.ι (u : E)) (C.ι' (u' : E')) →
      localFiniteJet E D u =
        (by
          rw [← B.hdepth]
          exact transportTruncatedUnits B.residue (D'.n + 1)
            (localFiniteJet E' D' u')))
    (hclose : CongruentAtDepth ((D.n + 1 : ℕ) : ℤ)
      (C.ι (u : E)) (C.ι' (u' : E'))) :
    commonFiniteJet F E E' A (C := C) (D := D) (D' := D') B u =
      commonFiniteJet' F E E' A (C := C) (D := D) (D' := D') B u' := by
  exact hcoordinate u u' hclose

theorem kappaBeta_eq_commonFiniteJetCharacter
    (C : CitedStrictParameterChange F E E' A)
    (D : KappaData E) (D' : KappaData E')
    (B : CommonFiniteJetInput F E E' A C D D')
    (u : Eˣ) :
    KappaData.kappa E D u =
      localFiniteJetCharacter E D
        (commonFiniteJet F E E' A (C := C) (D := D) (D' := D') B u) := by
  exact kappaBeta_eq_localFiniteJetCharacter E D u

theorem kappaBeta_eq_commonFiniteJetCharacter'
    (C : CitedStrictParameterChange F E E' A)
    (D : KappaData E) (D' : KappaData E')
    (B : CommonFiniteJetInput F E E' A C D D')
    (hformal : ∀ q : TruncatedPowerSeriesUnits (ResidueField E') (D'.n + 1),
      localFiniteJetCharacter E D
          (by
            rw [← B.hdepth]
            exact transportTruncatedUnits B.residue (D'.n + 1) q) =
        localFiniteJetCharacter E' D' q)
    (u' : E'ˣ) :
    KappaData.kappa E' D' u' =
      localFiniteJetCharacter E D
        (commonFiniteJet' F E E' A (C := C) (D := D) (D' := D') B u') := by
  rw [kappaBeta_eq_localFiniteJetCharacter E' D' u']
  symm
  exact hformal (localFiniteJet E' D' u')

theorem kappaBeta_eq_of_commonFiniteJet
    (C : CitedStrictParameterChange F E E' A)
    (D : KappaData E) (D' : KappaData E')
    (B : CommonFiniteJetInput F E E' A C D D')
    (hformal : ∀ q : TruncatedPowerSeriesUnits (ResidueField E') (D'.n + 1),
      localFiniteJetCharacter E D
          (by
            rw [← B.hdepth]
            exact transportTruncatedUnits B.residue (D'.n + 1) q) =
        localFiniteJetCharacter E' D' q)
    (u : Eˣ) (u' : E'ˣ)
    (hcoordinate : ∀ (u : Eˣ) (u' : E'ˣ),
      CongruentAtDepth ((D.n + 1 : ℕ) : ℤ)
        (C.ι (u : E)) (C.ι' (u' : E')) →
      localFiniteJet E D u =
        (by
          rw [← B.hdepth]
          exact transportTruncatedUnits B.residue (D'.n + 1)
            (localFiniteJet E' D' u')))
    (hclose : CongruentAtDepth ((D.n + 1 : ℕ) : ℤ)
      (C.ι (u : E)) (C.ι' (u' : E'))) :
    KappaData.kappa E D u = KappaData.kappa E' D' u' := by
  rw [kappaBeta_eq_commonFiniteJetCharacter F E E' A C D D' B u,
    kappaBeta_eq_commonFiniteJetCharacter' F E E' A C D D' B hformal u']
  exact congrArg (localFiniteJetCharacter E D)
    (commonFiniteJet_eq_of_ambient_congruent F E E' A C D D' B u u'
      hcoordinate hclose)

structure MatchedDegreeTwoPrincipalUnits
    (C : CitedStrictParameterChange F E E' A)
    (D : KappaData E) (D' : KappaData E')
    (B : CommonFiniteJetInput F E E' A C D D') where
  f : Polynomial F
  degree : f.natDegree ≤ 2
  x : E
  x' : E'
  x_eq : x = Polynomial.aeval C.beta f
  x'_eq : x' = Polynomial.aeval C.beta' f
  hval : ((C.j : ℤ) : WithTop ℤ) ≤ ord E x
  hval' : ((C.j : ℤ) : WithTop ℤ) ≤ ord E' x'
  u : Eˣ
  u' : E'ˣ
  u_eq : (u : E) = 1 + x
  u'_eq : (u' : E') = 1 + x'
  unitClose : CongruentAtDepth ((D.n + 1 : ℕ) : ℤ)
    (C.ι (u : E)) (C.ι' (u' : E'))

theorem kappaBeta_eq_of_matched_degree_two
    (C : CitedStrictParameterChange F E E' A)
    (D : KappaData E) (D' : KappaData E')
    (B : CommonFiniteJetInput F E E' A C D D')
    (hformal : ∀ q : TruncatedPowerSeriesUnits (ResidueField E') (D'.n + 1),
      localFiniteJetCharacter E D
          (by
            rw [← B.hdepth]
            exact transportTruncatedUnits B.residue (D'.n + 1) q) =
        localFiniteJetCharacter E' D' q)
    (hcoordinate : ∀ (u : Eˣ) (u' : E'ˣ),
      CongruentAtDepth ((D.n + 1 : ℕ) : ℤ)
        (C.ι (u : E)) (C.ι' (u' : E')) →
      localFiniteJet E D u =
        (by
          rw [← B.hdepth]
          exact transportTruncatedUnits B.residue (D'.n + 1)
            (localFiniteJet E' D' u')))
    (M : MatchedDegreeTwoPrincipalUnits F E E' A C D D' B) :
    KappaData.kappa E D M.u = KappaData.kappa E' D' M.u' := by
  exact kappaBeta_eq_of_commonFiniteJet F E E' A C D D' B hformal
    M.u M.u' hcoordinate M.unitClose

end TwoFieldBridge

end GL3LLC.StrictKappaFiniteJetBridge
