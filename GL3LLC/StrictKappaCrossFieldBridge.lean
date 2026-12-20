import GL3LLC.StrictKappaTransportCompatibility
import Mathlib.Tactic

open LanglandsFirstMainLemma
open scoped LaurentSeries PowerSeries BigOperators

namespace GL3LLC.StrictKappaCrossFieldBridge

open GL3LLC.StrictKappaFiniteJetBridge
open GL3LLC.StrictKappaParameterChange
open GL3LLC.StrictKappaTransportCompatibility
open GL3LLC.TruncatedCorrection

/-!
This module closes the formal-character half of the two-field finite-jet
comparison.  The residue-character and formal-correction transport identities
are explicit hypotheses, while the ambient finite-quotient comparison remains
the cited Iwahori/parameter-change input.  Thus no kappa equality is hidden in
an interface field.
-/

section

variable (F E E' A : Type*)
  [Field F] [Field E] [Field E'] [Field A]
  [CharZero F] [CharZero E] [CharZero E'] [CharZero A]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [ValuativeRel E'] [TopologicalSpace E'] [IsNonarchimedeanLocalField E']
  [ValuativeRel A] [TopologicalSpace A] [IsNonarchimedeanLocalField A]
  [Algebra F E] [Algebra F E'] [Algebra F A]

theorem hformal_of_residue_transport
    (C : CitedStrictParameterChange F E E' A)
    (D : KappaData E) (D' : KappaData E')
    (B : CommonFiniteJetInput F E E' A C D D')
    (hPsi : ∀ z : ResidueField E',
      D.Psi (B.residue z) = D'.Psi z)
    (hHtransport : residueLaurentTransport B.residue D'.H = D.H) :
    ∀ q : TruncatedPowerSeriesUnits (ResidueField E') (D'.n + 1),
      localFiniteJetCharacter E D
          (by
            rw [← B.hdepth]
            exact transportTruncatedUnits B.residue (D'.n + 1) q) =
        localFiniteJetCharacter E' D' q := by
  rcases D with ⟨e, he, h3, pi, hpi, Psi, H, n, hn, hprec, hH, hHord⟩
  rcases D' with ⟨e', he', h3', pi', hpi', Psi', H', n', hn', hprec', hH', hHord'⟩
  rcases B with ⟨hdepth, residue⟩
  cases hdepth
  intro q
  simpa [localFiniteJetCharacter] using
    (truncatedCorrectionCharacter_transport
      residue Psi Psi' hPsi H H' n hH hHord hH' hHord' hHtransport q)

theorem kappaBeta_eq_of_matched_degree_two_with_residue_transport
    (C : CitedStrictParameterChange F E E' A)
    (D : KappaData E) (D' : KappaData E')
    (B : CommonFiniteJetInput F E E' A C D D')
    (hPsi : ∀ z : ResidueField E',
      D.Psi (B.residue z) = D'.Psi z)
    (hHtransport : residueLaurentTransport B.residue D'.H = D.H)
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
  exact GL3LLC.StrictKappaFiniteJetBridge.kappaBeta_eq_of_matched_degree_two
    F E E' A C D D' B
    (hformal_of_residue_transport F E E' A C D D' B hPsi hHtransport)
    hcoordinate M

end

end GL3LLC.StrictKappaCrossFieldBridge
