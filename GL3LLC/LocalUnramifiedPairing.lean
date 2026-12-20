import GL3LLC.LocalOrbits
import GL3LLC.LocalUnramEpsilon

/-!
# Theorem 7.1, with the direct local factor computation in all characteristics

The intermediate factor is the rank-one epsilon factor on the extension.
The compact induction comes from the local parametrization on precisely
the same orbit, without a comparison with a second correspondence.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.RankThree.LocalPair

open LocalWeil CubicInductionConstant ArtinTraceCharacter

variable (F L : Type) [Field F] [Field L]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra F L] [ValuativeExtension F L] [Module.Finite F L] [IsGalois F L]
  (hdeg : Module.finrank F L = 3) (hres : residueDegree F L = 3)


variable (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1)

include hψ

set_option maxHeartbeats 600000

theorem orbit_match (ξ : Reg F L) :
    Match ψ (BH.naive F (unramifiedPair F L hdeg hres ξ).parameter).val
      (induction F L hdeg ξ).cls := by
  let P := unramifiedPair F L hdeg hres ξ
  constructor
  · haveI : IsGalois F P.E := inferInstanceAs (IsGalois F L)
    have h := localEquiv_scalar P.parameter
    rw [localEquiv_unramified] at h
    exact h
  · intro ν s
    obtain ⟨Γ⟩ := AdmissibleGamma.exists_admissible (F := L)
      (χ := canonicalLocalQuasiCharData L (ξ.val * ν.compNorm)) (ψ := traceAddCharData F L ψ)
    exact (LocalCyclic.unramified_cubic_epsilon F L hdeg hres ψ ξ.val ν Γ s).trans
      (LocalUnram.direct_epsilon F L hdeg hres ξ ν ψ hψ Γ s).symm

/-- The two assignments, their graph and the central character and Swan
identities in thm:unramified-cubic-pairing. -/
theorem unramified_cubic_pairing (ξ : Reg F L) :
    let r := (weilEquiv F L hdeg hres (orbit F L ξ)).val
    let a := (orbitEquiv F L hdeg hres (orbit F L ξ)).val
    let m := 3 * ((canonicalLocalQuasiCharData L ξ.val).conductor - 1)
    Match ψ a r ∧ a.Scalar r.det ∧
      (∀ t, r.det t = ξ.val (Units.map (algebraMap F L).toMonoidHom t)) ∧
      r.swan = m ∧ a.swan = m := by
  let R := induction F L hdeg ξ
  let P := unramifiedPair F L hdeg hres ξ
  have hm : Match ψ (BH.naive F P.parameter).val R.cls := by
    exact orbit_match F L hdeg hres ψ hψ ξ
  have hs : R.cls.swan = 3 * ((canonicalLocalQuasiCharData L ξ.val).conductor - 1) := by
    rw [R.swan_cls ψ]
    exact LocalCyclic.unramified_cubic_swan F L hdeg hres
      ψ hψ (canonicalLocalQuasiCharData L ξ.val)
      (regular_conductor_pos F L hdeg (canonicalLocalQuasiCharData L ξ.val) ξ.property)
      ((irreducible_induced_iff F L hdeg ξ.val).mpr ξ.property)
  refine ⟨hm,hm.1,?_,hs,(hm.swan hψ).symm.trans hs⟩
  intro t
  obtain ⟨g,rfl⟩ := (reciprocity F).1 t
  change R.det (recMap F g) = _
  rw [← lift_apply, ← R.det_spec]
  exact determinant_induced_of_odd F L (by rw [hdeg]; decide) ξ.val g

/-- The two equalities of (unram-all-twists), including the intermediate
line with its trace character and all three standard L-factors. -/
theorem unramified_all_twists (ξ : Reg F L) (ν : ContinuousQuasiChar F)
    (Γ : AdmissibleGamma L (canonicalLocalQuasiCharData L (ξ.val * ν.compNorm))
      (traceAddCharData F L ψ)) (s : ℂ) (Φ : W F) (π : Lˣ) :
    let r := (weilEquiv F L hdeg hres (orbit F L ξ)).val
    let a := (orbitEquiv F L hdeg hres (orbit F L ξ)).val
    let χ := canonicalLocalQuasiCharData L (ξ.val * ν.compNorm)
    (a.twist ν).eps ψ s = lineEpsilon L χ (traceAddCharData F L ψ) Γ s ∧
    lineEpsilon L χ (traceAddCharData F L ψ) Γ s = (r.twist ν).eps ψ s ∧
    (a.twist ν).standardL s = 1 ∧ lineL L χ π s = 1 ∧ (r.twist ν).standardL Φ s = 1 := by
  have h := (unramified_cubic_pairing F L hdeg hres ψ hψ ξ).1
  have he := LocalCyclic.unramified_cubic_epsilon F L hdeg hres ψ ξ.val ν Γ s
  exact ⟨(h.2 ν s).symm.trans he,he.symm,AutoClass.standardL_eq_one _ _,
    regular_lineL F L hdeg ξ.val ξ.property ν π s,
    (induction F L hdeg ξ).cls.standardL_twist ν Φ s⟩

theorem unramified_graph (x y : Orbit F L) :
    Match ψ (orbitEquiv F L hdeg hres x).val (weilEquiv F L hdeg hres y).val ↔ x = y := by
  obtain ⟨ξ,rfl⟩ := orbit_surjective F L y
  have h := (unramified_cubic_pairing F L hdeg hres ψ hψ ξ).1
  exact ⟨fun k => (orbitEquiv F L hdeg hres).injective (Subtype.ext
    (k.unique_auto h hψ)), fun e => e.symm ▸ h⟩

variable {F ψ}

theorem naive_match_of_three [CharP (ResidueField F) 3] (r : TameWeil F) :
    Match ψ (BH.naive F r).val r.val := by
  obtain ⟨L,_,_,_,_,_,_,_,_,hd,hf⟩ := exists_unramified_cubic F
  obtain ⟨x,hx⟩ := (weilEquiv F L hd hf).surjective (tameWeilEquiv F r)
  obtain ⟨ξ,rfl⟩ := orbit_surjective F L x
  have he : (unramifiedPair F L hd hf ξ).parameter = r := by
    have hval := congrArg Subtype.val hx
    exact Subtype.ext hval
  rw [← he]
  exact orbit_match F L hd hf ψ hψ ξ

end GL3LLC.RankThree.LocalPair
