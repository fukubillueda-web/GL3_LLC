import GL3LLC.TameCorrespondence
import GL3LLC.UnramifiedCubicFactors

/-!
# Unramified cubic correspondence in residue characteristic three

Use the same Galois orbit space on both sides. The compact induction
uses the original regular character. Its coincidence with the image
under the essentially tame correspondence is proved by removing the
rectifier, using the scalar restriction and the odd residue quotient.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.RankThree

open LocalWeil CubicInductionConstant ArtinTraceCharacter

variable (F L : Type) [Field F] [Field L]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra F L] [ValuativeExtension F L] [Module.Finite F L] [IsGalois F L]
  (hdeg : Module.finrank F L = 3) (hres : residueDegree F L = 3)

include hdeg hres in
theorem unramified_admissible_iff (ξ : ContinuousQuasiChar L) :
    Admissible F L ξ ↔ Regular F L ξ := by
  have he : ramificationIndex F L = 1 := by
    rw [finrank_eq_ramificationIndex_mul_residueDegree, hres] at hdeg
    omega
  rw [regular_iff_ne_compNorm F L hdeg]
  exact ⟨fun h => h.1, fun h => ⟨h,fun _ => he⟩⟩

def unramifiedPair (ξ : Reg F L) : Pair F where
  E := L
  degree := hdeg
  tame := by
    have he : ramificationIndex F L = 1 := by
      rw [finrank_eq_ramificationIndex_mul_residueDegree, hres] at hdeg
      omega
    rw [he]
    exact fun h => (residueCharacteristic_prime F).ne_one (Nat.eq_one_of_dvd_one h)
  ξ := ξ.val
  adm := (unramified_admissible_iff F L hdeg hres ξ.val).mpr ξ.property

theorem unramified_naive (ξ : Reg F L) :
    BH.correspondence F (unramifiedPair F L hdeg hres ξ).parameter =
      BH.naive F (unramifiedPair F L hdeg hres ξ).parameter := by
  let P := unramifiedPair F L hdeg hres ξ
  obtain ⟨μ,hμ,hu,hrest,h,he⟩ := P.rectifier
  have hδ : discriminantDet F L = 1 :=
    discriminantDet_eq_one_of_odd F L (by rw [hdeg]; decide)
  have h1 : μ = 1 := by
    apply unramified_rectifier F L hdeg hres μ hμ hu
    intro t
    exact (hrest t).trans (DFunLike.congr_fun hδ t)
  have hprod : μ * P.ξ = P.ξ := by rw [h1]; ext; simp
  have hc : P.change (μ * P.ξ) h = P := by
    have change_eq (ζ : ContinuousQuasiChar P.E) (ha : Admissible F P.E ζ)
        (hz : ζ = P.ξ) : P.change ζ ha = P := by subst ζ; rfl
    exact change_eq _ h hprod
  rw [hc] at he
  exact he

variable [CharP (ResidueField F) 3]

/-- The compact-induction bijection on the same orbit space as induction. -/
noncomputable def autoEquiv : Orbit F L ≃ {a : AutoClass F // a.number = 3} :=
  (weilEquiv F L hdeg hres).trans ((tameWeilEquiv F).symm.trans
    ((BH.naive F).trans (tameAutoEquiv F)))

theorem autoEquiv_orbit (ξ : Reg F L) :
    (autoEquiv F L hdeg hres (orbit F L ξ)).val =
      (BH.naive F (unramifiedPair F L hdeg hres ξ).parameter).val := rfl

variable (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1)

include hψ

set_option maxHeartbeats 360000

/-- The two assignments, their graph and the central character and Swan
identities in thm:unramified-cubic-pairing. -/
theorem unramified_cubic_pairing (ξ : Reg F L) :
    let r := (weilEquiv F L hdeg hres (orbit F L ξ)).val
    let a := (autoEquiv F L hdeg hres (orbit F L ξ)).val
    let m := 3 * ((canonicalLocalQuasiCharData L ξ.val).conductor - 1)
    Match ψ a r ∧ a.Scalar r.det ∧
      (∀ t, r.det t = ξ.val (Units.map (algebraMap F L).toMonoidHom t)) ∧
      r.swan = m ∧ a.swan = m := by
  let R := induction F L hdeg ξ
  let P := unramifiedPair F L hdeg hres ξ
  have hm : Match ψ (BH.naive F P.parameter).val R.cls := by
    have hn : BH.correspondence F P.parameter = BH.naive F P.parameter :=
      unramified_naive F L hdeg hres ξ
    rw [← hn]
    exact tame_matching ψ hψ P.parameter
  have hs : R.cls.swan = 3 * ((canonicalLocalQuasiCharData L ξ.val).conductor - 1) := by
    rw [R.swan_cls ψ]
    exact unramified_cubic_swan F L hdeg hres (ringChar.eq (ResidueField F) 3)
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
    let a := (autoEquiv F L hdeg hres (orbit F L ξ)).val
    let χ := canonicalLocalQuasiCharData L (ξ.val * ν.compNorm)
    (a.twist ν).eps ψ s = lineEpsilon L χ (traceAddCharData F L ψ) Γ s ∧
    lineEpsilon L χ (traceAddCharData F L ψ) Γ s = (r.twist ν).eps ψ s ∧
    (a.twist ν).standardL s = 1 ∧ lineL L χ π s = 1 ∧ (r.twist ν).standardL Φ s = 1 := by
  have h := (unramified_cubic_pairing F L hdeg hres ψ hψ ξ).1
  have he := unramified_cubic_epsilon F L hdeg hres (ringChar.eq _ 3) ψ ξ.val ν Γ s
  exact ⟨(h.2 ν s).symm.trans he,he.symm,AutoClass.standardL_eq_one _ _,
    regular_lineL F L hdeg ξ.val ξ.property ν π s,
    (induction F L hdeg ξ).cls.standardL_twist ν Φ s⟩

theorem unramified_graph (x y : Orbit F L) :
    Match ψ (autoEquiv F L hdeg hres x).val (weilEquiv F L hdeg hres y).val ↔ x = y := by
  obtain ⟨ξ,rfl⟩ := orbit_surjective F L y
  have h := (unramified_cubic_pairing F L hdeg hres ψ hψ ξ).1
  exact ⟨fun k => (autoEquiv F L hdeg hres).injective (Subtype.ext
    (k.unique_auto h hψ)), fun e => e.symm ▸ h⟩

end GL3LLC.RankThree
