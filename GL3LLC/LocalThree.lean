import GL3LLC.LocalUnramifiedPairing
import GL3LLC.LocalCount
import GL3LLC.LocalAffineApplications

/-!
# Characteristic-three branches of the purely local correspondence

Use only the regular-character matching on the unramified family.
The two prime-Swan constructions are then extended using lowering and
the direct normalized counts in each characteristic.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.RankThree.LocalPair
open LocalWeil CubicInductionConstant

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- The order-three unramified stabilizer recognizes the whole orbit.
Choosing one fixed Galois cubic avoids making a Galois choice for a pair. -/
theorem match_three (r : TameWeil F) (hr : r.val.number = 3)
    (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1) :
    Match ψ (localEquiv F r).val r.val ∧ localEquiv F r = BH.naive F r := by
  obtain ⟨L,_,_,_,_,_,_,_,_,hd,hf⟩ := exists_unramified_cubic F
  obtain ⟨x,hx⟩ := (weilEquiv F L hd hf).surjective ⟨r.val,hr⟩
  obtain ⟨ξ,rfl⟩ := orbit_surjective F L x
  have hval := congrArg Subtype.val hx
  let P := unramifiedPair F L hd hf ξ
  haveI : IsGalois F P.E := inferInstanceAs (IsGalois F L)
  have he : P.parameter = r := Subtype.ext hval
  rw [← he,localEquiv_unramified]
  exact ⟨orbit_match F L hd hf ψ hψ ξ,rfl⟩

theorem match_unramified (P : Pair F) (hu : ramificationIndex F P.E = 1)
    (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1) :
    Match ψ (localEquiv F P.parameter).val P.parameter.val ∧ sign P = 1 := by
  have hf := P.degree
  rw [finrank_eq_ramificationIndex_mul_residueDegree,hu,one_mul] at hf
  have ht : P.parameter.val.number = 3 := unramifiedTwists_induced F P.E P.degree hf P.ξ
  refine ⟨(match_three P.parameter ht ψ hψ).1,?_⟩
  obtain ⟨L,_,_,_,_,_,_,_,_,hd,hr⟩ := exists_unramified_cubic F
  obtain ⟨x,hx⟩ := (weilEquiv F L hd hr).surjective ⟨P.parameter.val,ht⟩
  obtain ⟨ξ,rfl⟩ := orbit_surjective F L x
  have hval := congrArg Subtype.val hx
  let Q := unramifiedPair F L hd hr ξ
  haveI : IsGalois F Q.E := inferInstanceAs (IsGalois F L)
  exact (sign_congr Q P (Subtype.ext hval)).symm.trans (sign_unramified Q)

end GL3LLC.RankThree.LocalPair

namespace GL3LLC.RankThree.Direct

open LocalWeil LocalPair

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharP (ResidueField F) 3]
  {ψ : LocalAddCharData F} {a : AutoClass F} {r : WeilClass F}

omit [CharP (ResidueField F) 3] in
theorem weil_three_dvd_swan (r : WeilClass F) (hψ : ψ.conductor = -1)
    (h : r.number = 3) : 3 ∣ r.swan := by
  obtain ⟨L,_,_,_,_,_,_,_,_,hd,hf⟩ := exists_unramified_cubic F
  obtain ⟨x,hx⟩ := (weilEquiv F L hd hf).surjective ⟨r,h⟩
  obtain ⟨ξ,rfl⟩ := orbit_surjective F L x
  have he := congrArg Subtype.val hx
  have hs := (LocalPair.unramified_cubic_pairing F L hd hf ψ hψ ξ).2.2.2.1
  exact ⟨_, (congrArg WeilClass.swan he).symm.trans hs⟩

omit [CharP (ResidueField F) 3] in
theorem auto_three_dvd_swan (a : AutoClass F) (hψ : ψ.conductor = -1)
    (h : a.number = 3) : 3 ∣ a.swan := by
  obtain ⟨L,_,_,_,_,_,_,_,_,hd,hf⟩ := exists_unramified_cubic F
  obtain ⟨x,hx⟩ := (orbitEquiv F L hd hf).surjective ⟨a,h⟩
  obtain ⟨ξ,rfl⟩ := orbit_surjective F L x
  have he := congrArg Subtype.val hx
  have hs := (LocalPair.unramified_cubic_pairing F L hd hf ψ hψ ξ).2.2.2.2
  exact ⟨_, (congrArg AutoClass.swan he).symm.trans hs⟩

theorem unramified_iff (h : Match ψ a r) (hψ : ψ.conductor = -1) :
    a.number = 3 ↔ r.number = 3 := by
  constructor
  · intro ha
    by_contra hn
    obtain ⟨ν,_,hp⟩ := r.lower hψ hn
    rw [h.twisted_swan hψ ν] at hp
    exact hp (auto_three_dvd_swan (a.twist ν) hψ (by rw [AutoClass.number_twist, ha]))
  · intro hr
    by_contra hn
    obtain ⟨ν,_,hp⟩ := a.lower hψ hn
    rw [← h.twisted_swan hψ ν] at hp
    exact hp (weil_three_dvd_swan (r.twist ν) hψ (by rw [WeilClass.number_twist, hr]))

theorem naive_match_iff (hψ : ψ.conductor = -1) (a : AutoClass F) (r : TameWeil F) :
    Match ψ a r.val ↔ a = (BH.naive F r).val :=
  let h := naive_match_of_three hψ r
  ⟨fun k => k.unique_auto h hψ, fun e => e.symm ▸ h⟩

theorem unramified_unique (a : AutoClass F) (hψ : ψ.conductor = -1) (ha : a.number = 3) :
    ∃! r : WeilClass F, Match ψ a r := by
  let A : TameAuto F := ⟨a,(essentiallyTame_iff F _).mpr ha⟩
  let R := (BH.naive F).symm A
  have he : BH.naive F R = A := (BH.naive F).apply_symm_apply _
  refine ⟨R.val,(naive_match_iff hψ a R).mpr (congrArg Subtype.val he.symm),?_⟩
  intro r h
  let S : TameWeil F := ⟨r,(essentiallyTame_iff F _).mpr ((unramified_iff h hψ).mp ha)⟩
  have hu : BH.naive F S = A := Subtype.ext ((naive_match_iff hψ a S).mp h).symm
  exact congrArg Subtype.val ((BH.naive F).injective (hu.trans he.symm))

/-- From the two prime-Swan counts and the construction at those
conductors, deduce existence and uniqueness on all classes. -/
theorem correspondence_of_counts (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1)
    (π : Fˣ) (hπ : ord F (π : F) = 1)
    (exist : ∀ a : AutoClass F, ¬ 3 ∣ a.swan → ∃ r, Match ψ a r)
    (count : ∀ m : ℕ, ¬ 3 ∣ m →
      Nat.card (NormalizedAuto π m) = Nat.card (NormalizedWeil π m) ∧
      Finite (NormalizedWeil π m)) :
    ∃! e : AutoClass F ≃ WeilClass F, (∀ a r, Match ψ a r ↔ e a = r) ∧
      ∀ a ν, e (a.twist ν) = (e a).twist ν := by
  have prime (m : ℕ) (hp : ¬ 3 ∣ m) := prime_correspondence ψ hψ π hπ m hp
    (fun a ha => exist a (ha.symm ▸ hp)) (count m hp).1 (count m hp).2
  have ha (a : AutoClass F) : ∃! r, Match ψ a r := by
    by_cases h : a.number = 3
    · exact unramified_unique a hψ h
    obtain ⟨ν,_,hp⟩ := a.lower hψ h
    obtain ⟨r,hr,hu⟩ := (prime _ hp).1 _ rfl
    refine ⟨r.twist ν⁻¹,by simpa only [AutoClass.twist_cancel] using hr.twist ν⁻¹,?_⟩
    intro t ht
    exact (WeilClass.twist_inj ν) (by
      change t.twist ν = (r.twist ν⁻¹).twist ν
      rw [WeilClass.twist_cancel_left]
      exact hu _ (ht.twist ν))
  have hr (r : WeilClass F) : ∃ a, Match ψ a r := by
    by_cases h : r.number = 3
    · let s : TameWeil F := ⟨r,(essentiallyTame_iff F _).mpr h⟩
      exact ⟨_,naive_match_of_three hψ s⟩
    obtain ⟨ν,_,hp⟩ := r.lower hψ h
    obtain ⟨a,k,_⟩ := (prime _ hp).2 _ rfl
    exact ⟨a.twist ν⁻¹,by simpa only [WeilClass.twist_cancel] using k.twist ν⁻¹⟩
  choose f hf using (fun a => (ha a).exists)
  have graph (a : AutoClass F) (r : WeilClass F) : Match ψ a r ↔ f a = r :=
    ⟨fun h => (ha a).unique (hf a) h, fun e => e ▸ hf a⟩
  have hbij : Function.Bijective f := by
    constructor
    · intro a b h
      exact ((graph a _).mpr h).unique_auto (hf b) hψ
    · intro r
      obtain ⟨a,h⟩ := hr r
      exact ⟨a,(graph a r).mp h⟩
  refine ⟨Equiv.ofBijective f hbij,⟨graph,fun a ν => (graph _ _).mp ((hf a).twist ν)⟩,?_⟩
  intro e he
  exact Equiv.ext fun a => (he.1 a _).mp (hf a)


theorem mixed_local (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] [CharP (ResidueField F) 3] :
    ∃! e : AutoClass F ≃ WeilClass F, Correspondence F e := by
  obtain ⟨ψ,hψ,hψ₀⟩ := CubicResidueData.exists_normalized_psi F
  obtain ⟨x,hx⟩ := exists_ord_eq F 1
  let π : Fˣ := Units.mk0 x ((ord_ne_top_iff F).mp (by simp [hx]))
  obtain ⟨e,⟨he,_⟩,_⟩ := correspondence_of_counts ψ hψ π hx
    (fun a => mixed_prime a hψ hψ₀) (LocalCount.count π hx)
  exact correspondence_of_graph ψ hψ e he

/-- Equal characteristic via the two Fourier transforms and the direct count. -/
theorem equal_supercuspidal_fourier (F : Type) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharP F 3] :
    ∃! e : AutoClass F ≃ WeilClass F, Correspondence F e := by
  letI : CharP (ResidueField F) 3 := CharP.of_ringHom_of_ne_zero (residueMap F) 3 (by decide)
  obtain ⟨ψ,hψ⟩ := CubicResidueData.exists_conductor_neg_one F
  obtain ⟨x,hx⟩ := exists_ord_eq F 1
  let π : Fˣ := Units.mk0 x ((ord_ne_top_iff F).mp (by simp [hx]))
  have existsMatch (a : AutoClass F) (hp : ¬ 3 ∣ a.swan) : ∃ r, Match ψ a r := by
    obtain ⟨A,rfl⟩ := Auto.cls_surjective a
    obtain ⟨_,_,R,_,_,_,_,_,_,h⟩ := GL3LLC.ManuscriptProof.Fourier.prime_swan π hx A hp
    exact ⟨R.cls, (standardMatch_iff ψ hψ _ _).mp (h ψ)⟩
  obtain ⟨e,⟨he,_⟩,_⟩ := correspondence_of_counts ψ hψ π hx existsMatch (LocalCount.count π hx)
  exact correspondence_of_graph ψ hψ e he

end GL3LLC.RankThree.Direct

namespace GL3LLC.DirectCheck
open Lean

/-- Visit just those project declarations which depend on a replacement.
Record them after their dependencies. -/
private partial def visit (src : NameMap Name) (n : Name) :
    StateT (NameMap Bool × Array Name) CoreM Bool := do
  if !((`GL3LLC).isPrefixOf n || (`_private.GL3LLC).isPrefixOf n) then return false
  if let some b := (← get).1.find? n then return b
  modify fun s => (s.1.insert n false,s.2)
  if let some alt := src.find? n then
    discard <| visit src alt
    modify fun s => (s.1.insert n true,s.2)
    return true
  let info ← getConstInfo n
  unless info.isTheorem || info.isDefinition do return false
  let mut used := false
  for k in info.type.getUsedConstants ++ ((info.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[] do
    if ← visit src k then used := true
  if used then modify fun s => (s.1.insert n true,s.2.push n)
  return used

/-- The kernel checks each substituted proof or safe definition. Axiom
declarations are never generated. The original declarations stay in place. -/
private def verify (pairs : List (Name × Name)) (roots : List Name) : CoreM Unit := do
  for (old, alt) in pairs do
    unless (← getConstInfo old).isTheorem && (← getConstInfo alt).isTheorem do
      throwError "Expected theorem replacement at {old}"
  let src := pairs.foldl (fun (s : NameMap Name) p => s.insert p.1 p.2) {}
  let (_, (_,order)) ← (do
    for n in roots do discard <| visit src n).run ({}, #[])
  let mut names : NameMap Name := {}
  for old in order do
    let name := (`GL3LLC.DirectCheck.Checked).append (old.replacePrefix `GL3LLC .anonymous)
    let rename := fun (e : Expr) => e.replace fun
      | .const n us =>
        let n' := (src.find? n).getD n
        if let some m := names.find? n' then some (mkConst m us)
        else if n' != n then some (mkConst n' us)
        else none
      | _ => none
    let ci ← getConstInfo old
    let type := rename ci.type
    let levelParams := ci.levelParams
    match ci with
    | .thmInfo t =>
      addDecl (.thmDecl {name, type, levelParams, value := rename t.value})
    | .defnInfo d =>
      unless d.safety == .safe do throwError "Unexpected definition {old}"
      addDecl (.defnDecl {
        name, type, levelParams, value := rename d.value, hints := d.hints, safety := .safe })
    | _ => throwError "Expected a proof or definition at {old}"
    names := names.insert old name
  logInfo m!"Kernel checked {order.size} declarations by proof substitution"

open Elab.Command in
set_option maxHeartbeats 0 in
run_cmd liftCoreM do
  verify [
    (``GL3LLC.Fourier.phi_numerical, ``GL3LLC.Fourier.Stationary.phi_numerical),
    (``GL3LLC.AffineEtale.detect, ``GL3LLC.AffineEtale.Local.detect),
    (``GL3LLC.Fourier.Geometry.affine_reduced_line, ``GL3LLC.Fourier.Geometry.local_affine_reduced_line),
    (``GL3LLC.Fourier.Geometry.extend_vertical, ``GL3LLC.Fourier.Geometry.local_extend_vertical),
    (``GL3LLC.Fourier.RelativeBasis.extend_vertical, ``GL3LLC.Fourier.RelativeBasis.local_extend_vertical),
    (``GL3LLC.WittPolar.polar_decomposition, ``GL3LLC.ManuscriptFourier.polar_decomposition),
    (``GL3LLC.WittPolar.quadratic_unit, ``GL3LLC.ManuscriptFourier.quadratic_unit),
    (``GL3LLC.Fourier.tame_induction, ``GL3LLC.ManuscriptFourier.tame_induction),
    (``GL3LLC.Fourier.specialize_deformation, ``GL3LLC.ManuscriptFourier.specialize_deformation),
    (``GL3LLC.Fourier.unified_large_conductor_comparison, ``GL3LLC.ManuscriptFourier.unified_large_conductor_comparison),
    (``GL3LLC.Fourier.laurent_comparison, ``GL3LLC.Fourier.Aligned.laurent_comparison),
    (``GL3LLC.Fourier.equal_characteristic_comparison, ``GL3LLC.Fourier.Aligned.equal_characteristic_comparison),
    (``GL3LLC.Fourier.tame_descent, ``GL3LLC.Fourier.ManuscriptDescent.tame_descent),
    (``GL3LLC.Fourier.comparison_reduction, ``GL3LLC.Fourier.ManuscriptDescent.comparison_reduction),
    (``GL3LLC.CubicParameter.mixed_depressed, ``GL3LLC.ManuscriptMixed.mixed_depressed),
    (``GL3LLC.SelfTwist.invariant_line_of_permuted, ``GL3LLC.ManuscriptMixed.invariant_line_of_permuted),
    (``GL3LLC.BoundaryQuarticFrobenius.factorization, ``GL3LLC.ManuscriptMixed.Quartic.factorization),
    (``GL3LLC.IwahoriNormalizer.automorphic_normalized_count, ``GL3LLC.IwahoriNormalizer.Manuscript.automorphic_normalized_count),
    (``GL3LLC.CubicParameter.minimal_cubic_types, ``GL3LLC.Aligned.minimal_cubic_types),
    (``GL3LLC.CubicComparison.deep, ``GL3LLC.Aligned.deep),
    (``GL3LLC.MinimalCubicDerivative.ord_derivative, ``GL3LLC.Aligned.ord_derivative),
    (``GL3LLC.ManuscriptProof.Fourier.laurent_comparison, ``GL3LLC.Fourier.Aligned.laurent_comparison),
    (``GL3LLC.ManuscriptProof.Fourier.equal_characteristic_comparison, ``GL3LLC.Fourier.Aligned.equal_characteristic_comparison),
    (``GL3LLC.WittPolar.standard_representative, ``GL3LLC.Aligned.standard_representative),
    (``GL3LLC.IwahoriNormalizer.shift_charpoly_irreducible, ``GL3LLC.IwahoriNormalizer.Fractional.shift_charpoly_irreducible),
    (``GL3LLC.IwahoriNormalizer.Manuscript.common_shift, ``GL3LLC.IwahoriNormalizer.Fractional.common_shift)] [
    ``GL3LLC.ManuscriptFourier.unified_large_conductor_comparison,
    ``GL3LLC.AffineEtale.reductions_detect,
    ``GL3LLC.Fourier.RelativeBasis.compatible_evaluation,
    ``GL3LLC.Fourier.RelativeBasis.evaluation_hom,
    ``GL3LLC.Fourier.Geometry.determinant_families,
    ``GL3LLC.Fourier.Deformation.match_by_evaluation,
    ``GL3LLC.Fourier.Deformation.match_of_reductions,
    ``GL3LLC.ManuscriptProof.RankThree.Correspondence.equal_image,
    ``GL3LLC.ManuscriptProof.RankThree.Correspondence.equal_untwist,
    ``GL3LLC.RankThree.Direct.mixed_local,
    ``GL3LLC.RankThree.Direct.equal_supercuspidal_fourier,
    ``GL3LLC.Fourier.Geometry.Adic.proposition_11_5,
    ``GL3LLC.Fourier.Aligned.equal_characteristic_comparison]

end GL3LLC.DirectCheck
