import GL3LLC.ManuscriptAudit

/-!
# A second proof of the GL₃ correspondence, via the manuscript's Fourier construction

Check separately with `lake env lean GL3LLC/ManuscriptFourierProof.lean`.

The alternate proofs below keep the existing declarations intact. In characteristic
three, use the proof of Theorem 10.8 by stationary phase and dimension-zero induction,
the explicit comparison (11.6 and 12.7), and the Fourier orbit count (17.4) to
prove Theorem 17.1 directly. Carry that proof into the block construction in §18.

The dependency test at the end is about the proofs, including their types. It
excludes the determinant formula of Laumon §3.5.1.1 and the close-fields axioms.
The geometric results on local Fourier transforms and stationary phase, and
other cited classical inputs, are still used. Local proof variations such as
the regular-block calculation in 17.3 are described in ManuscriptAudit.

## Scope of the comparison with references/GL3_local.tex

The numbers refer to the snapshot identified in ManuscriptAudit.lean.

* 10.8, 17.1 and 17.4. This proof uses the manuscript's main reductions.
  The dimension-zero induction theorem at 10.8 is supplied in Deligne's form.
  The explicit Fourier identification is also checked for every adapted presentation.
* 11.5. The integral family used here has auxiliary prime ℓ = 2. The proof does
  not certify the assertion for every auxiliary prime ℓ ≠ 3.
* 2.9, 5.3, 6.1, 8.4, 9.1, 9.3, 11.6, 12.7, 14.1, 14.2, 15.3, 15.10,
  17.3 and 18.1. Retain the formal variants. For the scope of each comparison,
  see the individual rows in Manuscript{Local,Fourier,Mixed,Global}Audit.lean.
  In particular the classification used at 5.3 and the uncentered decomposition
  at 18.1 are external results. Neither the dependency checks nor equality of
  the two maps verifies every intermediate argument in the written proofs.
-/

open LanglandsFirstMainLemma
namespace GL3LLC.ManuscriptProof

open Lean in
/-- Recheck the specified proof terms with a previously proved lemma exchanged
for a proof of the same proposition. Each new declaration goes through the Lean
kernel. The endpoint checks below also compare the statements with the originals.
Only the explicit list of declarations is replayed. No axiom is copied. -/
private def replay (changes : List (Name × Name)) (steps : List Name) : CoreM Unit := do
  let mut names : NameMap Name := {}
  for (source, replacement) in changes do
    names := names.insert source replacement
  for old in steps do
    let name := old.replacePrefix `GL3LLC `GL3LLC.ManuscriptProof
    let rename := fun (e : Expr) => e.replace fun
      | .const n us => (names.find? n).map fun m => mkConst m us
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

-- The stationary proof of the numerical identity has the same type as the
-- original proof. In particular the normalization at dt/t stays unchanged.
open Lean Elab.Command in
run_cmd liftCoreM do
  replay [(``GL3LLC.Fourier.phi_numerical, ``GL3LLC.Fourier.Stationary.phi_numerical)]
    [``GL3LLC.Fourier.determinant_epsilon,
     ``GL3LLC.Fourier.determinant_epsilon_three,
     ``GL3LLC.Fourier.determinantValue_eq,
     ``GL3LLC.Fourier.Deformation.weil_value,
     ``GL3LLC.Fourier.Deformation.weighted_specialize,
     ``GL3LLC.Fourier.Deformation.match_of_second_line,
     ``GL3LLC.Fourier.Deformation.match_of_reductions,
     ``GL3LLC.Fourier.specialize_deformation,
     ``GL3LLC.Fourier.unified_large_conductor_comparison,
     ``GL3LLC.Fourier.comparison_of_small_restriction,
     ``GL3LLC.Fourier.laurent_comparison,
     ``GL3LLC.Fourier.equal_characteristic_comparison,
     ``GL3LLC.Fourier.comparison_in_coordinates,
     ``GL3LLC.Fourier.coordinate_comparison,
     ``GL3LLC.Fourier.realizes_exists,
     ``GL3LLC.Fourier.prime_swan,
     ``GL3LLC.RankThree.Correspondence.equal_image,
     ``GL3LLC.RankThree.Correspondence.equal_minimal,
     ``GL3LLC.RankThree.Correspondence.equal_untwist]

open GL3LLC.RankThree

/-- The equal-characteristic branch of 17.1. Use the explicit Fourier parameter
at prime-to-three Swan conductor. The positive count also proves finiteness. -/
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
  have counts (m : ℕ) (hp : ¬ 3 ∣ m) :
      Nat.card (NormalizedAuto π m) = Nat.card (NormalizedWeil π m) ∧
      Finite (NormalizedWeil π m) := by
    have hm : 0 < m := Nat.pos_of_ne_zero (fun e => hp (e ▸ dvd_zero 3))
    have hw := GL3LLC.Fourier.fourier_normalized_count m hp π hx
    refine ⟨(IwahoriNormalizer.automorphic_normalized_count π hx m hm hp).trans hw.symm, ?_⟩
    apply Nat.finite_of_card_ne_zero
    rw [hw]
    have hq := one_lt_residueCard F
    have hq' : 0 < residueCard F - 1 := by omega
    have hq'' : 0 < residueCard F := by omega
    positivity
  obtain ⟨e,⟨he,_⟩,_⟩ := correspondence_of_counts ψ hψ π hx existsMatch counts
  exact correspondence_of_graph ψ hψ e he

/-- Theorem 17.1 with the Fourier proof in characteristic three. -/
theorem supercuspidal (F : Type) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] :
    ∃! e : AutoClass F ≃ WeilClass F, Correspondence F e := by
  by_cases h : ringChar F = 3
  · letI : CharP F 3 := h ▸ (inferInstance : CharP F (ringChar F))
    exact equal_supercuspidal_fourier F
  exact supercuspidal_of_ne_three F h

-- Use that same equivalence for the rank-three segment in the full
-- correspondence. The quotient theorem and the lower ranks are unchanged.
noncomputable def Full.ll₃ (F : Type) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] : WeilClass F ≃ AutoClass F :=
  (GL3LLC.ManuscriptProof.supercuspidal F).exists.choose.symm

theorem Full.ll₃_spec (F : Type) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] :
    Correspondence F (Full.ll₃ F).symm :=
  (GL3LLC.ManuscriptProof.supercuspidal F).exists.choose_spec

open Lean Elab.Command in
run_cmd liftCoreM do
  replay [(``GL3LLC.Full.ll₃, ``GL3LLC.ManuscriptProof.Full.ll₃),
          (``GL3LLC.Full.ll₃_spec, ``GL3LLC.ManuscriptProof.Full.ll₃_spec)]
    [``GL3LLC.Full.segmentMap,
     ``GL3LLC.Full.matchData,
     ``GL3LLC.Full.matchData.eq_1,
     ``GL3LLC.Full.ll₃_twist,
     ``GL3LLC.Full.ll₃_match,
     ``GL3LLC.Full.ll₃_scalar,
     ``GL3LLC.Full.ll₃_eps,
     ``GL3LLC.Full.segmentMap_scalar,
     ``GL3LLC.Full.segmentMap_twist,
     ``GL3LLC.Full.segmentMap_omega,
     ``GL3LLC.Full.segmentMap_standardL,
     ``GL3LLC.Full.segmentMap_eps,
     ``GL3LLC.Full.matchData_val,
     ``GL3LLC.Full.matchData_omega,
     ``GL3LLC.Full.matchData_twist,
     ``GL3LLC.Full.matchData_standardL,
     ``GL3LLC.Full.matchData_eps,
     ``GL3LLC.Full.ABlock.exists_scalar,
     ``GL3LLC.Full.ABlock.omega_spec,
     ``GL3LLC.Full.omega_line,
     ``GL3LLC.Full.QuotientOf.scalar,
     ``GL3LLC.Full.J_scalar,
     ``GL3LLC.Full.J_twist,
     ``GL3LLC.Full.LL,
     ``GL3LLC.Full.Prescribed,
     ``GL3LLC.Full.prescribed_iff,
     ``GL3LLC.Full.LL_prescribed,
     ``GL3LLC.Full.LL_admissible,
     ``GL3LLC.Full.LL_irreducible,
     ``GL3LLC.Full.LL_supercuspidal_iff,
     ``GL3LLC.Full.LL_scalar,
     ``GL3LLC.Full.LL_twist,
     ``GL3LLC.Full.LL_factors,
     ``GL3LLC.Full.LL_twisted_factors,
     ``GL3LLC.Full.LL_cuspidal_iff,
     ``GL3LLC.Full.LL_nonsupercuspidal,
     ``GL3LLC.Full.full_GL3_correspondence]

-- Proof irrelevance identifies the choices made from the same proposition.
-- These comparisons use both constructions and are separate from the
-- dependency checks on the new proofs.
theorem supercuspidal_maps_agree (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] : Full.ll₃ F = GL3LLC.Full.ll₃ F := rfl

theorem full_maps_agree (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] : Full.LL F = GL3LLC.Full.LL F := rfl

-- Compare the actual propositions, including their hypotheses. The allowed
-- inputs come from proofs already checked by GL3LLC.ManuscriptAudit.
open Lean Elab.Command in
set_option maxHeartbeats 0 in
run_cmd liftTermElabM do
  let mut allowed : NameSet := {}
  for src in [``GL3LLC.Fourier.Stationary.determinant_epsilon,
              ``GL3LLC.Fourier.prime_swan,
              ``GL3LLC.Fourier.unified_large_conductor_comparison,
              ``GL3LLC.Fourier.equal_characteristic_comparison,
              ``GL3LLC.IwahoriNormalizer.automorphic_normalized_count,
              ``GL3LLC.Fourier.fourier_normalized_count,
              ``GL3LLC.RankThree.Correspondence.equal_untwist,
              ``GL3LLC.Full.full_GL3_correspondence,
              ``GL3LLC.Full.LL_nonsupercuspidal] do
    for ax in ← collectAxioms src do allowed := allowed.insert ax
  let targets := [
    (``GL3LLC.Fourier.determinant_epsilon, ``GL3LLC.ManuscriptProof.Fourier.determinant_epsilon),
    (``GL3LLC.Fourier.unified_large_conductor_comparison,
     ``GL3LLC.ManuscriptProof.Fourier.unified_large_conductor_comparison),
    (``GL3LLC.Fourier.equal_characteristic_comparison,
     ``GL3LLC.ManuscriptProof.Fourier.equal_characteristic_comparison),
    (``GL3LLC.RankThree.equal_supercuspidal, ``GL3LLC.ManuscriptProof.equal_supercuspidal_fourier),
    (``GL3LLC.RankThree.supercuspidal, ``GL3LLC.ManuscriptProof.supercuspidal),
    (``GL3LLC.RankThree.Correspondence.equal_image,
     ``GL3LLC.ManuscriptProof.RankThree.Correspondence.equal_image),
    (``GL3LLC.RankThree.Correspondence.equal_untwist,
     ``GL3LLC.ManuscriptProof.RankThree.Correspondence.equal_untwist),
    (``GL3LLC.Full.full_GL3_correspondence, ``GL3LLC.ManuscriptProof.Full.full_GL3_correspondence),
    (``GL3LLC.Full.LL_nonsupercuspidal, ``GL3LLC.ManuscriptProof.Full.LL_nonsupercuspidal)]
  for (orig, alt) in targets do
    let a ← getConstInfo orig
    let b ← getConstInfo alt
    unless a.isTheorem && b.isTheorem && (← Meta.isDefEq a.type b.type) do
      throwError "Statement changed for {alt}"
    for ax in ← collectAxioms alt do
      if ax == ``sorryAx || ax == ``GL3LLC.Fourier.Laumon.cycles_det ||
          (`GL3LLC.CloseFields).isPrefixOf ax || !allowed.contains ax then
        throwError "Unexpected dependency {ax} in {alt}"
  logInfo m!"Checked {targets.length} matching statements and their Fourier proof dependencies"

end GL3LLC.ManuscriptProof
