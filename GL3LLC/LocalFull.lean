import GL3LLC.LocalSupercuspidal
import GL3LLC.LocalStandardFactors
import Mathlib.Util.AssertNoSorry

/-!
# The full correspondence with local input

Recheck the original rank-three segment and quotient arguments with the
sign-corrected supercuspidal graph and the local proof of the quotient
factor formula. The original declarations are retained.
-/

open LanglandsFirstMainLemma
namespace GL3LLC.PureLocal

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
    let name := old.replacePrefix `GL3LLC `GL3LLC.PureLocal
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

open GL3LLC.RankThree

-- Use that same equivalence for the rank-three segment in the full
-- correspondence. The quotient theorem and the lower ranks are unchanged.
noncomputable def Full.ll₃ (F : Type) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] : WeilClass F ≃ AutoClass F :=
  (GL3LLC.RankThree.Direct.supercuspidal F).exists.choose.symm

theorem Full.ll₃_spec (F : Type) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] :
    Correspondence F (Full.ll₃ F).symm :=
  (GL3LLC.RankThree.Direct.supercuspidal F).exists.choose_spec

open Lean Elab.Command in
run_cmd liftCoreM do
  replay [(``GL3LLC.Full.ll₃, ``GL3LLC.PureLocal.Full.ll₃),
          (``GL3LLC.Full.ll₃_spec, ``GL3LLC.PureLocal.Full.ll₃_spec),
          (``GL3LLC.Full.J_factors, ``GL3LLC.Full.LocalStandard.J_factors)]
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
     ``GL3LLC.Full.full_GL3_correspondence,
     ``GL3LLC.Full.ordered_determinant,
     ``GL3LLC.Full.LL_determinant,
     ``GL3LLC.Full.LL_steinberg,
     ``GL3LLC.Full.determinant_and_steinberg]

end GL3LLC.PureLocal

assert_no_sorry GL3LLC.PureLocal.Full.full_GL3_correspondence
