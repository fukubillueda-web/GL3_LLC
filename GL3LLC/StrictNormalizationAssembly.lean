import GL3LLC.MixedStrictNormalization
import GL3LLC.StrictNormalizationDiscrepancy
import GL3LLC.StrictKappaCrossFieldBridge
import GL3LLC.MixedStrictCorrection
import Mathlib.Tactic

open scoped BigOperators LaurentSeries PowerSeries
open LanglandsFirstMainLemma

namespace GL3LLC.StrictNormalizationAssembly

/-!
# Assembly of the manuscript strict-normalization lemma

The four structures below are the small manuscript-facing interfaces which
remain external to the formal calculation.

* `CitedBHParameterChange` is only the field-layer, matching, and
  simple-character part of the Bushnell--Henniart parameter-change theorem.
* `ManuscriptPhaseTransport` is kept separate: its phase/correction transport
  is a manuscript-owned consequence of the discrepancy calculation, not a
  conclusion imported from BH19Car.
* `CitedDifferentStability` is its separate wild-different stability input.
* `ActualCorrectionStability` is the strict-kappa bridge, with `kappa` being
  the already constructed actual correction character evaluated on the
  additive principal-unit coordinate.
* `InitialDeepIdentity` and `AdaptedInducingCharacterFact` are respectively
  the initial linear identity and the representation-theoretic adapted-model
  fact used after the parameter changes.

None of these structures contains the normalization conclusion.  In
particular, the discrepancy multiplier used below is constructed by
`StrictNormalizationDiscrepancy.strict_step_multiplier` from the quadratic
error law and the deeper identity.
-/

section Interfaces

variable {S E : Type*}
  [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E]

def fieldLayer (j : Nat) (_ : S) (x : E) : Prop :=
  x ∈ lattice E (j : ℤ)

structure CitedDifferentStability
    (S : Type*) (jmin jtop : Nat) (stage : Nat → S)
    (Match : Nat → E → E → Prop) where
  different : Nat → S → ℤ
  stable : ∀ {j : Nat}, jmin ≤ j → j < jtop → ∀ {x y : E},
    Match j x y →
      different j (stage j) = different (j + 1) (stage (j + 1))

structure CitedBHParameterChange
    (S : Type*) (jmin jtop : Nat) (stage : Nat → S)
    (theta kappa phase : Nat → S → E → ℂˣ)
    (Match : Nat → E → E → Prop)
    (D : CitedDifferentStability S jmin jtop stage Match) where
  match_layers :
    ∀ {j : Nat}, jmin ≤ j → j < jtop → ∀ {x y : E},
      Match j x y →
        fieldLayer j (stage j) x ∧ fieldLayer j (stage (j + 1)) y
  match_exists :
    ∀ {j : Nat}, jmin ≤ j → j < jtop → ∀ {x : E},
      fieldLayer j (stage j) x → ∃ y : E, Match j x y
  /-- The cited equality of simple-character values after parameter change. -/
  simple_character_transport :
    ∀ {j : Nat}, jmin ≤ j → j < jtop → ∀ {x y : E},
      Match j x y →
      theta j (stage j) x = theta (j + 1) (stage (j + 1)) y

structure ManuscriptPhaseTransport
    (S : Type*) (jmin jtop : Nat) (stage : Nat → S)
    (theta kappa phase : Nat → S → E → ℂˣ)
    (Match : Nat → E → E → Prop) where
  /-- The phase/correction transport proved from the manuscript discrepancy
      multiplier.  This is deliberately not part of the cited BH interface. -/
  transport :
    ∀ {j : Nat}, jmin ≤ j → j < jtop → ∀ {x y : E},
      Match j x y →
      ∀ lambda : ℂˣ,
        theta (j + 1) (stage (j + 1)) y *
            kappa (j + 1) (stage (j + 1)) y =
          phase (j + 1) (stage (j + 1)) y * lambda →
        ∃ mu : ℂˣ,
        theta j (stage j) x =
          theta (j + 1) (stage (j + 1)) y * mu ∧
        phase j (stage j) x =
          phase (j + 1) (stage (j + 1)) y * lambda * mu

structure ActualCorrectionStability
    (S : Type*) (jmin jtop : Nat) (stage : Nat → S)
    (kappa : Nat → S → E → ℂˣ)
    (Match : Nat → E → E → Prop) where
  /-- This is the stability theorem for the actual correction character. -/
  stable :
    ∀ {j : Nat}, jmin ≤ j → j < jtop → ∀ {x y : E},
      Match j x y →
        kappa j (stage j) x = kappa (j + 1) (stage (j + 1)) y

structure InitialDeepIdentity
    (S : Type*) (jmin jtop : Nat) (stage : Nat → S)
    (theta kappa phase : Nat → S → E → ℂˣ) where
  identity : ∀ x : E, fieldLayer jtop (stage jtop) x →
    theta jtop (stage jtop) x * kappa jtop (stage jtop) x =
      phase jtop (stage jtop) x

structure AdaptedInducingCharacterFact
    (S : Type*) (jmin jtop : Nat) (stage : Nat → S)
    (theta : Nat → S → E → ℂˣ)
    (kappa : Nat → S → E → ℂˣ)
    (phase : Nat → S → E → ℂˣ) where
  xi : E → ℂˣ
  /-- The compact-induction/parameter-field representation assertion. -/
  represents : Prop
  represents_proof : represents
  /-- The conductor assertion for the inducing character. -/
  swan_statement : Prop
  swan_proof : swan_statement
  /-- The central-character assertion. -/
  central_statement : Prop
  central_proof : central_statement
  /-- The adapted character agrees with the simple character on the final
      principal-unit layer; this is not a normalization statement. -/
  agrees_on_final_layer : ∀ x : E,
    fieldLayer jmin (stage jmin) x →
      xi x = theta jmin (stage jmin) x

end Interfaces

section Assembly

variable {S E : Type*}
  [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E]

/- The quadratic/error input is deliberately stated before the multiplier is
   chosen.  Its second field is exactly the finite additivity calculation
   needed by Worker 24's trace-duality construction. -/
structure QuadraticError
    (S : Type*) (jmin jtop : Nat) (stage : Nat → S)
    (theta kappa phase : Nat → S → E → ℂˣ) where
  zero : ∀ {j : Nat}, jmin ≤ j → j < jtop →
    (theta (j + 1) (stage (j + 1)) 0 *
      kappa (j + 1) (stage (j + 1)) 0) /
        phase (j + 1) (stage (j + 1)) 0 = 1
  additive : ∀ {j : Nat}, jmin ≤ j → j < jtop → ∀ {x y : E},
    x ∈ lattice E (j : ℤ) → y ∈ lattice E (j : ℤ) →
    ((theta (j + 1) (stage (j + 1)) (x + y) *
        kappa (j + 1) (stage (j + 1)) (x + y)) /
          phase (j + 1) (stage (j + 1)) (x + y)) =
      ((theta (j + 1) (stage (j + 1)) x *
        kappa (j + 1) (stage (j + 1)) x) /
          phase (j + 1) (stage (j + 1)) x) *
      ((theta (j + 1) (stage (j + 1)) y *
        kappa (j + 1) (stage (j + 1)) y) /
          phase (j + 1) (stage (j + 1)) y)

theorem assembled_cited_parameter_change
    {jmin jtop : Nat} {stage : Nat → S}
    {theta kappa phase : Nat → S → E → ℂˣ}
    {Match : Nat → E → E → Prop}
    (D : CitedDifferentStability S jmin jtop stage Match)
    (B : CitedBHParameterChange S jmin jtop stage theta kappa phase Match D)
    (K : ActualCorrectionStability S jmin jtop stage kappa Match)
    (P : ManuscriptPhaseTransport S jmin jtop stage theta kappa phase Match) :
    MixedStrictNormalization.CitedParameterChange
      S E jmin jtop stage (fieldLayer (S := S) (E := E)) theta kappa phase Match := by
  refine
    { match_layers := B.match_layers
      match_exists := B.match_exists
      correction_transport := ?_
      transport := ?_ }
  · intro j hjlo hjhi x y hmatch
    exact K.stable hjlo hjhi hmatch
  · intro j hjlo hjhi x y hmatch lambda hdis
    exact P.transport hjlo hjhi hmatch lambda hdis

/-!
The full assembly.  The only use of a discrepancy is the local call to
`strict_step_multiplier`; no discrepancy-existence statement is an input.
-/
theorem strict_normalization_assembly
    {jmin jtop : Nat} {stage : Nat → S}
    (psiE : LocalAddCharData E)
    (hmin : jmin ≤ jtop)
    {theta kappa phase : Nat → S → E → ℂˣ}
    {Match : Nat → E → E → Prop}
    (D : CitedDifferentStability S jmin jtop stage Match)
    (B : CitedBHParameterChange S jmin jtop stage theta kappa phase Match D)
    (K : ActualCorrectionStability S jmin jtop stage kappa Match)
    (P : ManuscriptPhaseTransport S jmin jtop stage theta kappa phase Match)
    (Q : QuadraticError S jmin jtop stage theta kappa phase)
    (I : InitialDeepIdentity S jmin jtop stage theta kappa phase)
    (A : AdaptedInducingCharacterFact S jmin jtop stage theta kappa phase) :
    ∃ xi : E → ℂˣ,
      A.represents ∧ A.swan_statement ∧ A.central_statement ∧
      (∀ x : E, fieldLayer jmin (stage jmin) x →
        xi x * kappa jmin (stage jmin) x =
          phase jmin (stage jmin) x) := by
  let P' := assembled_cited_parameter_change D B K P
  have hdiscrepancy : ∀ {j : Nat}, jmin ≤ j → j < jtop →
      (∀ y : E, fieldLayer (j + 1) (stage (j + 1)) y →
        theta (j + 1) (stage (j + 1)) y *
            kappa (j + 1) (stage (j + 1)) y =
          phase (j + 1) (stage (j + 1)) y) →
      ∀ {x y : E}, fieldLayer j (stage (j + 1)) y → Match j x y →
        ∃ lambda : ℂˣ,
          theta (j + 1) (stage (j + 1)) y *
              kappa (j + 1) (stage (j + 1)) y =
            phase (j + 1) (stage (j + 1)) y * lambda := by
    intro j hjlo hjhi hdeep x y hy hmatch
    have hdeep' : ∀ t : E, t ∈ lattice E ((j : ℤ) + 1) →
        (theta (j + 1) (stage (j + 1)) t *
          kappa (j + 1) (stage (j + 1)) t) =
          phase (j + 1) (stage (j + 1)) t := by
      intro t ht
      apply hdeep t
      simpa [fieldLayer] using ht
    obtain ⟨z, hz, lambda, hfactor, hlambda⟩ :=
      StrictNormalizationDiscrepancy.strict_step_multiplier E psiE
        (j : ℤ)
        (fun t => theta (j + 1) (stage (j + 1)) t *
          kappa (j + 1) (stage (j + 1)) t)
        (fun t => phase (j + 1) (stage (j + 1)) t)
        hdeep'
        (by simpa using Q.zero hjlo hjhi)
        (by
          intro u v hu hv
          exact Q.additive hjlo hjhi hu hv)
        (by simpa [fieldLayer] using hy)
    exact ⟨lambda, hfactor⟩
  have hnorm : ∀ {j : Nat}, jmin ≤ j → j ≤ jtop → ∀ x : E,
      fieldLayer j (stage j) x →
        theta j (stage j) x * kappa j (stage j) x =
          phase j (stage j) x :=
    MixedStrictNormalization.strict_normalization_descending_induction
      (jmin := jmin) (jtop := jtop) (stage := stage)
      (Layer := fieldLayer) (theta := theta) (kappa := kappa)
      (phase := phase) (Match := Match) P' hmin I.identity hdiscrepancy
  refine ⟨A.xi, A.represents_proof, A.swan_proof, A.central_proof, ?_⟩
  intro x hx
  calc
    A.xi x * kappa jmin (stage jmin) x =
        theta jmin (stage jmin) x * kappa jmin (stage jmin) x := by
          rw [A.agrees_on_final_layer x hx]
    _ = phase jmin (stage jmin) x := by
      exact hnorm (by omega) (by omega) x hx

end Assembly

end GL3LLC.StrictNormalizationAssembly
