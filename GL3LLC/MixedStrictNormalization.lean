import GL3LLC.MixedStrictCorrection
import GL3LLC.MixedStrictStability
import GL3LLC.ManuscriptCorrectionCharacter
import GL3LLC.Section13
import Mathlib.Tactic

/-!
# Strict normalization: the descending-induction core

The representation-theoretic input in the manuscript is a parameter-change
theorem: a change at depth `j` preserves the simple-character data, preserves
the relevant different, and transports the correction character.  The current
formal development has no common type for the two cubic parameter fields and
their Iwahori order, so this file records the smallest interface needed from
that cited input.

The theorem below does not assume the desired normalization.  Its hypotheses
separate the initial deep identity and the depth-one discrepancy calculation
from the parameter-change/transport interface.  The proof is the genuinely
new finite descending induction and the compatibility of the correction
character through all successive changes of parameter.
-/

open scoped BigOperators LaurentSeries PowerSeries
open LanglandsFirstMainLemma

namespace GL3LLC.MixedStrictNormalization

/- The common codomain is written as `ℂˣ`, as in the local correction-character
   construction.  `S` is an abstract space of parameter stages and `X` is an
   abstract space of polynomial-coordinate test elements. -/
structure CitedParameterChange
    (S X : Type*) (jmin jtop : Nat)
    (stage : Nat → S)
    (Layer : Nat → S → X → Prop)
    (theta kappa phase : Nat → S → X → ℂˣ)
    (Match : Nat → X → X → Prop) where
  /-- A matched pair consists of a new depth-`j` test element and its old
      depth-`j` polynomial-coordinate representative. -/
  match_layers :
    ∀ {j : Nat}, jmin ≤ j → j < jtop → ∀ {x y : X},
      Match j x y →
        Layer j (stage j) x ∧ Layer j (stage (j + 1)) y

  /-- Every new depth-`j` test element has an old representative. -/
  match_exists :
    ∀ {j : Nat}, jmin ≤ j → j < jtop → ∀ {x : X},
      Layer j (stage j) x → ∃ y : X, Match j x y

  /-- Correction-character transport under a matched parameter change. -/
  correction_transport :
    ∀ {j : Nat}, jmin ≤ j → j < jtop → ∀ {x y : X},
      Match j x y →
        kappa j (stage j) x = kappa (j + 1) (stage (j + 1)) y

  /-- The cited parameter-change theorem for the simple-character and phase
      factors.  The explicit `lambda` argument is the discrepancy multiplier
      selected at this depth; this is what couples the cited change-of-
      parameter theorem to the new descending-induction step. -/
  transport :
    ∀ {j : Nat}, jmin ≤ j → j < jtop → ∀ {x y : X},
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

namespace CitedParameterChange

variable {S X : Type*} {jmin jtop : Nat}
  {stage : Nat → S}
  {Layer : Nat → S → X → Prop}
  {theta kappa phase : Nat → S → X → ℂˣ}
  {Match : Nat → X → X → Prop}

/- This is the local algebraic consequence of the transport clauses.  It is
   kept separate so that the induction theorem below visibly uses correction
   transport rather than silently absorbing it into a combined character. -/
theorem combined_transport
    (I : CitedParameterChange S X jmin jtop stage Layer theta kappa phase Match)
    {j : Nat} (hlo : jmin ≤ j) (hhi : j < jtop)
    {x y : X} (hmatch : Match j x y) (lambda : ℂˣ)
    (hdis : theta (j + 1) (stage (j + 1)) y *
        kappa (j + 1) (stage (j + 1)) y =
      phase (j + 1) (stage (j + 1)) y * lambda) :
    ∃ mu : ℂˣ,
      theta j (stage j) x * kappa j (stage j) x =
        (theta (j + 1) (stage (j + 1)) y *
          kappa (j + 1) (stage (j + 1)) y) * mu ∧
      phase j (stage j) x =
        phase (j + 1) (stage (j + 1)) y * lambda * mu := by
  obtain ⟨mu, ht, hp⟩ := I.transport hlo hhi hmatch lambda hdis
  refine ⟨mu, ?_, hp⟩
  rw [ht, I.correction_transport hlo hhi hmatch]
  ac_rfl

end CitedParameterChange

/-!
The main interface theorem.  `hdiscrepancy` is the exact finite-layer fact
obtained from trace duality and the quadratic-error estimate: once the identity
is known one layer deeper, the old parameter's discrepancy at depth `j` is a
single additive multiplier `lambda`.  The cited parameter-change facts are
only supplied through `I.transport`.
-/
theorem strict_normalization_descending_induction
    {S X : Type*} {jmin jtop : Nat}
    {stage : Nat → S}
    {Layer : Nat → S → X → Prop}
    {theta kappa phase : Nat → S → X → ℂˣ}
    {Match : Nat → X → X → Prop}
    (I : CitedParameterChange S X jmin jtop stage Layer theta kappa phase Match)
    (hmin : jmin ≤ jtop)
    (hinitial : ∀ x : X,
      Layer jtop (stage jtop) x →
        theta jtop (stage jtop) x * kappa jtop (stage jtop) x =
          phase jtop (stage jtop) x)
    (hdiscrepancy : ∀ {j : Nat}, jmin ≤ j → j < jtop →
      (∀ y : X, Layer (j + 1) (stage (j + 1)) y →
        theta (j + 1) (stage (j + 1)) y *
            kappa (j + 1) (stage (j + 1)) y =
          phase (j + 1) (stage (j + 1)) y) →
      ∀ {x y : X}, Layer j (stage (j + 1)) y → Match j x y →
        ∃ lambda : ℂˣ,
          theta (j + 1) (stage (j + 1)) y *
              kappa (j + 1) (stage (j + 1)) y =
            phase (j + 1) (stage (j + 1)) y * lambda) :
    ∀ {j : Nat}, jmin ≤ j → j ≤ jtop → ∀ x : X,
      Layer j (stage j) x →
        theta j (stage j) x * kappa j (stage j) x =
          phase j (stage j) x := by
  have hone_step : ∀ {j : Nat}, jmin ≤ j → j < jtop →
      (∀ y : X, Layer (j + 1) (stage (j + 1)) y →
        theta (j + 1) (stage (j + 1)) y *
            kappa (j + 1) (stage (j + 1)) y =
          phase (j + 1) (stage (j + 1)) y) →
      ∀ x : X, Layer j (stage j) x →
        theta j (stage j) x * kappa j (stage j) x =
          phase j (stage j) x := by
    intro j hjlo hjhi hdeep x hx
    obtain ⟨y, hmatch⟩ := I.match_exists hjlo hjhi hx
    have hylayer : Layer j (stage (j + 1)) y :=
      (I.match_layers hjlo hjhi hmatch).2
    obtain ⟨lambda, hdis⟩ := hdiscrepancy hjlo hjhi hdeep hylayer hmatch
    obtain ⟨mu, hcombined, hphase⟩ :=
      CitedParameterChange.combined_transport I hjlo hjhi hmatch lambda hdis
    calc
      theta j (stage j) x * kappa j (stage j) x =
          (theta (j + 1) (stage (j + 1)) y *
            kappa (j + 1) (stage (j + 1)) y) * mu := hcombined
      _ = (phase (j + 1) (stage (j + 1)) y * lambda) * mu := by
        rw [hdis]
      _ = phase j (stage j) x := by
        rw [hphase]

  have hdesc : ∀ d : Nat, d ≤ jtop - jmin → ∀ x : X,
      Layer (jtop - d) (stage (jtop - d)) x →
        theta (jtop - d) (stage (jtop - d)) x *
            kappa (jtop - d) (stage (jtop - d)) x =
          phase (jtop - d) (stage (jtop - d)) x := by
    intro d
    induction d with
    | zero =>
        intro hd x hx
        simpa using hinitial x hx
    | succ d ih =>
        intro hd x hx
        have hdi : d ≤ jtop - jmin := by omega
        have hjlo : jmin ≤ jtop - (d + 1) := by omega
        have hjhi : jtop - (d + 1) < jtop := by omega
        have hsub : jtop - (d + 1) + 1 = jtop - d := by omega
        have hdeep : ∀ y : X,
            Layer ((jtop - (d + 1)) + 1)
                (stage ((jtop - (d + 1)) + 1)) y →
            theta ((jtop - (d + 1)) + 1)
                (stage ((jtop - (d + 1)) + 1)) y *
                kappa ((jtop - (d + 1)) + 1)
                (stage ((jtop - (d + 1)) + 1)) y =
              phase ((jtop - (d + 1)) + 1)
                (stage ((jtop - (d + 1)) + 1)) y := by
          intro y hy
          rw [hsub] at hy ⊢
          exact ih hdi y hy
        exact hone_step hjlo hjhi hdeep x hx

  intro j hjlo hjtop x hx
  have hd : jtop - j ≤ jtop - jmin := by omega
  have hsub : jtop - (jtop - j) = j := by omega
  have hx' : Layer (jtop - (jtop - j))
      (stage (jtop - (jtop - j))) x := by
    rw [hsub]
    exact hx
  have h := hdesc (jtop - j) hd x hx'
  rw [hsub] at h
  exact h

/-!
The correction-character part of the result is useful independently of the
phase identity.  It states compatibility after any finite chain of successive
parameter changes.  The chain is supplied by the cited parameter-change
theorem; the equality is proved here by induction on its length.
-/
theorem correction_character_transport_along_chain
    {S X : Type*} {jmin jtop : Nat}
    {stage : Nat → S}
    {Layer : Nat → S → X → Prop}
    {theta kappa phase : Nat → S → X → ℂˣ}
    {Match : Nat → X → X → Prop}
    (I : CitedParameterChange S X jmin jtop stage Layer theta kappa phase Match)
    (hmin : jmin ≤ jtop)
    (x : Nat → X)
    (hchain : ∀ d : Nat, d < jtop - jmin →
      Match (jtop - (d + 1)) (x (d + 1)) (x d)) :
    ∀ d : Nat, d ≤ jtop - jmin →
      kappa (jtop - d) (stage (jtop - d)) (x d) =
        kappa jtop (stage jtop) (x 0) := by
  intro d
  induction d with
  | zero =>
      intro hd
      rfl
  | succ d ih =>
      intro hd
      have hlt : d < jtop - jmin := by omega
      have hjlo : jmin ≤ jtop - (d + 1) := by omega
      have hjhi : jtop - (d + 1) < jtop := by omega
      have hsub : jtop - (d + 1) + 1 = jtop - d := by omega
      have hk := I.correction_transport hjlo hjhi (hchain d hlt)
      calc
        kappa (jtop - (d + 1)) (stage (jtop - (d + 1))) (x (d + 1)) =
            kappa (jtop - d) (stage (jtop - d)) (x d) := by
                simpa only [hsub] using hk
        _ = kappa jtop (stage jtop) (x 0) := ih (by omega)

end GL3LLC.MixedStrictNormalization
