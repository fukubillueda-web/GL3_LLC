import GL3LLC.Section17ClassicalDepth
import GL3LLC.Section17Supercuspidal
import GL3LLC.Section17ActualSelfTwists
import Mathlib.Data.Nat.Find

/-!
# A minimum-conductor twist of an actual supercuspidal representation

We minimize the canonical natural-valued Swan conductor over continuous
characters trivial on some unit-filtration group. This character class
contains one and is closed under products. The actual determinant twist
therefore has minimum Swan conductor also under every further twist from
this class. Supercuspidality and the unramified self-twist number are
preserved by the already proved representation-theoretic results.

The sole external invariant used here is the standard Swan conductor.
Neither a conductor-lowering statement nor the existence of a minimum is
an additional classical input.
-/

namespace GL3LLC.Section17ActualTwistMinimum

open LanglandsFirstMainLemma
open Section17IwahoriFixedVector Section17Supercuspidal
open Section17ActualSelfTwists Section17ClassicalDepth

noncomputable section

variable (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- The permitted twisting characters have a unit-filtration group in
their kernel. In particular this holds for every exact-conductor character. -/
def IsSmoothCharacter (chi : ContinuousQuasiChar F) : Prop :=
  ∃ d : ℕ, QuasiCharTrivialOnUnitFiltration F chi d

theorem isSmoothCharacter_one : IsSmoothCharacter F (1 : ContinuousQuasiChar F) := by
  refine ⟨0, ?_⟩
  intro u _hu
  rfl

/-- The product is trivial at the maximum of two witnessing depths. -/
theorem IsSmoothCharacter.mul {chi eta : ContinuousQuasiChar F}
    (hchi : IsSmoothCharacter F chi) (heta : IsSmoothCharacter F eta) :
    IsSmoothCharacter F (chi * eta) := by
  obtain ⟨d, hd⟩ := hchi
  obtain ⟨e, he⟩ := heta
  refine ⟨max d e, ?_⟩
  exact QuasiCharTrivialOnUnitFiltration.mul F
    (quasiCharTrivialOnUnitFiltration_mono F (le_max_left d e) hd)
    (quasiCharTrivialOnUnitFiltration_mono F (le_max_right d e) he)

theorem isSmoothCharacter_of_conductor
    {chi : ContinuousQuasiChar F} {d : ℕ}
    (hchi : IsMultiplicativeConductor F chi d) : IsSmoothCharacter F chi :=
  ⟨d, hchi.trivial⟩

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Natural-number well-ordering produces a genuine minimum twist of the
given supercuspidal representation. Its local minimum property applies to
every subsequent character trivial on any unit-filtration group. -/
theorem exists_supercuspidal_twist_minimum
    (rho : Representation ℂ (Matrix.GeneralLinearGroup (Fin 3) F) V)
    (hrho : IsSupercuspidal rho) :
    ∃ chi : ContinuousQuasiChar F,
      IsSmoothCharacter F chi ∧
      IsSupercuspidal (inverseDeterminantTwist rho chi) ∧
      unramifiedSelfTwistNumber (inverseDeterminantTwist rho chi) =
        unramifiedSelfTwistNumber rho ∧
      swanConductor F (inverseDeterminantTwist rho chi) ≤ swanConductor F rho ∧
      ∀ (eta : ContinuousQuasiChar F) (d : ℕ),
        QuasiCharTrivialOnUnitFiltration F eta d →
          swanConductor F (inverseDeterminantTwist rho chi) ≤
            swanConductor F (inverseDeterminantTwist
              (inverseDeterminantTwist rho chi) eta) := by
  classical
  let P : ℕ → Prop := fun n => ∃ chi : ContinuousQuasiChar F,
    IsSmoothCharacter F chi ∧ swanConductor F (inverseDeterminantTwist rho chi) = n
  have hex : ∃ n : ℕ, P n := by
    refine ⟨swanConductor F rho, 1, isSmoothCharacter_one F, ?_⟩
    rw [inverseDeterminantTwist_one]
  obtain ⟨chi, hchi, hvalue⟩ := Nat.find_spec hex
  have hminimum : ∀ eta : ContinuousQuasiChar F, IsSmoothCharacter F eta →
      swanConductor F (inverseDeterminantTwist rho chi) ≤
        swanConductor F (inverseDeterminantTwist rho eta) := by
    intro eta heta
    rw [hvalue]
    exact Nat.find_min' hex ⟨eta, heta, rfl⟩
  obtain ⟨dchi, hdchi⟩ := hchi
  refine ⟨chi, ⟨dchi, hdchi⟩, hrho.inverseDeterminantTwist_of_trivial chi dchi hdchi,
    unramifiedSelfTwistNumber_inverseDeterminantTwist rho chi, ?_, ?_⟩
  · simpa only [inverseDeterminantTwist_one] using
      hminimum 1 (isSmoothCharacter_one F)
  · intro eta d heta
    rw [inverseDeterminantTwist_mul]
    exact hminimum (chi * eta) (IsSmoothCharacter.mul F ⟨dchi, hdchi⟩ ⟨d, heta⟩)

end

end GL3LLC.Section17ActualTwistMinimum
