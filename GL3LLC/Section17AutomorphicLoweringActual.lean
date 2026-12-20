import GL3LLC.Section17SimpleTypeRamification
import GL3LLC.Section17StratumConjugation
import GL3LLC.Section17ActualTwistMinimum

/-!
# Automorphic conductor lowering on actual GL₃ representations

The actual unramified self-twist number is computed from representation
equivalences. Outside the case of three such self-twists, every actual
smooth irreducible cuspidal representation has a character twist of positive
Swan conductor prime to three. The classical simple-type input supplies
the parameter data; total ramification, scalar selection, determinant
cancellation, fixedness, strict decrease and minimality are proved.

The hypothesis uses the self-twist characterization of the manuscript's
unramified-cubic family. No arbitrary family predicate, one-step lowering
field, parameter-field witness, or deep eigenvector is an input to the
final theorem. This module does not construct the family's inducing pairs
or the full local Langlands correspondence.
-/

open LanglandsFirstMainLemma
open GL3LLC.Section17IwahoriFixedVector
open GL3LLC.Section17Supercuspidal
open GL3LLC.Section17ClassicalDepth
open GL3LLC.Section17ClassicalSimpleTypes
open GL3LLC.Section17SimpleTypeRamification
open GL3LLC.Section17StratumConjugation
open GL3LLC.Section17ActualConductorLowering
open GL3LLC.Section17ActualSelfTwists
open GL3LLC.Section17ActualTwistMinimum

namespace GL3LLC.Section17AutomorphicLoweringActual

universe u v

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
variable {V : Type v} [AddCommGroup V] [Module ℂ V]

/-- The classical simple-type data force positive Swan conductor outside
the actual three-self-twist case, including exclusion of level zero. -/
theorem swan_pos_of_selftwist_number_ne_three
    (rho : Representation ℂ (Matrix.GeneralLinearGroup (Fin 3) F) V)
    (hrho : IsSupercuspidal rho)
    (psi : ContinuousAddChar F) (hpsi : IsAdditiveConductor F psi (-1))
    (ht : unramifiedSelfTwistNumber rho ≠ 3) :
    0 < swanConductor F rho := by
  obtain ⟨D⟩ := exists_simple_type_data F rho hrho psi hpsi
  exact (totally_ramified_of_selftwist_number_ne_three F rho psi D ht).2.2.2.2

/-- At a positive Swan conductor divisible by three, the actual parameter,
embedding and occurring vector are supplied by the classical type theorem.
Every subsequent step, including synchronized conjugation, is proved. -/
theorem exists_strictly_lower_swan_twist
    (rho : Representation ℂ (Matrix.GeneralLinearGroup (Fin 3) F) V)
    (hrho : IsSupercuspidal rho)
    (psi : ContinuousAddChar F) (hpsi : IsAdditiveConductor F psi (-1))
    (pi : F) (hpi : ord F pi = 1)
    (ht : unramifiedSelfTwistNumber rho ≠ 3)
    (hdiv : 3 ∣ swanConductor F rho) :
    ∃ chi : ContinuousQuasiChar F,
      IsSmoothCharacter F chi ∧
      IsSupercuspidal (inverseDeterminantTwist rho chi) ∧
      swanConductor F (inverseDeterminantTwist rho chi) < swanConductor F rho := by
  obtain ⟨D⟩ := exists_simple_type_data F rho hrho psi hpsi
  obtain ⟨he, _hdegree, hres, hn, hpos⟩ :=
    totally_ramified_of_selftwist_number_ne_three F rho psi D ht
  obtain ⟨a, haeq⟩ := hdiv
  have ha : 0 < a := by omega
  obtain ⟨v, hv, heigen⟩ := D.ramified_occurrence he
  have hstandard := standardize_occurring_iwahori_eigenvector
    F (((D.n / 2 + 1 : ℕ)) : ℤ) psi D.changeOfBasis (D.emb D.beta) rho v hv heigen
  let emb := conjugatedEmbedding F D.changeOfBasis D.emb
  have hrad := conjugatedEmbedding_radical F D.changeOfBasis D.emb (D.ramified_radical he)
  have hbeta : ord D.E D.beta = ((-(3 * (a : ℤ))) : WithTop ℤ) := by
    simpa [hn, haeq] using D.beta_order
  have hdeep : ∀ g : Matrix.GeneralLinearGroup (Fin 3) F,
      Section17IwahoriPowers.InIwahoriPower F (((3 * a) / 2 + 1 : ℕ) : ℤ)
        ((g : Matrix (Fin 3) (Fin 3) F) - 1) →
      rho g (rho D.changeOfBasis⁻¹ v) = (psi (Matrix.trace
        (emb D.beta * ((g : Matrix (Fin 3) (Fin 3) F) - 1))) : ℂ) •
          rho D.changeOfBasis⁻¹ v := by
    simpa only [hn, haeq, emb, conjugatedEmbedding_apply] using hstandard.2
  obtain ⟨chi, hcond, htwist, _hbound, hless⟩ :=
    exists_lower_swan_inverse_twist_of_deep_character
      F D.E he hres a ha psi hpsi pi hpi D.beta hbeta emb hrad rho hrho haeq
      (rho D.changeOfBasis⁻¹ v) hstandard.1 hdeep
  exact ⟨chi, isSmoothCharacter_of_conductor F hcond, htwist, hless⟩

/-- The manuscript conductor-lowering conclusion, with the exceptional
family expressed by its actual unramified self-twist number. All parameter
and occurrence witnesses are supplied by the explicitly cited classical
theorem rather than required as hypotheses. -/
theorem exists_prime_to_three_swan_twist
    (rho : Representation ℂ (Matrix.GeneralLinearGroup (Fin 3) F) V)
    (hrho : IsSupercuspidal rho)
    (psi : ContinuousAddChar F) (hpsi : IsAdditiveConductor F psi (-1))
    (pi : F) (hpi : ord F pi = 1)
    (ht : unramifiedSelfTwistNumber rho ≠ 3) :
    ∃ chi : ContinuousQuasiChar F,
      IsSmoothCharacter F chi ∧
      IsSupercuspidal (inverseDeterminantTwist rho chi) ∧
      PrimeToThreePositive (swanConductor F (inverseDeterminantTwist rho chi)) ∧
      unramifiedSelfTwistNumber (inverseDeterminantTwist rho chi) =
        unramifiedSelfTwistNumber rho := by
  obtain ⟨chi, hchi, htwist, htcount, _hle, hminimum⟩ :=
    exists_supercuspidal_twist_minimum F rho hrho
  have ht' : unramifiedSelfTwistNumber (inverseDeterminantTwist rho chi) ≠ 3 := by
    simpa only [htcount] using ht
  have hpos := swan_pos_of_selftwist_number_ne_three
    F (inverseDeterminantTwist rho chi) htwist psi hpsi ht'
  have hprime : ¬ 3 ∣ swanConductor F (inverseDeterminantTwist rho chi) := by
    intro hdiv
    obtain ⟨eta, heta, _, hless⟩ := exists_strictly_lower_swan_twist
      F (inverseDeterminantTwist rho chi) htwist psi hpsi pi hpi ht' hdiv
    obtain ⟨d, hd⟩ := heta
    exact (not_lt_of_ge (hminimum eta d hd)) hless
  exact ⟨chi, hchi, htwist, ⟨hpos, hprime⟩, htcount⟩

end GL3LLC.Section17AutomorphicLoweringActual

#print axioms GL3LLC.Section17AutomorphicLoweringActual.exists_prime_to_three_swan_twist
