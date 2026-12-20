import GL3LLC.Section17ClassicalDepth
import GL3LLC.Section17ScalarApproximation

/-!
# Strict conductor decrease for an actual cubic simple-character occurrence

For an actual smooth irreducible cuspidal GL₃ representation of Swan 3a,
an occurring totally ramified cubic parameter supplies a determinant twist
of strictly smaller Swan conductor. The scalar approximation, character,
fixed vector, preservation of supercuspidality, and conductor inequality
are all constructed. The external input is the classical depth theory in
`Section17ClassicalDepth`, not a conductor-lowering axiom.

The parameter-field embedding and the occurrence of its deep character
are explicit simple-stratum data. Obtaining such data for every relevant
representation, and excluding the unramified-cubic family, remain separate
application obligations. This theorem does not assume those deductions.
-/

open LanglandsFirstMainLemma
open GL3LLC.Section17IwahoriTrace
open GL3LLC.Section17IwahoriPowers
open GL3LLC.Section17IwahoriFixedVector
open GL3LLC.Section17IwahoriFixedGroup
open GL3LLC.Section17Supercuspidal
open GL3LLC.Section17ClassicalDepth

namespace GL3LLC.Section17ActualConductorLowering

variable (F E : Type*) [Field F] [Field E]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [ValuativeExtension F E] [Module.Finite F E]
variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The full one-step deduction on actual representations and local fields.
No lowering character, scalar approximation, fixed vector in the twist, or
bound on the twisted conductor is an input. -/
theorem exists_lower_swan_inverse_twist
    (hram : ramificationIndex F E = 3) (hres : residueDegree F E = 1)
    (a : ℕ) (ha : 0 < a)
    (psi : ContinuousAddChar F) (hpsi : IsAdditiveConductor F psi (-1))
    (pi : F) (hpi : ord F pi = 1)
    (beta : E) (hbeta : ord E beta = ((-(3 * (a : ℤ))) : WithTop ℤ))
    (emb : E →ₐ[F] Matrix (Fin 3) (Fin 3) F)
    (hrad : ∀ x : E, x ∈ lattice E 1 → IsIwahoriRadical F (emb x))
    (rho : Representation ℂ (Matrix.GeneralLinearGroup (Fin 3) F) V)
    (hrho : IsSupercuspidal rho) (hswan : swanConductor F rho = 3 * a)
    (v : V) (hv : v ≠ 0)
    (heigen : ∀ (Y : Matrix (Fin 3) (Fin 3) F) (hY : IsIntegralIwahori F Y),
      rho (iwahoriElement F ha pi hpi Y hY) v =
        (psi (Matrix.trace (emb beta * (pi ^ a • Y))) : ℂ) • v) :
    ∃ chi : ContinuousQuasiChar F,
      IsMultiplicativeConductor F chi (a + 1) ∧
      IsSupercuspidal (inverseDeterminantTwist rho chi) ∧
      swanConductor F (inverseDeterminantTwist rho chi) ≤ 3 * a - 1 ∧
      swanConductor F (inverseDeterminantTwist rho chi) < swanConductor F rho := by
  obtain ⟨b, hb, hscalar⟩ :=
    Section17ScalarApproximation.exists_iwahori_scalar_approximation
      F E hram hres a pi hpi beta hbeta emb hrad
  obtain ⟨chi, hcond, w, hw, hfixed⟩ :=
    exists_inverse_twist_iwahori_fixed_vector
      F a ha psi hpsi b hb pi hpi (emb beta) hscalar rho v hv heigen
  have htwist := hrho.inverseDeterminantTwist_of_conductor chi (a + 1) hcond
  have hbound := swan_le_of_iwahori_fixed F (inverseDeterminantTwist rho chi)
    htwist (3 * a) (by omega) ⟨w, hw, by simpa only [Nat.cast_mul, Nat.cast_ofNat]
      using hfixed⟩
  exact ⟨chi, hcond, htwist, hbound, by rw [hswan]; omega⟩

/-- The deep-range inequality needed to apply the recursive simple-character
restriction formula when the Swan conductor is a positive multiple of 3. -/
theorem deep_level_le_swan (a : ℕ) (ha : 0 < a) :
    (3 * a) / 2 + 1 ≤ 3 * a := by omega

/-- The same conductor decrease starting directly from the actual deep
simple-character occurrence on `U^(floor(3a/2)+1)`. The shallower-domain
restriction and the passage to the scaled Iwahori chart are proved here. -/
theorem exists_lower_swan_inverse_twist_of_deep_character
    (hram : ramificationIndex F E = 3) (hres : residueDegree F E = 1)
    (a : ℕ) (ha : 0 < a)
    (psi : ContinuousAddChar F) (hpsi : IsAdditiveConductor F psi (-1))
    (pi : F) (hpi : ord F pi = 1)
    (beta : E) (hbeta : ord E beta = ((-(3 * (a : ℤ))) : WithTop ℤ))
    (emb : E →ₐ[F] Matrix (Fin 3) (Fin 3) F)
    (hrad : ∀ x : E, x ∈ lattice E 1 → IsIwahoriRadical F (emb x))
    (rho : Representation ℂ (Matrix.GeneralLinearGroup (Fin 3) F) V)
    (hrho : IsSupercuspidal rho) (hswan : swanConductor F rho = 3 * a)
    (v : V) (hv : v ≠ 0)
    (heigen : ∀ g : Matrix.GeneralLinearGroup (Fin 3) F,
      InIwahoriPower F (((3 * a) / 2 + 1 : ℕ) : ℤ)
        ((g : Matrix (Fin 3) (Fin 3) F) - 1) →
      rho g v = (psi (Matrix.trace
        (emb beta * ((g : Matrix (Fin 3) (Fin 3) F) - 1))) : ℂ) • v) :
    ∃ chi : ContinuousQuasiChar F,
      IsMultiplicativeConductor F chi (a + 1) ∧
      IsSupercuspidal (inverseDeterminantTwist rho chi) ∧
      swanConductor F (inverseDeterminantTwist rho chi) ≤ 3 * a - 1 ∧
      swanConductor F (inverseDeterminantTwist rho chi) < swanConductor F rho := by
  apply exists_lower_swan_inverse_twist F E hram hres a ha psi hpsi pi hpi
    beta hbeta emb hrad rho hrho hswan v hv
  intro Y hY
  have hmem : InIwahoriPower F (3 * (a : ℤ)) (pi ^ a • Y) :=
    (three_mul_iff_uniformizer_pow_smul F a pi hpi _).2 ⟨Y, hY, rfl⟩
  have hdeep : InIwahoriPower F (((3 * a) / 2 + 1 : ℕ) : ℤ) (pi ^ a • Y) :=
    inIwahoriPower_antitone F (by exact_mod_cast deep_level_le_swan a ha) hmem
  have h := heigen (iwahoriElement F ha pi hpi Y hY)
    (by simpa only [iwahoriElement, coe_oneAddGL, add_sub_cancel_left] using hdeep)
  simpa only [iwahoriElement, coe_oneAddGL, add_sub_cancel_left] using h

end GL3LLC.Section17ActualConductorLowering

#print axioms GL3LLC.Section17ActualConductorLowering.exists_lower_swan_inverse_twist
#print axioms GL3LLC.Section17ActualConductorLowering.exists_lower_swan_inverse_twist_of_deep_character
