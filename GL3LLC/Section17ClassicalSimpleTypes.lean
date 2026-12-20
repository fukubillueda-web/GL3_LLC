import GL3LLC.Section17ActualConductorLowering
import GL3LLC.Section17ActualSelfTwists

/-!
# The classical simple-type inputs consumed by automorphic lowering

This is a specialized corollary of classical simple-type theory, not an
axiom of any conductor-lowering statement. Its data are actual local fields,
algebra embeddings, matrices, characters and vectors in the given actual
representation. The field embedding, change of basis and occurring vector
are synchronized. Standardization of that vector is proved separately.

Checked sources (the first and second are also references of the manuscript):

* Bushnell, *Effective local Langlands correspondence*, author draft,
  Section 4.3 pp.11--12: classification by occurring maximal simple types;
  Section 6.5 pp.20--21: recursive deep restriction, including nonminimal
  parameters; Section 6.3 p.19: the E-pure hereditary order. Published as
  Bus14, LMS Lecture Note Series 414 (2014), pp.102--134.
  https://maths.dur.ac.uk/events/Meetings/LMS/2011/GRAF11/papers/bushnell.pdf
* Bushnell--Henniart, *Langlands parameters for epipelagic representations
  of GL_n*, Section 2.1, author version p.4: Sw=3n/e(A), e(A)=e(E/F), and
  the level-zero case. https://arxiv.org/pdf/1302.4304#page=4
* Bushnell--Henniart, Asterisque 254 (1999), Section 1.1, p.13: exactly
  3/e(E/F) unramified self-twists, citing BK93, Lemma 6.2.5. The general
  local-field setting includes positive characteristic.
  https://www.numdam.org/item/AST_1999__254__R3_0.pdf#page=18

The package uses the standard lattice-chain classification to give a
conjugator to the standard Iwahori order when e=3. E-purity then says that
the maximal ideal of E maps into its radical. Neither this compatibility
nor the deep-character formula asserts the manuscript's scalar
approximation or cancellation. Those deductions are proved in the new
lowering modules. No separability hypothesis is imposed on E/F.

For level zero we use E=F, n=0, beta=1 as a harmless marker; this is not the
usual zero-stratum parameter. There are no ramification-three occurrence
obligations in that branch. The field and matrix data below are exactly the
parts of the classical type needed by the subsequent proof, not a new
definition of maximal simple types.
-/

open LanglandsFirstMainLemma
open GL3LLC.Section17IwahoriTrace
open GL3LLC.Section17IwahoriPowers
open GL3LLC.Section17Supercuspidal
open GL3LLC.Section17ClassicalDepth
open GL3LLC.Section17ActualSelfTwists

namespace GL3LLC.Section17ClassicalSimpleTypes

universe u v

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
variable {V : Type v} [AddCommGroup V] [Module ℂ V]

/-- The exact classical input, prior to the manuscript's elementary
ramification, scalar-approximation and conductor-decrease deductions. -/
structure SimpleTypeData
    (rho : Representation ℂ (Matrix.GeneralLinearGroup (Fin 3) F) V)
    (psi : ContinuousAddChar F) where
  E : Type u
  [fieldE : Field E]
  [valuativeE : ValuativeRel E]
  [topologicalE : TopologicalSpace E]
  [localE : IsNonarchimedeanLocalField E]
  [algebraFE : Algebra F E]
  [valuativeFE : ValuativeExtension F E]
  [finiteFE : Module.Finite F E]
  degree_dvd_three : Module.finrank F E ∣ 3
  n : ℕ
  swan_formula : swanConductor F rho * ramificationIndex F E = 3 * n
  selftwist_formula : unramifiedSelfTwistNumber rho * ramificationIndex F E = 3
  level_zero : n = 0 → ramificationIndex F E = 1
  beta : E
  beta_order : ord E beta = ((-(n : ℤ)) : WithTop ℤ)
  emb : E →ₐ[F] Matrix (Fin 3) (Fin 3) F
  changeOfBasis : Matrix.GeneralLinearGroup (Fin 3) F
  ramified_radical : ramificationIndex F E = 3 →
    ∀ x : E, x ∈ lattice E 1 → IsIwahoriRadical F
      ((changeOfBasis⁻¹ : Matrix.GeneralLinearGroup (Fin 3) F) *
        emb x * (changeOfBasis : Matrix (Fin 3) (Fin 3) F))
  ramified_occurrence : ramificationIndex F E = 3 →
    ∃ v : V, v ≠ 0 ∧ ∀ g : Matrix.GeneralLinearGroup (Fin 3) F,
      InIwahoriPower F (((n / 2 + 1 : ℕ)) : ℤ)
        (((changeOfBasis⁻¹ * g * changeOfBasis :
          Matrix.GeneralLinearGroup (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) - 1) →
      rho g v = (psi (Matrix.trace
        (emb beta * ((g : Matrix (Fin 3) (Fin 3) F) - 1))) : ℂ) • v

attribute [instance] SimpleTypeData.fieldE SimpleTypeData.valuativeE
  SimpleTypeData.topologicalE SimpleTypeData.localE SimpleTypeData.algebraFE
  SimpleTypeData.valuativeFE SimpleTypeData.finiteFE

/-- The specialized classical classification/conductor/self-twist/deep-
restriction input described above. It contains no manuscript-new lowering
claim, no cancelling character, and no Swan bound on a twisted object. -/
axiom exists_simple_type_data
    (rho : Representation ℂ (Matrix.GeneralLinearGroup (Fin 3) F) V)
    (hrho : IsSupercuspidal rho)
    (psi : ContinuousAddChar F) (hpsi : IsAdditiveConductor F psi (-1)) :
    Nonempty (SimpleTypeData F rho psi)

end GL3LLC.Section17ClassicalSimpleTypes
