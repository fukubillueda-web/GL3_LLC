import GL3LLC.RankThreeTame
import GL3LLC.RegularCubicOrbit
import GL3LLC.CyclicNormRegular

/-!
# Classical essentially tame inputs in degree three

Bushnell–Henniart, The essentially tame local Langlands correspondence I,
JAMS 18 (2005), pp. 685–710, DOI 10.1090/S0894-0347-05-00487-X.
See CitedInputSources.essentiallyTame for the source locations.
The two bijections below have essentially tame domains and codomains.
The naïve one is the compact-induction parametrization after inverting
Weil induction, as in their Theorem 3.1. We use their rectifier theorem
before making any specialization to unramified pairs.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.RankThree

open LocalWeil CubicInductionConstant CategoryTheory

variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- Degree-three form of the conditions of BH05I Introduction §3.
There is no strict intermediate field. Factorization on principal
units is expressed by triviality on the kernel of the norm there. -/
def Admissible (E : Type) [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] [Algebra F E] [ValuativeExtension F E]
    [Module.Finite F E] (ξ : ContinuousQuasiChar E) : Prop :=
  (∀ ν : ContinuousQuasiChar F, ξ ≠ ν.compNorm) ∧
  ((∀ u ∈ unitFiltration E 1, normUnits F E u = 1 → ξ u = 1) →
    ramificationIndex F E = 1)

/-- An admissible pair of degree three, allowing non-Galois fields. -/
structure Pair where
  E : Type
  [field : Field E]
  [valuation : ValuativeRel E]
  [topology : TopologicalSpace E]
  [localField : IsNonarchimedeanLocalField E]
  [algebra : Algebra F E]
  [extension : ValuativeExtension F E]
  [finite : Module.Finite F E]
  [separable : Algebra.IsSeparable F E]
  degree : Module.finrank F E = 3
  tame : ¬ residueCharacteristic F ∣ ramificationIndex F E
  ξ : ContinuousQuasiChar E
  adm : Admissible F E ξ

attribute [instance] Pair.field Pair.valuation Pair.topology Pair.localField
  Pair.algebra Pair.extension Pair.finite Pair.separable

variable {F}

def Pair.Equivalent (P Q : Pair F) : Prop :=
  ∃ i : P.E ≃ₐ[F] Q.E, ∀ u : P.Eˣ, Q.ξ (Units.map i.toAlgHom.toMonoidHom u) = P.ξ u

def Pair.change (P : Pair F) (η : ContinuousQuasiChar P.E)
    (h : Admissible F P.E η) : Pair F := { P with ξ := η, adm := h }

namespace BH

/-- BH05I Appendix A.2, Proposition, pp. 707–708. -/
axiom induction_irreducible (P : Pair F) :
  LocalWeil.Irreducible F (induced F P.E P.ξ) ∧
    EssentiallyTame F (Nat.card (unramifiedTwists F (induced F P.E P.ξ)))

end BH

noncomputable def Pair.sigma (P : Pair F) : Weil F where
  rep := induced F P.E P.ξ
  dim := (induced_finrank F P.E P.ξ).trans P.degree
  sm := smooth_induced F P.E P.ξ
  irr := (BH.induction_irreducible P).1

noncomputable def Pair.parameter (P : Pair F) : TameWeil F :=
  ⟨P.sigma.cls, (BH.induction_irreducible P).2⟩

namespace BH

/-- BH05I Appendix A.3, Theorem (A.3.1), together with the
description of isomorphism in the introduction. -/
axiom induction_parametrization (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] :
    Function.Surjective (Pair.parameter (F := F)) ∧
    ∀ P Q : Pair F, P.parameter = Q.parameter ↔ P.Equivalent Q

/-- BH05I Theorem 3.1. On the induction of an admissible character this
is the class of the compact induction of Proposition 2.3. -/
axiom naive (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] : TameWeil F ≃ TameAuto F

/-- BH05I Proposition 2.4(2), pp. 695–696. -/
axiom naive_scalar (P : Pair F) :
    ∃ ω : ContinuousQuasiChar F, (naive F P.parameter).val.Scalar ω ∧
      ∀ t, ω t = P.ξ (Units.map (algebraMap F P.E).toMonoidHom t)

/-- The essentially tame correspondence, BH05I Proposition 3.2, p. 697. -/
axiom correspondence (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] : TameWeil F ≃ TameAuto F

/-- BH05I (3.2.1). -/
axiom scalar (r : TameWeil F) :
    (correspondence F r).val.Scalar r.val.det

/-- BH05I Proposition 3.2 and Theorem 3.1(4). -/
axiom twist (r : TameWeil F) (ν : ContinuousQuasiChar F)
    (s : TameWeil F) (hs : s.val = r.val.twist ν) :
    (correspondence F s).val = (correspondence F r).val.twist ν

/-- Preservation of the standard local constant by this correspondence,
as recalled in BH14, §2.3, proof of the Proposition, p. 7.
https://arxiv.org/pdf/1302.4304 -/
axiom epsilon (r : TameWeil F) (ψ : LocalAddCharData F)
    (hψ : ψ.conductor = -1) (s : ℂ) :
    r.val.eps ψ s = (correspondence F r).val.eps ψ s

/-- BH05I Corollary 3.3 and the following remark, p. 698. We use the
stated fourth-power bound. The restriction to the base will be
deduced from the scalar actions and the determinant in Lean. -/
axiom rectifier (P : Pair F) :
    ∃ μ : ContinuousQuasiChar P.E, μ^4 = 1 ∧ (∀ u ∈ unitFiltration P.E 1, μ u = 1) ∧
      ∃ h : Admissible F P.E (μ * P.ξ),
        correspondence F P.parameter = naive F (P.change (μ * P.ξ) h).parameter

end BH
end GL3LLC.RankThree
