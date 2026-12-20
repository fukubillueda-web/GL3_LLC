import GL3LLC.ClassicalWeilFactors
import GL3LLC.LocalWeilInertia

/-!
# Classical inputs for inertia

Tate, Number theoretic background, (1.4.1), p. 6, (2.2), and
(3.6.5), p. 17, for all nonarchimedean local fields.
https://ncatlab.org/nlab/files/TateNumberTheory.pdf

The Stacks Project, Lemma 58.13.5, Tag 0BUA, parts (1)–(4), for a
discrete valuation ring in a possibly infinite Galois extension.
https://stacks.math.columbia.edu/tag/0BUA
We use its finite quotient formulation for the separable closure of a
local field. Purely inseparable elements do not change the group or its
topology. The tame inertia group is an inverse limit of cyclic groups
of order prime to the residue characteristic. Wild inertia is the pro-p
kernel, equivalently the intersection of kernels of all continuous finite
quotients of inertia of order prime to p.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.LocalWeil

open MonomialInduction

noncomputable section

variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- Arithmetic Frobenius generates the discrete quotient with degree +1.
Tate (1.4.1), with inertia detected on prime-to-p roots of unity. -/
axiom frobenius_degree :
    (frobeniusLifts F).Nonempty ∧
    ∃ d : W F →* Multiplicative ℤ, d.ker = inertia F ∧
      ∀ t ∈ frobeniusLifts F, d t = Multiplicative.ofAdd 1

/-- Open subgroups of inertia in the Krull topology. -/
def openInertia (N : Subgroup (inertia F)) : Prop :=
  ∃ S : Finset (AlgebraicClosure F), ∀ g : inertia F, small F S g.val → g ∈ N

/-- The maximal pro-p subgroup, described by its tests on all finite
continuous quotients of order prime to p. -/
def wildInertia : Subgroup (inertia F) :=
  ⨅ N : {N : Subgroup (inertia F) // N.Normal ∧ openInertia F N ∧
    N.index.Coprime (residueCharacteristic F)}, N.val

instance wildInertia_normal : (wildInertia F).Normal :=
  Subgroup.normal_iInf_normal fun N => N.property.1

/-- Stacks 0BUA in terms of the open normal subgroups of inertia
containing wild inertia. Each indicated quotient of tame inertia is
finite cyclic of order prime to p. -/
axiom tame_quotient (N : Subgroup (inertia F)) [N.Normal] (ho : openInertia F N)
    (hw : wildInertia F ≤ N) :
    Finite (inertia F ⧸ N) ∧ IsCyclic (inertia F ⧸ N) ∧
      (Nat.card (inertia F ⧸ N)).Coprime (residueCharacteristic F)

/-- Tate (3.6.5) for any unramified complex quasi-character, expressed
in terms of its value on an arithmetic Frobenius lift. For the power
of the absolute value with exponent u, this value is q^u. All unramified
complex quasi-characters have this form. The minus sign corresponds to
arithmetic Frobenius, the inverse of the uniformizer image. -/
axiom central_unramified (V : FDRep ℂ (W F)) (hV : smooth F V)
    (ψ : LocalAddCharData F) (φ : W F →* ℂˣ) (hφ : ∀ g ∈ inertia F, φ g = 1)
    (t : W F) (ht : t ∈ frobeniusLifts F) :
    central F (twist V φ) ψ =
      central F V ψ * (φ t) ^ (-((artinConductor F V : ℤ) +
        (Module.finrank ℂ V : ℤ) * ψ.conductor))

end
end GL3LLC.LocalWeil
