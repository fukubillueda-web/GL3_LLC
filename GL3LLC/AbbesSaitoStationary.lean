import GL3LLC.FourierStationaryLine
import GL3LLC.DeformationRational
import GL3LLC.WeilCyclicLine
import GL3LLC.WittPrimitive

/-!
# Local Fourier transformation of a Legendre triple at infinity

This is the infinity-to-infinity case of Abbes and Saito, Compos. Math.
146 (2010), Theorem 3.9 (iv′), p. 1521, equation (3.9.1).
See also §§2.13–2.16, 3.1–3.4 and https://doi.org/10.1112/S0010437X09004631.

The parameters U and T are rational germs of positive order in u.
They define nonconstant maps from the henselian trait at u = 0,
finite on the local henselizations (Stacks, 0BXX and 0GIN). We use
the equivalence of finite separable extensions under completion for
henselian discretely valued fields (Krasner). The completed extensions
are required to be separable. Both target points are at infinity.
The irreducible finite-image input has a single slope greater than one.

For the wild factor the geometric character is specified by the
inverse Witt character of §1.11. The tame quotient, cyclic
trivialization and completed Witt calculation are kept separate.
The exact critical equation implies (2.13.2). Here ν(b) = 0,
ν(d) = 1. The constant line in (3.3.4) has geometric Frobenius
eigenvalue the negative quadratic sum, by the trace formula.
-/

open LanglandsFirstMainLemma
open scoped LaurentSeries GL3LLC.CloseFields

namespace GL3LLC.Fourier

open WittPolar LocalWeil MonomialInduction CubicResidueData CategoryTheory
open LaurentEmbedding HahnSeries

noncomputable section

def CyclicTrivialized (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (χ : ContinuousQuasiChar F) (n : ℕ) : Prop :=
  ∃ (T : Type) (_ : Field T) (_ : ValuativeRel T) (_ : TopologicalSpace T)
    (_ : IsNonarchimedeanLocalField T) (_ : Algebra F T) (_ : ValuativeExtension F T)
    (_ : Module.Finite F T) (_ : IsGalois F T),
    IsCyclic (T ≃ₐ[F] T) ∧ Module.finrank F T = n ∧
      ∀ g : W T, lift F χ (inclusion F T g) = 1

variable {k : Type} [Field k] [Finite k] [CharP k 3]

local notation "δ" => LaurentSeries.derivative (V := k) k
local notation "u" => (single (1 : ℤ) (1 : k))

/-- Abbes–Saito 3.9 with p = 3 and the exact critical equation.
No cubic degree, discriminant, or relation between the input and
an adapted character is assumed. -/
axiom abbes_saito (U T : k⸨X⸩) (hU : 0 < U.order) (hT : 0 < T.order)
    [Algebra.IsSeparable k⸨X⸩ (Extension U hU)]
    [Algebra.IsSeparable k⸨X⸩ (Extension T hT)]
    (hrU : Rational U) (hrT : Rational T)
    (b d : k⸨X⸩) (hb : b = U⁻¹) (hd : d = T⁻¹)
    (hb' : δ b ≠ 0) (hd' : δ d ≠ 0)
    (hdc : -1/2 * (δ d / δ b) ≠ 0)
    (V : FDRep ℂ (W k⸨X⸩)) (hs : smooth k⸨X⸩ V)
    (hi : Irreducible k⸨X⸩ V) (hf : Set.Finite (Set.range V.ρ))
    (hl : Module.finrank ℂ V < swan k⸨X⸩ V)
    (χ : ContinuousQuasiChar k⸨X⸩) (hχ : Set.Finite (Set.range χ))
    (hiχ : Nonempty (V ≅ induced k⸨X⸩ (Extension U hU) χ))
    {n : ℕ} (hn : 0 < n) (C : WittPolar.Vector k n) (hC : C ≠ 0)
    (hW : IsCharacter C (character C))
    (hc : CyclicTrivialized k⸨X⸩ (character C) (3 ^ (n+1))) (ht : Represents C χ)
    (m : ℕ) (hfil : Fil m C) (hm : ord k⸨X⸩ (u * D C) = ↑(-(m : ℤ)))
    (he : D C + d * δ b = 0)
    (hνb : ord k⸨X⸩ (u * δ b / b) = 0)
    (hνd : ord k⸨X⸩ (u * δ d / d) = 1)
    (hlt : 2 * 0 + 3 * 1 < (3 - 2) * m)
    (q : W k⸨X⸩ →* ℂˣ) (hq : unramified k⸨X⸩ q)
    (hqg : ∀ g ∈ frobeniusLifts k⸨X⸩, (q g⁻¹ : ℂ) = gaussian k) :
    Nonempty (Laumon.cycles k standardPsi0 .infinity V ≅
      push T hT (stationaryLine b d hdc χ) q)

end
end GL3LLC.Fourier
