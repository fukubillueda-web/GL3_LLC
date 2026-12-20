import GL3LLC.CubicSimpleCharacter
import GL3LLC.CubicMinimalGenerator

/-!
# Two classical intertwining inputs

Bushnell, *Effective local Langlands correspondence*, author draft,
https://maths.dur.ac.uk/events/Meetings/LMS/2011/GRAF11/papers/bushnell.pdf
(appeared in LMS Lecture Note Series 414, 2014).

* §1.1, Proposition, pp. 3–4. We use only the case of a character
  (a one-dimensional irreducible representation) on an open subgroup
  of GL₃, with open kernel and compact image modulo the centre.
* §3.1, Definition and Proposition, §3.2, p. 9, §4.1, Lemma (2)–(3),
  p. 10 and §6.5, pp. 20–21. We use the minimal-element formulas and
  the intertwining theorem for the regular action of a cubic field on
  itself in its power basis. Here the centralizer B is E, det_B is the
  identity, and b is the integer ring. Thus H¹ is the product in
  simpleGroup and J¹ uses the layer at floor((m+1)/2). The set J¹ Bˣ J¹
  is Eˣ J¹. The inclusion below is all that is needed.

The second input applies to the simple character on H¹ alone. The
intertwining calculation for the inducing line, including the even
jump, is separate. No adaptedness is assumed in either input.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.ClassicalIntertwining

open AutomorphicCubic GodementJacquet CubicMinimalGenerator
open Section17IwahoriPowers CompactInducedLine Section17Supercuspidal

/-- Intertwining of a line is equality on the intersection.
The variable k is the element before conjugation. -/
def Intertwines {G : Type} [Group G] (I : Subgroup G) (χ : I →* ℂˣ) (g : G) : Prop :=
  ∀ k (hk : k ∈ I) (hc : g*k*g⁻¹ ∈ I), χ ⟨g*k*g⁻¹,hc⟩ = χ ⟨k,hk⟩

theorem self {G : Type} [Group G] (I : Subgroup G) (χ : I →* ℂˣ) (g : G) (hg : g ∈ I) :
    Intertwines I χ g := by
  intro k hk _
  let t : I := ⟨g,hg⟩
  let u : I := ⟨k,hk⟩
  change χ (t*u*t⁻¹) = χ u
  rw [map_mul, map_mul, map_inv, mul_comm (χ t), mul_inv_cancel_right]

theorem restrict {G : Type} [Group G] (I H : Subgroup G) (h : H ≤ I) (χ : I →* ℂˣ)
    (g : G) (hg : Intertwines I χ g) :
    Intertwines H (χ.comp (Subgroup.inclusion h)) g :=
  fun k hk hc => hg k (h hk) (h hc)

variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- Bushnell §1.1, line case, transported to an arbitrary realization. -/
axiom compact_induction (I : Subgroup (Group3 F)) (χ : I →* ℂˣ)
    (ho : IsOpen (I : Set (Group3 F))) (hk : IsOpen (χ.ker : Set I))
    (hc : ∃ C : Set (Group3 F), IsCompact C ∧ ∀ g ∈ I, ∃ t : Fˣ, ∃ k ∈ C,
      g = Units.map (algebraMap F (Mat F)).toMonoidHom t * k)
    (hi : ∀ g, Intertwines I χ g ↔ g ∈ I)
    {V : Type} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (Group3 F) V)
    (hind : IsInduced I χ ρ) : IsSupercuspidal ρ

/-- Bushnell §§3.1–3.2, 4.1 and 6.5, minimal regular representation case. -/
axiom minimal_intertwining (E : Type) [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] [Algebra F E] [ValuativeExtension F E] [Module.Finite F E]
    (hdeg : Module.finrank F E = 3) (hres : residueDegree F E = 1)
    (pi : ringOfIntegers E) (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
    (m : ℕ) (hm : 0 < m) (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1)
    (β : E) (hβ : ord E β = ((-(m : ℤ)) : WithTop ℤ))
    (hgen : Algebra.adjoin F ({β} : Set E) = ⊤)
    (hc : m.Coprime (ramificationIndex F E))
    (ϖ : F) (hϖ : (ValuativeRel.valuation F).IsUniformizer ϖ)
    (hu : residueMap E (normalized F E hdeg hres m β hβ ϖ hϖ) ≠ 0)
    (hr : Algebra.adjoin (ResidueField F)
      ({residueMap E (normalized F E hdeg hres m β hβ ϖ hϖ)} : Set (ResidueField E)) = ⊤)
    (hpure : ∀ (t : Eˣ) (r : ℤ) (X : Mat F), InIwahoriPower F r X →
      let T := embUnit F E hdeg hres pi hpi t
      InIwahoriPower F r (T.val * X * (T⁻¹).val))
    (θ : simpleGroup F E hdeg hres pi hpi m →* ℂˣ)
    (hθ : Simple F E hdeg hres pi hpi m ψ β θ)
    (g : Group3 F) (hg : Intertwines _ θ g) :
    g ∈ extendedGroup F E hdeg hres pi hpi m hm

end GL3LLC.ClassicalIntertwining
