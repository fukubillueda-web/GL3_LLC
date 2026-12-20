import GL3LLC.AdaptedExhaustion
import GL3LLC.PrincipalLayerIndex

/-!
# The dimension formula for the adapted simple-character space

At odd level the two principal products coincide. At even level the
two free residue digits give index `q²`, and the plane calculation gives
dimension `q` for the natural type.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.AutomorphicCubic

open GodementJacquet CubicIwahoriBasis IwahoriUnits IwahoriPlaneField
open ClassicalIntertwining CompactLineCriterion Section17Supercuspidal

variable (F E : Type) [Field F] [Field E]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [ValuativeExtension F E] [Module.Finite F E]
  (hdeg : Module.finrank F E = 3) (hres : residueDegree F E = 1)
  (pi : ringOfIntegers E) (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
  (m : ℕ) (hm : 0 < m) (hp : ¬ 3 ∣ m)
  (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1)
  (hchar : residueCharacteristic F = 3)
  (β : E) (hβ : ord E β = ((-(m : ℤ)) : WithTop ℤ))
  {V : Type} [AddCommGroup V] [Module ℂ V]
  (θ : simpleGroup F E hdeg hres pi hpi m →* ℂˣ)
  (hs : SimpleAdapted F E hdeg hres pi hpi m ψ β θ)
  (ρ : Representation ℂ (Group3 F) V) (hρ : IsSupercuspidal ρ)
  (hocc : Occurs ρ _ θ)

local notation "e₃" => embUnit F E hdeg hres pi hpi
local notation "B₃" => emb F E hdeg hres pi hpi β
local notation "H₃" => simpleGroup F E hdeg hres pi hpi m

include hm hp hψ hchar hβ hs hρ hocc in
/-- The square of the dimension of the natural type equals the principal
subgroup index in the minimal cubic stratum. -/
theorem adapted_dimension :
    (Module.finrank ℂ (weightSpace ρ H₃ θ))^2 =
      Subgroup.relIndex H₃ (principalProduct F E hdeg hres pi hpi ((m+1)/2) (by omega)) := by
  let W := weightSpace ρ H₃ θ
  letI : FiniteDimensional ℂ W :=
    finite_simple_space F E hdeg hres pi hpi m ψ hψ β hβ θ hs.1 ρ hρ
  have hdeep (J : Subgroup (Group3 F)) (Λ : Representation ℂ J W)
      (hΛ : ∀ g v, (Λ g v).val = ρ g.val v.val)
      (g : Group3 F) (hj : g ∈ J) (hg : g ∈ U F ((m/2+1 : ℕ) : ℤ) (by omega)) (v : W) :
      Λ ⟨g, hj⟩ v = (ψ.character (B₃ * (g.val - 1)).trace : ℂ) • v := by
    apply Subtype.ext
    rw [hΛ, ← hs.1 g hg]
    exact v.property ⟨g, deep_le_simple F E hdeg hres pi hpi m hg⟩
  rcases Nat.even_or_odd m with ⟨h, he⟩ | ⟨h, he⟩
  · have hh : 0 < h := by omega
    have he' : m = 2*h := by omega
    obtain ⟨Λ, hΛ, hi, _⟩ := simple_type_space F E hdeg hres pi hpi m hm hp ψ hψ β hβ θ hs.1
      h hh (by omega) ρ hρ hocc
    have hβ' : ord E β = ((-((2*h : ℕ) : ℤ)) : WithTop ℤ) := he' ▸ hβ
    have hdim : Module.finrank ℂ W = residueCard F := by
      refine even_type_dimension F E hdeg hres pi hpi h hh ψ hψ hchar (by omega) β hβ'
        Λ ?_ ?_ hi
      · intro g hg v
        exact hdeep _ Λ hΛ g _ (U_antitone F _ _ (by omega) hg) v
      · intro t ht v
        have ht' := principal_mem_simple F E hdeg hres pi hpi m t (unitFiltration_antitone E hh ht)
        have hu := (embUnit_mem_U_iff F E hdeg hres pi hpi h hh t).mpr ht
        apply Subtype.ext
        rw [hΛ, ← hs.2 h hh he' (e₃ t) ht' hu]
        exact v.property ⟨e₃ t, ht'⟩
    rw [hdim]
    simp only [simpleGroup, show m / 2 + 1 = h + 1 by omega, show (m+1)/2 = h by omega]
    exact (principalProduct_relIndex F E hdeg hres pi hpi h hh hchar).symm
  · obtain ⟨Λ, hΛ, hi, _⟩ := simple_type_space F E hdeg hres pi hpi m hm hp ψ hψ β hβ θ hs.1
      (h+1) (by omega) (by omega) ρ hρ hocc
    have hdim : Module.finrank ℂ W = 1 := by
      apply odd_type_dimension F E hdeg hres pi hpi ψ h β Λ hi
      intro g hg v
      exact hdeep _ Λ hΛ g _ (U_antitone F _ _ (by omega) hg) v
    rw [hdim]
    simp only [one_pow, simpleGroup, show m / 2 + 1 = (m+1)/2 by omega, Subgroup.relIndex_self]

end GL3LLC.AutomorphicCubic
