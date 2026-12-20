import GL3LLC.DeepNormalForm
import GL3LLC.BoundaryFieldPullback
import GL3LLC.BoundaryCompositumNorm
import GL3LLC.DepressedConductor

/-!
# Common compact induction for reciprocally scaled boundary data

We build the inducing line from the half-depth restriction, in the
chosen uniformizer basis. Multiplying the parameter by a unit and
dividing the additive variable by the same unit leaves both the simple
character and the adapted inducing line unchanged.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.AutomorphicCubic

open GodementJacquet CubicIwahoriBasis CompactInducedLine Section17Supercuspidal
open Section17ClassicalDepth ArtinTraceCharacter

variable (F E : Type) [Field F] [Field E]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [ValuativeExtension F E] [Module.Finite F E]
  (hdeg : Module.finrank F E = 3) (hres : residueDegree F E = 1)
  (pi : ringOfIntegers E) (hpi : (ValuativeRel.valuation E).IsUniformizer (pi:E))
  (m : ℕ) (hm : 0 < m) (hp : ¬ 3 ∣ m)
  (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1) (hchar : residueCharacteristic F = 3)
  (β : E) (hβ : ord E β = ((-(m:ℤ):ℤ):WithTop ℤ))
  (ξ : ContinuousQuasiChar E)
  (hξ : ∀ t ∈ unitFiltration E ((m+1)/2),
    ξ t = ψ.character (Algebra.trace F E (β * ((t:E)-1))))
  (u : F) (hu : ord F u = 0)
  (φ : LocalAddCharData F) (hφ : ∀ x, φ.character x = ψ.character (u⁻¹*x))

local notation "e₃" => emb F E hdeg hres pi hpi
local notation "H₃" => simpleGroup F E hdeg hres pi hpi m

include hm hp hψ hchar hβ hξ in
/-- The field phase suffices to construct the line in both parities. -/
theorem adapted_of_phase :
    ∃ (I : Subgroup (Group3 F)) (χ : I →* ℂˣ),
      Adapted F E hdeg hres pi hpi ψ m β ξ I χ := by
  rcases Nat.even_or_odd m with ⟨h,he⟩ | ⟨h,rfl⟩
  · have he' : m = 2*h := by omega
    subst he'
    obtain ⟨χ,hχ⟩ := (exists_unique_adapted_even F E hdeg hres pi hpi ψ hψ hchar
      h (by omega) hp β hβ ξ (fun t ht => hξ t (unitFiltration_antitone E (by omega) ht))).exists
    exact ⟨_,χ,hχ⟩
  · obtain ⟨χ,hχ⟩ := (exists_unique_adapted_odd F E hdeg hres pi hpi ψ hψ
      h β hβ ξ (fun t ht => hξ t (unitFiltration_antitone E (by omega) ht))).exists
    exact ⟨_,χ,hχ⟩

omit [Module.Finite F E] in
include hu in
theorem scaled_order :
    ord E (algebraMap F E u * β) = ord E β := by
  rw [ord_mul, ord_algebraMap, hu, smul_zero, zero_add]

include hu hφ in
/-- The two matrix phases also agree on the quadratic layer. -/
theorem rescale_adapted (I : Subgroup (Group3 F)) (χ : I →* ℂˣ)
    (ht : Adapted F E hdeg hres pi hpi ψ m β ξ I χ) :
    Adapted F E hdeg hres pi hpi φ m (algebraMap F E u * β) ξ I χ := by
  have hu0 := (ord_ne_top_iff F).mp (show ord F u ≠ ⊤ by simp [hu])
  have htr (X : Mat F) : (e₃ (algebraMap F E u * β) * X).trace = u * (e₃ β * X).trace := by
    rw [← Algebra.smul_def, map_smul, smul_mul_assoc, Matrix.trace_smul, smul_eq_mul]
  refine ⟨ht.1,?_,?_⟩
  · intro ho
    obtain ⟨hfac,hle,hval⟩ := ht.2.1 ho
    refine ⟨hfac,hle,fun x hx => ?_⟩
    rw [hval x hx, hφ, htr, inv_mul_cancel_left₀ hu0]
  · intro h hh he
    obtain ⟨hfac,hle,hval⟩ := ht.2.2 h hh he
    refine ⟨hfac,hle,fun x hx => ?_⟩
    rw [hval x hx, hφ, htr, htr, mul_div_assoc, ← mul_sub, inv_mul_cancel_left₀ hu0]

include hm hp hψ hchar hβ hξ hu hφ in
/-- The two model statements have the very same character on H¹ and
the very same representation on the compact induction space. -/
theorem scaled_models (hφc : φ.conductor = -1) :
    ∃ (θ : H₃ →* ℂˣ) (I : Subgroup (Group3 F)) (χ : I →* ℂˣ),
      let A : CubicParameter F m := .mk E hdeg hres pi hpi β hβ θ
      let B : CubicParameter F m := .mk E hdeg hres pi hpi (algebraMap F E u * β)
        ((scaled_order F E β u hu).trans hβ) θ
      let π := rep I χ
      A.IsAdapted ψ ∧ A.Model ψ π ξ ∧ B.IsAdapted φ ∧ B.Model φ π ξ ∧
      IsSupercuspidal π ∧ swanConductor F π = m ∧
      ∀ (t : Fˣ) (v : space I χ),
        π (Units.map (algebraMap F (Mat F)).toMonoidHom t) v =
          (ξ (Units.map (algebraMap F E).toMonoidHom t) : ℂ) • v := by
  obtain ⟨I,χ,ht⟩ := adapted_of_phase F E hdeg hres pi hpi m hm hp ψ hψ hchar β hβ ξ hξ
  have ht' := rescale_adapted F E hdeg hres pi hpi m ψ β ξ u hu φ hφ I χ ht
  obtain ⟨hle,hs,ha⟩ := simple_adapted_restriction F E hdeg hres pi hpi m hm ψ hψ hchar
    β hβ ξ I χ ht
  obtain ⟨_,hs',_⟩ := simple_adapted_restriction F E hdeg hres pi hpi m hm φ hφc hchar
    _ ((scaled_order F E β u hu).trans hβ) ξ I χ ht'
  have hi : IsInduced I χ (rep I χ) := ⟨LinearEquiv.refl ℂ _,fun _ _ => rfl⟩
  have hπ := adapted_supercuspidal F E hdeg hres pi hpi m hm hp ψ hψ hchar β hβ ξ
    I χ ht (rep I χ) hi
  have hw := model_swan F E hdeg hres pi hpi ψ hψ m hm β hβ ξ I χ ht _ hi hπ hchar hp
  refine ⟨χ.comp (Subgroup.inclusion hle),I,χ,hs,⟨fun t h => (ha t h).symm,I,χ,ht,hi⟩,
    hs',⟨fun t h => (ha t h).symm,I,χ,ht',hi⟩,hπ,hw,?_⟩
  intro t v
  have he : Units.map (algebraMap F (Mat F)).toMonoidHom t =
      embUnit F E hdeg hres pi hpi (Units.map (algebraMap F E).toMonoidHom t) :=
    Units.ext ((e₃).commutes (t:F)).symm
  rw [he]
  exact central_character F E hdeg hres pi hpi ψ m β ξ I χ ht (rep I χ) hi t v

end GL3LLC.AutomorphicCubic
