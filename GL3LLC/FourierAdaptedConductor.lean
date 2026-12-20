import GL3LLC.FourierUniformizer
import GL3LLC.DeepNormalForm

/-!
# Conductor of the character entering the Fourier construction

For adapted cubic data the trace of an integral element kills the
linear phase on the field units of depth m, including in the inseparable
case. Thus only the character of conductor m+1 contributes on that
layer of the product. Quadratic characters are tame by divisibility of
the principal units by two.
-/

open LanglandsFirstMainLemma

namespace GL3LLC

open AutomorphicCubic GodementJacquet

namespace Fourier

section Cubic

variable (F E : Type) [Field F] [Field E]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [ValuativeExtension F E] [Module.Finite F E]
  (hdeg : Module.finrank F E = 3) (hres : residueDegree F E = 1)
  (pi : ringOfIntegers E) (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
  (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1)
  (m : ℕ) (hm : 0 < m) (β : E) (hβ : ord E β = ((-(m : ℤ)) : WithTop ℤ))
  (ξ : ContinuousQuasiChar E) (I : Subgroup (Group3 F)) (χ : I →* ℂˣ)
  (htype : Adapted F E hdeg hres pi hpi ψ m β ξ I χ)
  (hchar : residueCharacteristic F = 3)

include hdeg hres hpi hψ hm hβ hchar

theorem trivial_of_linear_trace
    (hlin : ∀ u ∈ unitFiltration E (m / 2 + 1),
      ξ u = ψ.character (Algebra.trace F E (β * ((u : E) - 1)))) :
    QuasiCharTrivialOnUnitFiltration E ξ m := by
  intro u hu
  rw [hlin u (unitFiltration_antitone E (by omega) hu)]
  apply (ψ.trivialOnLattice_iff 1).mpr (by omega)
  apply CubicWildDifferent.trace_integral F E hdeg hres hchar pi hpi
  have hb : β ∈ lattice E (-(m : ℤ)) := (mem_lattice E).mpr hβ.ge
  simpa only [neg_add_cancel] using
    mul_mem_lattice E hb (StationaryQuadraticConductor.unit_displacement_mem E hm hu)

include htype

/-- The inducing field character is trivial on the m-th unit group. -/
theorem adapted_trivial : QuasiCharTrivialOnUnitFiltration E ξ m := by
  apply trivial_of_linear_trace F E hdeg hres pi hpi ψ hψ m hm β hβ ξ hchar
  obtain ⟨_,hdeep⟩ := deep_character F E hdeg hres pi hpi ψ hψ m hm β hβ ξ I χ htype hchar
  intro u hu
  obtain ⟨_,he⟩ := htype.1 u
  have hu' := (IwahoriPlaneField.embUnit_mem_U_iff F E hdeg hres pi hpi
    (m / 2 + 1) (by omega) u).mpr hu
  exact he.symm.trans ((hdeep _ hu').trans (field_linear_phase F E hdeg hres pi hpi ψ β u))

theorem adapted_conductor_le :
    (canonicalLocalQuasiCharData E ξ).conductor ≤ m :=
  ((canonicalLocalQuasiCharData E ξ).trivialOnUnitFiltration_iff m).mp
    (adapted_trivial F E hdeg hres pi hpi ψ hψ m hm β hβ ξ I χ htype hchar)

end Cubic

section Characters

variable (E : Type) [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E]

theorem square_tame (hc : residueCharacteristic E = 3)
    (κ : ContinuousQuasiChar E) (hκ : κ ^ 2 = 1) :
    QuasiCharTrivialOnUnitFiltration E κ 1 := by
  intro u hu
  obtain ⟨v,hv⟩ := (principal_pow_bijective E hc 2 (by decide)).surjective ⟨u,hu⟩
  have he : v.val ^ 2 = u := congrArg Subtype.val hv
  rw [← he, map_pow, ← ContinuousQuasiChar.pow_apply, hκ, ContinuousQuasiChar.one_apply]

/-- A product with two characters trivial on the last nontrivial layer
retains the exact conductor of its middle character. -/
theorem product_conductor (m : ℕ) (hm : 0 < m) (ξ χ κ : ContinuousQuasiChar E)
    (hξ : QuasiCharTrivialOnUnitFiltration E ξ m)
    (hχ : IsMultiplicativeConductor E χ (m + 1))
    (hκ : QuasiCharTrivialOnUnitFiltration E κ 1) :
    IsMultiplicativeConductor E (ξ * χ * κ) (m + 1) := by
  have he (u : Eˣ) (hu : u ∈ unitFiltration E m) : (ξ * χ * κ) u = χ u := by
    rw [ContinuousQuasiChar.mul_apply, ContinuousQuasiChar.mul_apply, hξ u hu,
      hκ u (unitFiltration_antitone E hm hu), one_mul, mul_one]
  apply IsMultiplicativeConductor.of_succ_boundary
  · intro u hu
    exact (he u (unitFiltration_antitone E (by omega) hu)).trans (hχ.trivial u hu)
  · intro h
    exact hχ.not_trivialOnPredecessor fun u hu => (he u hu).symm.trans (h u hu)

end Characters

end Fourier

namespace CubicParameter

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {m : ℕ} (A : CubicParameter F m)
  (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1)
  (hchar : residueCharacteristic F = 3) (hm : 0 < m)
  {V : Type} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (Group3 F) V)
  (ξ : ContinuousQuasiChar A.E) (hmodel : A.Model ψ ρ ξ)

include hψ hchar hm

theorem agrees_trivial (had : A.IsAdapted ψ)
    (ha : Agrees F A.E A.degree A.res A.pi A.uniformizer m A.θ ξ) :
    QuasiCharTrivialOnUnitFiltration A.E ξ m :=
  Fourier.trivial_of_linear_trace F A.E A.degree A.res A.pi A.uniformizer ψ hψ m hm
    A.β A.order ξ hchar
    (agrees_deep F A.E A.degree A.res A.pi A.uniformizer m ψ A.β A.θ had ξ ha)

include hmodel

theorem model_trivial : QuasiCharTrivialOnUnitFiltration A.E ξ m := by
  obtain ⟨I,χ,htype,_⟩ := hmodel.2
  exact Fourier.adapted_trivial F A.E A.degree A.res A.pi A.uniformizer ψ hψ m hm A.β
    A.order ξ I χ htype hchar

theorem model_conductor_le : (canonicalLocalQuasiCharData A.E ξ).conductor ≤ m :=
  ((canonicalLocalQuasiCharData A.E ξ).trivialOnUnitFiltration_iff m).mp
    (A.model_trivial ψ hψ hchar hm ρ ξ hmodel)

/-- Conductor of the Fourier product, given the pole conductor of the
Artin–Schreier factor and the quadratic identity for the Kummer factor. -/
theorem fourier_conductor (χ κ : ContinuousQuasiChar A.E)
    (hχ : IsMultiplicativeConductor A.E χ (m + 1)) (hκ : κ ^ 2 = 1) :
    IsMultiplicativeConductor A.E (ξ * χ * κ) (m + 1) :=
  Fourier.product_conductor A.E m hm ξ χ κ (A.model_trivial ψ hψ hchar hm ρ ξ hmodel) hχ
    (Fourier.square_tame A.E ((residueCharacteristic_extension_eq F A.E).trans hchar) κ hκ)

end CubicParameter
end GL3LLC
