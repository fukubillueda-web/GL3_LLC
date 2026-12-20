import GL3LLC.CubicResidueData

/-!
# Minimal generators for a totally ramified cubic extension

A parameter of order `-m` with `3 ∤ m` generates the extension. Multiplying
its cube by the `m`-th power of a base uniformizer gives a unit whose
reduction generates the residue extension. The argument applies also in
the inseparable case.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.CubicMinimalGenerator

open CubicResidueData

variable (F E : Type) [Field F] [Field E]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [ValuativeExtension F E] [Module.Finite F E]
  (hdeg : Module.finrank F E = 3) (hres : residueDegree F E = 1)
  (m : ℕ) (hprime : ¬ 3 ∣ m) (β : E) (hβ : ord E β = ((-(m : ℤ) : ℤ) : WithTop ℤ))

include hdeg hres hprime in
theorem coprime_ramificationIndex : m.Coprime (ramificationIndex F E) := by
  rw [ramification_three F E hdeg hres, Nat.coprime_comm]
  exact (Nat.prime_three.coprime_iff_not_dvd).mpr hprime

include hdeg hres hprime hβ in
/-- The value group of the embedded base field is `3ℤ`. -/
theorem not_mem_range : β ∉ Set.range (algebraMap F E) := by
  rintro ⟨x, rfl⟩
  have hx : x ≠ 0 := by
    intro he
    rw [he, map_zero, ord_zero] at hβ
    exact WithTop.coe_ne_top hβ.symm
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp ((ord_ne_top_iff F).mpr hx)
  rw [ord_algebraMap, ramification_three F E hdeg hres, ← hn,
    ← WithTop.coe_nsmul, nsmul_eq_mul, WithTop.coe_eq_coe] at hβ
  omega

include hdeg hres hprime hβ in
/-- In prime degree the only proper subalgebra is the base field. -/
theorem adjoin_eq_top : Algebra.adjoin F ({β} : Set E) = ⊤ := by
  have hp : Nat.Prime (Module.finrank F E) := hdeg.symm ▸ Nat.prime_three
  apply ((Subalgebra.isSimpleOrder_of_finrank_prime F E hp).eq_bot_or_eq_top _).resolve_left
  intro hbot
  have hmem : β ∈ Algebra.adjoin F ({β} : Set E) := Algebra.subset_adjoin (Set.mem_singleton β)
  rw [hbot, Algebra.mem_bot] at hmem
  exact not_mem_range F E hdeg hres m hprime β hβ hmem

variable (ϖ : F) (hϖ : (ValuativeRel.valuation F).IsUniformizer ϖ)

include hdeg hres hβ hϖ in
theorem ord_normalized : ord E (algebraMap F E ϖ ^ m * β ^ 3) = 0 := by
  rw [ord_mul, ord_pow, ord_pow, ord_algebraMap, ramification_three F E hdeg hres,
    ord_uniformizer F hϖ, hβ, ← WithTop.coe_one, ← WithTop.coe_nsmul, ← WithTop.coe_nsmul,
    ← WithTop.coe_nsmul, ← WithTop.coe_add, ← WithTop.coe_zero, WithTop.coe_eq_coe]
  simp only [nsmul_eq_mul]
  ring

/-- The normalized cube as an integral element of the extension. -/
noncomputable def normalized : ringOfIntegers E :=
  ⟨algebraMap F E ϖ ^ m * β ^ 3, (ord_nonneg_iff_mem_integer E _).mp
    (ord_normalized F E hdeg hres m β hβ ϖ hϖ).ge⟩

@[simp] theorem normalized_val :
    (normalized F E hdeg hres m β hβ ϖ hϖ : E) = algebraMap F E ϖ ^ m * β ^ 3 := rfl

theorem residue_ne_zero : residueMap E (normalized F E hdeg hres m β hβ ϖ hϖ) ≠ 0 := by
  rw [Ne, residueMap_eq_zero_iff, mem_lattice, normalized_val,
    ord_normalized F E hdeg hres m β hβ ϖ hϖ]
  simp

/-- Degree one of the residue extension makes every residue a generator. -/
theorem residue_adjoin_eq_top :
    Algebra.adjoin (ResidueField F)
      ({residueMap E (normalized F E hdeg hres m β hβ ϖ hϖ)} : Set (ResidueField E)) = ⊤ := by
  apply top_unique
  intro z _
  obtain ⟨t, rfl⟩ := (commonResidue F E hdeg hres).surjective z
  exact Subalgebra.algebraMap_mem _ t

end GL3LLC.CubicMinimalGenerator
