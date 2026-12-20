import GL3LLC.StrictResidueCharacter
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-!
# Existence of the normalized additive character

A nontrivial additive character of the residue field extends from the ring of
integers to the field. The extension is continuous because its kernel contains
the maximal ideal.
-/

open LanglandsFirstMainLemma Filter Topology

namespace GL3LLC.CubicResidueData

open ResidualCharThree

noncomputable abbrev complexUnitsDivisible : DivisibleBy (Additive ℂˣ) ℤ :=
  divisibleByOfSMulRightSurj (A := Additive ℂˣ) (α := ℤ) (fun {n} hn => by
    change Function.Surjective (fun a : ℂˣ => a ^ n)
    intro z
    have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
    refine ⟨Units.mk0 ((z : ℂ) ^ (n : ℂ)⁻¹)
      (Complex.cpow_ne_zero_iff.mpr (Or.inl z.ne_zero)), ?_⟩
    apply Units.ext
    rw [Units.val_zpow_eq_zpow_val, Units.val_mk0, ← Complex.cpow_mul_int,
      inv_mul_cancel₀ hn', Complex.cpow_one])

variable (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- Realize any nontrivial residue character by a local character of conductor
minus one. -/
theorem exists_with_residue (χ : FiniteAddChar (ResidueField F)) (hχ : χ ≠ 1) :
    ∃ ψ : LocalAddCharData F, ψ.conductor = -1 ∧
      ∀ a : ringOfIntegers F, (ψ.character (a : F) : ℂ) = χ (residueMap F a) := by
  let f := (finiteAddCharToUnits χ).toAddMonoidHom.comp (residueMap F).toAddMonoidHom
  letI : DivisibleBy (Additive ℂˣ) ℤ := complexUnitsDivisible
  obtain ⟨g, hg⟩ :=
    (Module.Baer.of_divisible (Additive ℂˣ)).extension_property_addMonoidHom
      (ringOfIntegers F).subtype.toAddMonoidHom (ringOfIntegers F).subtype_injective f
  let Ψ : AddChar F ℂˣ := AddChar.toAddMonoidHomEquiv.symm g
  have hres (a : ringOfIntegers F) : Ψ (a : F) = finiteAddCharToUnits χ (residueMap F a) :=
    congrArg Additive.toMul (DFunLike.congr_fun hg a)
  have ht (x : F) (hx : x ∈ lattice F 1) : Ψ x = 1 := by
    let a : ringOfIntegers F := ⟨x, (mem_lattice_zero_iff F).mp
      (lattice_antitone F (by decide : (0 : ℤ) ≤ 1) hx)⟩
    change Ψ (a : F) = 1
    rw [hres a, (residueMap_eq_zero_iff F a).mpr hx, AddChar.map_zero_eq_one]
  have hc : Continuous Ψ := by
    rw [continuous_iff_continuousAt]
    intro x
    have h : Tendsto (fun y => y - x) (𝓝 x) (𝓝 0) := by
      have hsub : Continuous (fun y => y - x) := continuous_id.sub continuous_const
      simpa using hsub.tendsto x
    apply tendsto_const_nhds.congr'
    filter_upwards [h ((lattice_isOpen F 1).mem_nhds (zero_mem (lattice F 1)))] with y hy
    have he := ht (y - x) hy
    rw [AddChar.map_sub_eq_div, div_eq_one] at he
    exact he.symm
  let ψ : ContinuousAddChar F := ⟨Ψ, hc⟩
  have hcond : IsAdditiveConductor F ψ (-1) := by
    apply IsAdditiveConductor.of_boundary
    · rw [neg_neg]
      exact ht
    · rw [neg_neg, sub_self]
      intro hvan
      apply hχ
      ext x
      obtain ⟨a, rfl⟩ := residueMap_surjective F x
      have he : Ψ (a : F) = 1 := hvan _ ((mem_lattice_zero_iff F).mpr a.property)
      rw [hres] at he
      exact congrArg Units.val he
  exact ⟨⟨ψ, -1, hcond⟩, rfl, fun a => congrArg Units.val (hres a)⟩

private theorem trace_std_ne_one (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [Finite k]
    [Algebra (ZMod p) k] : traceAddChar (ZMod p) k ZMod.stdAddChar ≠ 1 := by
  obtain ⟨x, hx⟩ := Algebra.trace_surjective (ZMod p) k 1
  intro he
  have hh : ZMod.stdAddChar (Algebra.trace (ZMod p) k x) = 1 := DFunLike.congr_fun he x
  rw [hx, ← (ZMod.stdAddChar (N := p)).map_zero_eq_one,
    ZMod.injective_stdAddChar.eq_iff] at hh
  exact one_ne_zero hh

/-- Every nonarchimedean local field admits a character of conductor minus one. -/
theorem exists_conductor_neg_one : ∃ ψ : LocalAddCharData F, ψ.conductor = -1 := by
  let p := residueCharacteristic F
  letI : Fact p.Prime := ⟨residueCharacteristic_prime F⟩
  letI := ZMod.algebra (ResidueField F) p
  obtain ⟨ψ, hψ, _⟩ := exists_with_residue F _ (trace_std_ne_one p (ResidueField F))
  exact ⟨ψ, hψ⟩

/-- In residue characteristic three the restriction can be prescribed using
the standard character of the prime field and the absolute trace. -/
theorem exists_normalized_psi [CharP (ResidueField F) 3] :
    ∃ ψ : LocalAddCharData F, ψ.conductor = -1 ∧ NormalizedPsi F ψ := by
  letI := ZMod.algebra (ResidueField F) 3
  exact exists_with_residue F _ (trace_std_ne_one 3 (ResidueField F))

end GL3LLC.CubicResidueData
