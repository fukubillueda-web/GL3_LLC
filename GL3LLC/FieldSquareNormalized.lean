import GL3LLC.FieldSquareGaussian
import GL3LLC.StrictResidueCharacter

/-!
# Transport of the normalized additive character

The value on any integer is determined by the absolute trace of its
residue. The residue isomorphism preserves this trace.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.LocalIdentification

open CubicResidueData ResidualCharThree

variable {K F : Type} [Field K] [Field F]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (a : LocalIdentification K F)

theorem integers_surjective : Function.Surjective a.integers := by
  intro x
  obtain ⟨y, hy⟩ := a.e.surjective (x : F)
  have hm : y ∈ ringOfIntegers K := by
    rw [← mem_lattice_zero_iff, mem_lattice, ← a.order, hy, ← mem_lattice,
      mem_lattice_zero_iff]
    exact x.property
  exact ⟨⟨y, hm⟩, Subtype.ext hy⟩

/-- The standard character of the residue field is unchanged by a
coordinate identification. -/
theorem normalized [CharP (ResidueField K) 3] [CharP (ResidueField F) 3]
    (ψ : LocalAddCharData K) (hψ : NormalizedPsi K ψ) :
    NormalizedPsi F (a.psi ψ) := by
  intro x
  obtain ⟨y, rfl⟩ := a.integers_surjective x
  change ((a.psi ψ).character (a.e (y : K)) : ℂ) = _
  rw [a.psi_map, hψ, ← a.residueEquiv_apply]
  letI := residueFieldFintype K
  letI := residueFieldFintype F
  letI := ZMod.algebra (ResidueField K) 3
  letI := ZMod.algebra (ResidueField F) 3
  have he : a.residueEquiv.toRingHom.comp (algebraMap (ZMod 3) (ResidueField K)) =
      algebraMap (ZMod 3) (ResidueField F) := RingHom.ext_zmod _ _
  exact congrArg Units.val (absoluteTraceAddCharThreeUnits_map_of_ringEquiv (ResidueField K)
    a.residueEquiv (fun z => DFunLike.congr_fun he z) standardPsi0 (residueMap K y)).symm

theorem normalized_of_residueCharacteristic
    (hK : residueCharacteristic K = 3) (hF : residueCharacteristic F = 3)
    (ψ : LocalAddCharData K) :
    letI : CharP (ResidueField K) 3 :=
      hK ▸ (inferInstance : CharP (ResidueField K) (residueCharacteristic K))
    letI : CharP (ResidueField F) 3 :=
      hF ▸ (inferInstance : CharP (ResidueField F) (residueCharacteristic F))
    NormalizedPsi K ψ → NormalizedPsi F (a.psi ψ) := by
  letI : CharP (ResidueField K) 3 :=
    hK ▸ (inferInstance : CharP (ResidueField K) (residueCharacteristic K))
  letI : CharP (ResidueField F) 3 :=
    hF ▸ (inferInstance : CharP (ResidueField F) (residueCharacteristic F))
  exact a.normalized ψ

end GL3LLC.LocalIdentification
