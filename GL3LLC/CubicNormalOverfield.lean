import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.NumberTheory.LocalField.Basic
import Mathlib.Topology.Algebra.Valued.NormedValued

/-!
# A local normal closure for the cubic induction constant

For a finite separable extension `E/F`, take its normal closure inside an
algebraic closure of `E`. The spectral norm over `E` extends the given valuation
on both levels of the tower. Use `open scoped GL3LLC.CubicNormalOverfield` for
the local-field and Galois instances on `overfield F E`.
-/

namespace GL3LLC.CubicNormalOverfield

noncomputable section

variable (F E : Type) [Field F] [Field E] [Algebra F E]

/-- The normal closure containing the given copy of `E`. -/
abbrev overfield : Type := IntermediateField.normalClosure F E (AlgebraicClosure E)

variable [Module.Finite F E]

scoped instance finiteOverE : Module.Finite E (overfield F E) :=
  Module.Finite.of_restrictScalars_finite F E (overfield F E)

scoped instance isNormalClosure : IsNormalClosure F E (overfield F E) := by
  letI : IsAlgClosure F (AlgebraicClosure E) := IsAlgClosure.ofAlgebraic F E _
  letI : Nonempty (E →ₐ[F] AlgebraicClosure E) := ⟨IsScalarTower.toAlgHom F E _⟩
  exact isNormalClosure_normalClosure F E (AlgebraicClosure E)

/-- Every conjugate of `E` is separable over `F`, even when the ambient
algebraic closure is inseparable over `F`. -/
scoped instance galoisOverF [Algebra.IsSeparable F E] :
    IsGalois F (overfield F E) := by
  refine isGalois_iff.mpr ⟨?_, IsNormalClosure.normal (K := E)⟩
  apply (le_separableClosure_iff F (AlgebraicClosure E) _).mp
  apply normalClosure_le_iff.mpr
  intro i
  haveI : Algebra.IsSeparable F i.fieldRange :=
    AlgEquiv.Algebra.isSeparable (AlgEquiv.ofInjectiveField i)
  exact le_separableClosure F _ _

scoped instance galoisOverE [Algebra.IsSeparable F E] :
    IsGalois E (overfield F E) :=
  IsGalois.tower_top_of_isGalois F E (overfield F E)

section SpectralNorm

variable (K L : Type) [Field K] [Field L] [Algebra K L]
  [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

private structure LocalExtension where
  valuation : ValuativeRel L
  topology : TopologicalSpace L
  localField : @IsNonarchimedeanLocalField L _ valuation topology
  extension : @ValuativeExtension K L _ _ _ valuation _

open scoped NNReal in
/-- The topology comes from the spectral norm, and finite dimensionality
over the complete locally compact base gives local compactness. -/
private def spectralExtension [Module.Finite K L] : LocalExtension K L := by
  letI : UniformSpace K := IsTopologicalAddGroup.rightUniformSpace K
  letI : IsUniformAddGroup K := isUniformAddGroup_of_addCommGroup
  letI : Valued K (ValuativeRel.ValueGroupWithZero K) := inferInstance
  letI : (Valued.v : Valuation K (ValuativeRel.ValueGroupWithZero K)).RankOne :=
    { hom' := ValuativeRel.IsRankLeOne.nonempty.some.emb (R := K).comp
        MonoidWithZeroHom.ValueGroup₀.embedding
      strictMono' := ValuativeRel.IsRankLeOne.nonempty.some.strictMono.comp
        MonoidWithZeroHom.ValueGroup₀.embedding_strictMono }
  letI : NontriviallyNormedField K := Valued.toNontriviallyNormedField K _
  letI : NontriviallyNormedField L := spectralNorm.nontriviallyNormedField K L
  letI : NormedAlgebra K L := spectralNorm.normedAlgebra K L
  letI : IsUltrametricDist L := IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm
    (isNonarchimedean_spectralNorm (K := K) (L := L))
  letI : Valued L ℝ≥0 := NormedField.toValued
  letI : ValuativeRel L := ValuativeRel.ofValuation (NormedField.valuation (K := L))
  letI : (NormedField.valuation (K := L)).Compatible := Valuation.Compatible.ofValuation _
  refine ⟨inferInstance, inferInstance, {
    toIsValuativeTopology := ?_
    toLocallyCompactSpace := ?_
    toIsNontrivial := ?_ }, ⟨?_⟩⟩
  · exact IsValuativeTopology.of_mem_nhds_iff_vle (NormedField.valuation (K := L))
      (fun {_ _} => Valued.mem_nhds)
  · exact LocallyCompactSpace.of_finiteDimensional_of_complete K L
  · exact (ValuativeRel.isNontrivial_iff_isNontrivial (NormedField.valuation (K := L))).2
      inferInstance
  · intro x y
    change ‖algebraMap K L x‖₊ ≤ ‖algebraMap K L y‖₊ ↔ x ≤ᵥ y
    rw [← NNReal.coe_le_coe]
    change spectralNorm K L (algebraMap K L x) ≤ spectralNorm K L (algebraMap K L y) ↔ x ≤ᵥ y
    rw [spectralNorm_extends, spectralNorm_extends, Valued.toNormedField.norm_le_iff]
    exact (Valuation.Compatible.vle_iff_le (v := ValuativeRel.valuation K) x y).symm

end SpectralNorm

variable [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]

scoped instance valuation : ValuativeRel (overfield F E) :=
  (spectralExtension E (overfield F E)).valuation

scoped instance topology : TopologicalSpace (overfield F E) :=
  (spectralExtension E (overfield F E)).topology

scoped instance localField : IsNonarchimedeanLocalField (overfield F E) :=
  (spectralExtension E (overfield F E)).localField

scoped instance extendsE : ValuativeExtension E (overfield F E) :=
  (spectralExtension E (overfield F E)).extension

scoped instance extendsF [ValuativeRel F] [ValuativeExtension F E] :
    ValuativeExtension F (overfield F E) where
  vle_iff_vle x y := by
    rw [IsScalarTower.algebraMap_apply F E (overfield F E),
      IsScalarTower.algebraMap_apply F E (overfield F E),
      ValuativeExtension.vle_iff_vle, ValuativeExtension.vle_iff_vle]

end

end GL3LLC.CubicNormalOverfield
