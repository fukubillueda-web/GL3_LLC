import GL3LLC.CubicNormalOverfield
import LanglandsFirstMainLemma.LocalField.Extension
import Mathlib.FieldTheory.LinearDisjoint

/-!
# A totally ramified cubic after base change of degree prime to three

Linear disjointness makes the tensor product a field. Equip it with
the spectral valuation and compare the valuation rings by integrality.
Multiplicativity of the ramification indices then shows that the cubic
extension stays totally ramified and recovers the other relative index.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.BoundaryCompositum

open scoped Classical TensorProduct

variable (F E T : Type) [Field F] [Field E] [Field T]
  [Algebra F E] [Algebra F T] [Module.Finite F E] [Module.Finite F T]
  (hdeg : Module.finrank F E = 3) (ht : ¬ 3 ∣ Module.finrank F T)

omit [Module.Finite F E] [Module.Finite F T] in
include hdeg ht in
/-- Coprime degrees force the tensor algebra itself to be a field. -/
theorem tensor_isField : IsField (E ⊗[F] T) := by
  apply IntermediateField.LinearDisjoint.isField_of_forall F E T
  intro K _ _ i j
  apply IntermediateField.LinearDisjoint.of_finrank_coprime
  have hi : Module.finrank F E = Module.finrank F i.fieldRange :=
    (AlgEquiv.ofInjectiveField i).toLinearEquiv.finrank_eq
  have hj : Module.finrank F T = Module.finrank F j.fieldRange :=
    (AlgEquiv.ofInjectiveField j).toLinearEquiv.finrank_eq
  rw [← hi, ← hj, hdeg]
  exact Nat.prime_three.coprime_iff_not_dvd.mpr ht

section LocalStructure

variable (K : Type) [Field K] [Algebra F K] [Module.Finite F K]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

open scoped NNReal in
/-- Give a finite extension its spectral valuation, with its induced
topology. This is the same construction as for the cubic normal closure. -/
theorem exists_local_structure :
    ∃ (_ : ValuativeRel K) (_ : TopologicalSpace K) (_ : IsNonarchimedeanLocalField K),
      ValuativeExtension F K := by
  letI : UniformSpace F := IsTopologicalAddGroup.rightUniformSpace F
  letI : IsUniformAddGroup F := isUniformAddGroup_of_addCommGroup
  letI : Valued F (ValuativeRel.ValueGroupWithZero F) := inferInstance
  letI : (Valued.v : Valuation F (ValuativeRel.ValueGroupWithZero F)).RankOne :=
    { hom' := ValuativeRel.IsRankLeOne.nonempty.some.emb (R := F).comp
        MonoidWithZeroHom.ValueGroup₀.embedding
      strictMono' := ValuativeRel.IsRankLeOne.nonempty.some.strictMono.comp
        MonoidWithZeroHom.ValueGroup₀.embedding_strictMono }
  letI : NontriviallyNormedField F := Valued.toNontriviallyNormedField F _
  letI : NontriviallyNormedField K := spectralNorm.nontriviallyNormedField F K
  letI : NormedAlgebra F K := spectralNorm.normedAlgebra F K
  letI : IsUltrametricDist K := IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm
    (isNonarchimedean_spectralNorm (K := F) (L := K))
  letI : Valued K ℝ≥0 := NormedField.toValued
  letI : ValuativeRel K := ValuativeRel.ofValuation (NormedField.valuation (K := K))
  letI : (NormedField.valuation (K := K)).Compatible := Valuation.Compatible.ofValuation _
  refine ⟨inferInstance, inferInstance, {
    toIsValuativeTopology := ?_
    toLocallyCompactSpace := ?_
    toIsNontrivial := ?_ }, ⟨?_⟩⟩
  · exact IsValuativeTopology.of_mem_nhds_iff_vle (NormedField.valuation (K := K))
      (fun {_ _} => Valued.mem_nhds)
  · exact LocallyCompactSpace.of_finiteDimensional_of_complete F K
  · exact (ValuativeRel.isNontrivial_iff_isNontrivial (NormedField.valuation (K := K))).2
      inferInstance
  · intro x y
    change ‖algebraMap F K x‖₊ ≤ ‖algebraMap F K y‖₊ ↔ x ≤ᵥ y
    rw [← NNReal.coe_le_coe]
    change spectralNorm F K (algebraMap F K x) ≤ spectralNorm F K (algebraMap F K y) ↔ x ≤ᵥ y
    rw [spectralNorm_extends, spectralNorm_extends, Valued.toNormedField.norm_le_iff]
    exact (Valuation.Compatible.vle_iff_le (v := ValuativeRel.valuation F) x y).symm

variable [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [ValuativeExtension F K]

private theorem mem_integer_iff (x : K) :
    x ∈ ringOfIntegers K ↔ IsIntegral (ringOfIntegers F) x := by
  letI := ringOfIntegers_isIntegralClosure F K
  rw [IsIntegralClosure.isIntegral_iff (A := ringOfIntegers K)]
  exact ⟨fun hx => ⟨⟨x, hx⟩, rfl⟩, by rintro ⟨y, rfl⟩; exact y.property⟩

variable [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [ValuativeExtension F E] [Algebra E K] [IsScalarTower F E K]

include F in
/-- The valuation on the compositum extends both intermediate valuations
since their valuation rings are integral closures of the base ring. -/
theorem valuative_of_tower : ValuativeExtension E K := by
  have hm (x : E) : algebraMap E K x ∈ ringOfIntegers K ↔ x ∈ ringOfIntegers E := by
    rw [mem_integer_iff F K, mem_integer_iff F E]
    let j := (IsScalarTower.toAlgHom F E K).restrictScalars (ringOfIntegers F)
    exact isIntegral_algHom_iff j j.injective
  constructor
  intro x y
  by_cases hy : y = 0
  · rw [hy, map_zero, ValuativeRel.vle_zero_iff, ValuativeRel.vle_zero_iff,
      map_eq_zero_iff _ (algebraMap E K).injective]
  have hy' : algebraMap E K y ≠ 0 := (map_ne_zero_iff _ (algebraMap E K).injective).mpr hy
  rw [← ValuativeRel.div_vle_one_iff hy', ← map_div₀, ← ValuativeRel.div_vle_one_iff hy,
    Valuation.Compatible.vle_iff_le (v := ValuativeRel.valuation K),
    Valuation.Compatible.vle_iff_le (v := ValuativeRel.valuation E), map_one, map_one]
  exact hm _

variable [ValuativeExtension E K]

omit [Module.Finite F E] [Module.Finite F K] in
/-- Multiplicativity of ramification indices follows by evaluating the
two order formulas on an element of order one. -/
theorem ramification_tower :
    ramificationIndex F K = ramificationIndex E K * ramificationIndex F E := by
  obtain ⟨x, hx⟩ := exists_ord_eq F 1
  have h := congrArg (ord K) (IsScalarTower.algebraMap_apply F E K x)
  rw [ord_algebraMap, ord_algebraMap, ord_algebraMap, hx, ← WithTop.coe_nsmul,
    ← WithTop.coe_nsmul, ← WithTop.coe_nsmul, WithTop.coe_eq_coe] at h
  simp only [nsmul_eq_mul, mul_one] at h
  exact_mod_cast h

end LocalStructure

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [ValuativeRel T] [TopologicalSpace T] [IsNonarchimedeanLocalField T]
  [ValuativeExtension F E] [ValuativeExtension F T]

include hdeg in
/-- Compute the invariants of any pair of compatible towers of full product degree. -/
theorem indices (hres : residueDegree F E = 1) (ht : ¬ 3 ∣ Module.finrank F T)
    (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra F K] [Algebra E K] [Algebra T K] [ValuativeExtension F K]
    [ValuativeExtension E K] [ValuativeExtension T K] [Module.Finite F K]
    [Module.Finite E K] [Module.Finite T K] [IsScalarTower F E K] [IsScalarTower F T K]
    (hK : Module.finrank F K = Module.finrank F E * Module.finrank F T) :
    Module.finrank T K = 3 ∧ residueDegree T K = 1 ∧
    Module.finrank E K = Module.finrank F T ∧ ramificationIndex E K = ramificationIndex F T := by
  have hTK : Module.finrank T K = 3 := by
    apply Nat.mul_left_cancel (show 0 < Module.finrank F T from Module.finrank_pos)
    rw [Module.finrank_mul_finrank, hK, hdeg, mul_comm]
  have hEK : Module.finrank E K = Module.finrank F T := by
    apply Nat.mul_left_cancel (show 0 < Module.finrank F E from Module.finrank_pos)
    rw [Module.finrank_mul_finrank, hK]
  have hFE : ramificationIndex F E = 3 := by
    rwa [finrank_eq_ramificationIndex_mul_residueDegree, hres, mul_one] at hdeg
  have he := (ramification_tower F E K).symm.trans (ramification_tower F T K)
  rw [hFE] at he
  have hdiv : 3 ∣ ramificationIndex T K * ramificationIndex F T := by
    rw [← he]
    exact Nat.dvd_mul_left _ _
  have hn : ¬3 ∣ ramificationIndex F T := by
    rw [finrank_eq_ramificationIndex_mul_residueDegree] at ht
    exact fun h => ht (dvd_mul_of_dvd_left h _)
  have hr := (Nat.prime_three.dvd_mul.mp hdiv).resolve_right hn
  have hfactor := finrank_eq_ramificationIndex_mul_residueDegree T K
  rw [hTK] at hfactor
  have h3 : ramificationIndex T K = 3 :=
    Nat.dvd_antisymm (hfactor.symm ▸ Nat.dvd_mul_right _ _) hr
  rw [h3] at hfactor he
  rw [mul_comm] at he
  exact ⟨hTK, by omega, hEK, Nat.mul_left_cancel (by decide : 0 < 3) he⟩

include hdeg in
/-- Form the compositum as the tensor product. Both embedded fields
retain their given valuations, and the cubic extension stays totally ramified. -/
theorem exists_compositum (hres : residueDegree F E = 1) (ht : ¬ 3 ∣ Module.finrank F T) :
    ∃ (K : Type) (_ : Field K) (_ : ValuativeRel K) (_ : TopologicalSpace K)
      (_ : IsNonarchimedeanLocalField K) (_ : Algebra F K) (_ : Algebra E K) (_ : Algebra T K)
      (_ : ValuativeExtension F K) (_ : ValuativeExtension E K) (_ : ValuativeExtension T K)
      (_ : Module.Finite F K) (_ : Module.Finite E K) (_ : Module.Finite T K)
      (_ : IsScalarTower F E K) (_ : IsScalarTower F T K),
      Module.finrank T K = 3 ∧ residueDegree T K = 1 ∧
      Module.finrank E K = Module.finrank F T ∧ ramificationIndex E K = ramificationIndex F T := by
  let K := E ⊗[F] T
  letI : Field K := (tensor_isField F E T hdeg ht).toField
  let j : T →ₐ[F] K := Algebra.TensorProduct.includeRight
  letI : Algebra T K := j.toAlgebra
  letI : IsScalarTower F T K := IsScalarTower.of_algebraMap_eq (fun x => (j.commutes x).symm)
  letI : Module.Finite T K := Module.Finite.of_restrictScalars_finite F T K
  have hK : Module.finrank F K = Module.finrank F E * Module.finrank F T :=
    Module.finrank_tensorProduct
  obtain ⟨v, τ, localK, hf⟩ := exists_local_structure F K
  letI : ValuativeExtension E K := valuative_of_tower F E K
  letI : ValuativeExtension T K := valuative_of_tower F T K
  exact ⟨K, inferInstance, v, τ, localK, inferInstance, inferInstance, inferInstance, hf,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, indices F E T hdeg hres ht K hK⟩

end GL3LLC.BoundaryCompositum
