import GL3LLC.FourierComponentMaps
import GL3LLC.BoundaryCompositum

/-!
# Geometric disks for the local Fourier component

Conjugation preserves the radius of a closed disk. Two conjugate disks
therefore agree whenever they meet. The scale comparison takes place
inside a finite normal extension of the local field.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.Fourier.Component

noncomputable section

variable (F : Type) [Field F] [ValuativeRel F]

/-- The geometric closed disk with centre `c` and scale `r`. -/
def disk (c r : AlgebraicClosure F) : Set (AlgebraicClosure F) :=
  {x | IsIntegral (ringOfIntegers F) ((x - c) / r)}

theorem disk_conjugate (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)
    (c r : AlgebraicClosure F) : σ '' disk F c r = disk F (σ c) (σ r) := by
  ext x
  obtain ⟨x, rfl⟩ := σ.surjective x
  simp only [Set.mem_image, σ.injective.eq_iff, exists_eq_right]
  change IsIntegral (ringOfIntegers F) ((x - c) / r) ↔
    IsIntegral (ringOfIntegers F) ((σ x - σ c) / σ r)
  rw [← map_sub, ← map_div₀]
  let j := σ.toAlgHom.restrictScalars (ringOfIntegers F)
  exact (isIntegral_algHom_iff j j.injective).symm

private theorem disk_subset_of_common_point {x c r d s : AlgebraicClosure F}
    (hr : r ≠ 0) (hs : s ≠ 0) (hrs : IsIntegral (ringOfIntegers F) (r / s))
    (hx : x ∈ disk F c r) (hx' : x ∈ disk F d s) : disk F c r ⊆ disk F d s := by
  intro y hy
  change IsIntegral (ringOfIntegers F) ((x - c) / r) at hx
  change IsIntegral (ringOfIntegers F) ((y - c) / r) at hy
  change IsIntegral (ringOfIntegers F) ((y - d) / s)
  rw [show (y - d) / s = ((y - c) / r - (x - c) / r) * (r / s) + (x - d) / s by
    field_simp
    ring]
  exact ((hy.sub hx).mul hrs).add hx'

variable [TopologicalSpace F] [IsNonarchimedeanLocalField F]

private theorem integral_conjugate_div_aux (K : Type) [Field K] [Algebra F K]
    [Module.Finite F K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [ValuativeExtension F K]
    (g : K ≃ₐ[F] K) (z : K) (hz : z ≠ 0) :
    IsIntegral (ringOfIntegers F) (g z / z) := by
  letI := ringOfIntegers_isIntegralClosure F K
  rw [IsIntegralClosure.isIntegral_iff (A := ringOfIntegers K)]
  refine ⟨⟨g z / z, (ord_nonneg_iff_mem_integer K _).mp ?_⟩, rfl⟩
  obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp ((ord_ne_top_iff K).mpr hz)
  rw [ord_div, ord_galoisConjugate F K, ← hm]
  simp

/-- Any geometric scale and its conjugate have the same absolute value.
The comparison can be made inside a finite normal extension, even when
the scale is inseparable over the base field. -/
theorem integral_conjugate_div (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)
    (r : AlgebraicClosure F) (hr : r ≠ 0) :
    IsIntegral (ringOfIntegers F) (σ r / r) := by
  let E := IntermediateField.adjoin F ({r} : Set (AlgebraicClosure F))
  letI : Module.Finite F E := IntermediateField.finiteDimensional_adjoin
    (fun x _ => Algebra.IsIntegral.isIntegral x)
  let K := IntermediateField.normalClosure F E (AlgebraicClosure F)
  obtain ⟨v, τ, hK, hv⟩ := BoundaryCompositum.exists_local_structure F K
  let z : K := ⟨r, E.le_normalClosure (IntermediateField.mem_adjoin_simple_self F r)⟩
  have hz : z ≠ 0 := fun h => hr (congrArg K.val h)
  have hint := integral_conjugate_div_aux F K (σ.restrictNormal K) z hz
  have he := IsIntegral.map K.val hint
  rw [map_div₀] at he
  change IsIntegral (ringOfIntegers F)
    (algebraMap K (AlgebraicClosure F) (σ.restrictNormal K z) / r) at he
  rw [σ.restrictNormal_commutes] at he
  exact he

/-- A conjugate of a closed disk either coincides with it or misses it. -/
theorem disk_dichotomy (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)
    (c r : AlgebraicClosure F) (hr : r ≠ 0) :
    σ '' disk F c r = disk F c r ∨ Disjoint (σ '' disk F c r) (disk F c r) := by
  rw [disk_conjugate]
  by_cases h : Disjoint (disk F (σ c) (σ r)) (disk F c r)
  · exact Or.inr h
  obtain ⟨x, hx, hx'⟩ := Set.not_disjoint_iff.mp h
  have hs : σ r ≠ 0 := (map_ne_zero_iff σ σ.injective).mpr hr
  have hi := integral_conjugate_div F σ.symm (σ r) hs
  rw [σ.symm_apply_apply] at hi
  exact Or.inl (Set.Subset.antisymm
    (disk_subset_of_common_point F hs hr (integral_conjugate_div F σ r hr) hx hx')
    (disk_subset_of_common_point F hr hs hi hx' hx))

end

end GL3LLC.Fourier.Component
