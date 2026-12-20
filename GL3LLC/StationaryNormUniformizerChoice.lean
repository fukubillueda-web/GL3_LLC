import GL3LLC.CubicDifferent

open LanglandsFirstMainLemma

namespace GL3LLC.StationaryNormUniformizerChoice

/-! The cubic different calculation supplies the actual base uniformizer
and its relative error against the cube of the extension uniformizer. -/

variable (F E : Type*) [Field F] [Field E]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [ValuativeExtension F E]
  [Module.Finite F E] [Module.Free F E] [Algebra.IsSeparable F E]

/-- The existing cubic different theorem, expressed using the wild
different parameter `w` and actual valuation-lattice membership. -/
theorem norm_uniformizer_relative_error_mem_lattice
    (hdegree : Module.finrank F E = 3)
    (hres : residueDegree F E = 1)
    (hchar : residueCharacteristic F = 3)
    (h3ne : (3 : F) ≠ 0)
    (pi : ringOfIntegers E)
    (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
    (w : ℤ)
    (hderiv : ord E
      (Polynomial.aeval (pi : E)
        (Polynomial.derivative (minpoly F (pi : E)))) =
      ((w + 2 : ℤ) : WithTop ℤ)) :
    algebraMap F E (Algebra.norm F (pi : E)) / (pi : E) ^ 3 - 1 ∈
      lattice E w := by
  obtain ⟨_, d, _, hd, _, _, hbound⟩ :=
    CubicDifferent.cubic_different_norm_depth
      F E hdegree hres hchar h3ne pi hpi
  have hdw : d = w + 2 := by
    apply WithTop.coe_injective
    exact hd.symm.trans hderiv
  rw [hdw] at hbound
  rw [mem_lattice]
  simpa only [add_sub_cancel_right] using hbound

/-- Choose the actual norm of `pi` as a base-field uniformizer. The chosen
element is integral, has order one, and differs relatively from `pi^3`
only at depth `w`. -/
theorem exists_norm_uniformizer_with_depth
    (hdegree : Module.finrank F E = 3)
    (hres : residueDegree F E = 1)
    (hchar : residueCharacteristic F = 3)
    (h3ne : (3 : F) ≠ 0)
    (pi : ringOfIntegers E)
    (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
    (w : ℤ)
    (hderiv : ord E
      (Polynomial.aeval (pi : E)
        (Polynomial.derivative (minpoly F (pi : E)))) =
      ((w + 2 : ℤ) : WithTop ℤ)) :
    ∃ rho : ringOfIntegers F,
      (rho : F) = Algebra.norm F (pi : E) ∧
      (ValuativeRel.valuation F).IsUniformizer (rho : F) ∧
      algebraMap F E (rho : F) / (pi : E) ^ 3 - 1 ∈ lattice E w := by
  have hnorm : ord F (Algebra.norm F (pi : E)) = (1 : WithTop ℤ) := by
    rw [ord_norm, hres, one_nsmul, ord_uniformizer E hpi]
  let rho : ringOfIntegers F :=
    ⟨Algebra.norm F (pi : E), (mem_lattice_zero_iff F).1 (by
      rw [mem_lattice, hnorm]
      norm_num)⟩
  have hrho : (ValuativeRel.valuation F).IsUniformizer (rho : F) := by
    apply (ord_eq_one_iff_isUniformizer F (rho : F)).1
    exact hnorm
  refine ⟨rho, rfl, hrho, ?_⟩
  exact norm_uniformizer_relative_error_mem_lattice
    F E hdegree hres hchar h3ne pi hpi w hderiv

end GL3LLC.StationaryNormUniformizerChoice
