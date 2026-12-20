import GL3LLC.CubicDifferent
import GL3LLC.NonGaloisTraceLattice
import LanglandsFirstMainLemma.Basic.CharacterConductors
import LanglandsFirstMainLemma.FiniteField.CharacterAPI
import Mathlib.RingTheory.Trace.Basic

/-!
# The leading residual trace in a totally ramified cubic extension

The classical identity `Tr(pi^2/f'(pi)) = 1` follows from Mathlib's
explicit trace-dual power basis. The trace-lattice bound then identifies
the residual character coefficient with the actual normalized derivative.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.StationaryLeadingTrace

/-- The cubic monogenic trace identity, specialized directly from
Mathlib's explicit trace-dual power basis. -/
theorem trace_pow_two_div_derivative_of_cubic_generator
    (F E : Type*) [Field F] [Field E] [Algebra F E]
    [Module.Free F E] [Module.Finite F E] [Algebra.IsSeparable F E]
    (x : E) (hgen : Algebra.adjoin F ({x} : Set E) = ⊤)
    (hdeg : Module.finrank F E = 3) :
    Algebra.trace F E
      (x ^ 2 / Polynomial.aeval x (Polynomial.derivative (minpoly F x))) = 1 := by
  classical
  have hint : IsIntegral F x := Algebra.IsIntegral.isIntegral x
  let pb := PowerBasis.ofAdjoinEqTop hint hgen
  have hdim : pb.dim = 3 := pb.finrank.symm.trans hdeg
  have hpdeg : (minpoly F x).natDegree = 3 :=
    CubicDifferent.minpoly_natDegree_eq_three F E x hgen hdeg
  have hdivdeg : (minpolyDiv F x).natDegree = 2 := by
    rw [natDegree_minpolyDiv, hpdeg]
  have hcoeff : (minpolyDiv F x).coeff 2 = 1 := by
    rw [← hdivdeg]
    exact (minpolyDiv_monic hint).coeff_natDegree
  let i : Fin pb.dim := ⟨2, by omega⟩
  have htrace := pb.basis.trace_mul_traceDual i i
  rw [Module.Basis.traceDual_powerBasis_eq, pb.basis_eq_pow] at htrace
  simpa only [pb, PowerBasis.ofAdjoinEqTop_gen, i, hcoeff, ite_true,
    div_eq_mul_inv, mul_one, one_mul] using htrace

section LocalFields

variable (F E : Type*) [Field F] [Field E]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [ValuativeExtension F E] [Module.Free F E] [Module.Finite F E]
  [Algebra.IsSeparable F E]

/-- The actual uniformizer gives the cubic monogenic trace identity. -/
theorem trace_uniformizer_sq_div_derivative
    (hdeg : Module.finrank F E = 3) (hres : residueDegree F E = 1)
    (pi : ringOfIntegers E)
    (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E)) :
    Algebra.trace F E ((pi : E) ^ 2 /
      Polynomial.aeval (pi : E) (Polynomial.derivative (minpoly F (pi : E)))) = 1 := by
  have hgen := algebra_adjoin_uniformizer_eq_top_of_residueDegree_eq_one F E hres pi hpi
  exact trace_pow_two_div_derivative_of_cubic_generator F E (pi : E)
    (CubicDifferent.field_adjoin_eq_top_of_integer_adjoin_eq_top F E pi hgen) hdeg

/-- After multiplying by the last trace-dual basis vector, reduction of
an integral coefficient determines its trace modulo the maximal ideal. -/
theorem trace_dual_generator_mul_sub_lift_mem
    (hdeg : Module.finrank F E = 3)
    (hram : ramificationIndex F E = 3) (hres : residueDegree F E = 1)
    (w : ℕ) (pi : ringOfIntegers E)
    (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
    (hderiv : ord E (Polynomial.aeval (pi : E)
      (Polynomial.derivative (minpoly F (pi : E)))) =
      (((w : ℤ) + 2) : WithTop ℤ))
    (a : ringOfIntegers E) (b : ringOfIntegers F)
    (hab : residueMap E a = extensionResidueMap F E (residueMap F b)) :
    Algebra.trace F E ((a : E) * ((pi : E) ^ 2 /
      Polynomial.aeval (pi : E) (Polynomial.derivative (minpoly F (pi : E))))) -
      (b : F) ∈ lattice F 1 := by
  let y : E := (pi : E) ^ 2 /
    Polynomial.aeval (pi : E) (Polynomial.derivative (minpoly F (pi : E)))
  have hpiOrd : ord E (pi : E) = 1 :=
    (ord_eq_one_iff_isUniformizer E (pi : E)).2 hpi
  have hy : y ∈ lattice E (-(w : ℤ)) := by
    dsimp [y]
    apply (div_mem_lattice_iff E
      (Polynomial.aeval (pi : E) (Polynomial.derivative (minpoly F (pi : E))))
      ((pi : E) ^ 2) ((w : ℤ) + 2) (-(w : ℤ)) hderiv).2
    rw [show (w : ℤ) + 2 + -(w : ℤ) = 2 by omega]
    rw [mem_lattice, ord_pow, hpiOrd]
    norm_num
  have hdiff : (a : E) - algebraMap F E (b : F) ∈ lattice E 1 := by
    apply (residueMap_eq_residueMap_iff E a
      (algebraMap (ringOfIntegers F) (ringOfIntegers E) b)).1
    exact hab.trans (Valuation.HasExtension.algebraMap_residue_eq_residue_algebraMap
      (ValuativeRel.valuation F) (ValuativeRel.valuation E) b)
  have hproduct := mul_mem_lattice E hdiff hy
  have htr := NonGaloisTraceLattice.trace_mem_lattice_floor_of_separable
    F E hres pi hpi ((w : ℤ) + 2) hderiv hproduct
  have hdepth : ((1 : ℤ) + -(w : ℤ) + ((w : ℤ) + 2)) /
      (ramificationIndex F E : ℤ) = 1 := by rw [hram]; omega
  rw [hdepth] at htr
  have htraceY : Algebra.trace F E y = 1 :=
    trace_uniformizer_sq_div_derivative F E hdeg hres pi hpi
  have hid : Algebra.trace F E (((a : E) - algebraMap F E (b : F)) * y) =
      Algebra.trace F E ((a : E) * y) - (b : F) := by
    rw [sub_mul, map_sub, ← Algebra.smul_def, map_smul, htraceY]
    simp
  rwa [hid] at htr

/-- Evaluation with an arbitrary integral coefficient of the last
trace-dual basis vector. Only the base-character normalization is used. -/
theorem character_mul_dual_generator
    (hdeg : Module.finrank F E = 3)
    (hram : ramificationIndex F E = 3) (hres : residueDegree F E = 1)
    (w : ℕ) (pi : ringOfIntegers E)
    (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
    (hderiv : ord E (Polynomial.aeval (pi : E)
      (Polynomial.derivative (minpoly F (pi : E)))) =
      (((w : ℤ) + 2) : WithTop ℤ))
    (psiF : LocalAddCharData F) (hcondF : psiF.conductor = -1)
    (psiE : LocalAddCharData E) (htrace : psiE.character = psiF.character.compTrace)
    (PsiF : FiniteAddChar (ResidueField F))
    (PsiE : FiniteAddChar (ResidueField E))
    (r : ResidueField F ≃+* ResidueField E)
    (hr : ∀ t : ResidueField F, r t = extensionResidueMap F E t)
    (hnormF : ∀ t : ResidueField F,
      (psiF.character (teichmuller F t : F) : ℂ) = PsiF t)
    (hcompat : ∀ t : ResidueField F, PsiE (r t) = PsiF t)
    (a : ringOfIntegers E) :
    (psiE.character ((a : E) * ((pi : E) ^ 2 /
      Polynomial.aeval (pi : E) (Polynomial.derivative (minpoly F (pi : E))))) : ℂ) =
      PsiE (residueMap E a) := by
  let t : ResidueField F := r.symm (residueMap E a)
  let b : ringOfIntegers F := teichmuller F t
  have hab : residueMap E a = extensionResidueMap F E (residueMap F b) := by
    simp only [b, residueMap_teichmuller]
    rw [← hr]
    exact (r.apply_symm_apply _).symm
  have htr := trace_dual_generator_mul_sub_lift_mem F E hdeg hram hres w pi hpi hderiv
    a b hab
  have htriv := psiF.isConductor.trivial _
    (show Algebra.trace F E ((a : E) * ((pi : E) ^ 2 /
      Polynomial.aeval (pi : E) (Polynomial.derivative (minpoly F (pi : E))))) -
      (b : F) ∈ lattice F (-psiF.conductor) by simpa only [hcondF, neg_neg] using htr)
  have hadd := ContinuousAddChar.map_add_eq_mul psiF.character
    (Algebra.trace F E ((a : E) * ((pi : E) ^ 2 /
      Polynomial.aeval (pi : E) (Polynomial.derivative (minpoly F (pi : E))))) -
      (b : F)) (b : F)
  rw [sub_add_cancel, htriv, one_mul] at hadd
  rw [htrace, ContinuousAddChar.compTrace_apply, hadd]
  change (psiF.character (teichmuller F t : F) : ℂ) = _
  rw [hnormF, ← hcompat]
  exact congrArg PsiE (r.apply_symm_apply _)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeExtension F E] [Module.Free F E] [Module.Finite F E]
  [Algebra.IsSeparable F E] in
/-- The derivative divided by its actual valuation power is a unit. -/
theorem normalized_derivative_order
    (w : ℕ) (pi : ringOfIntegers E)
    (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
    (hderiv : ord E (Polynomial.aeval (pi : E)
      (Polynomial.derivative (minpoly F (pi : E)))) =
      (((w : ℤ) + 2) : WithTop ℤ)) :
    ord E (Polynomial.aeval (pi : E) (Polynomial.derivative (minpoly F (pi : E))) /
      (pi : E) ^ (w + 2)) = 0 := by
  rw [ord_div, ord_pow, hderiv, (ord_eq_one_iff_isUniformizer E (pi : E)).2 hpi]
  norm_cast
  simp

/-- The integral unit whose residue is the manuscript's `D0`. -/
noncomputable def normalizedDerivativeIntegral
    (w : ℕ) (pi : ringOfIntegers E)
    (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
    (hderiv : ord E (Polynomial.aeval (pi : E)
      (Polynomial.derivative (minpoly F (pi : E)))) =
      (((w : ℤ) + 2) : WithTop ℤ)) : ringOfIntegers E :=
  ⟨Polynomial.aeval (pi : E) (Polynomial.derivative (minpoly F (pi : E))) /
      (pi : E) ^ (w + 2), (mem_lattice_zero_iff E).1 (by
    rw [mem_lattice, normalized_derivative_order F E w pi hpi hderiv]
    simp)⟩

/-- The actual residue of `f'(pi)/pi^(w+2)`. -/
noncomputable def leadingDerivativeResidue
    (w : ℕ) (pi : ringOfIntegers E)
    (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
    (hderiv : ord E (Polynomial.aeval (pi : E)
      (Polynomial.derivative (minpoly F (pi : E)))) =
      (((w : ℤ) + 2) : WithTop ℤ)) : ResidueField E :=
  residueMap E (normalizedDerivativeIntegral F E w pi hpi hderiv)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeExtension F E] [Module.Free F E] [Module.Finite F E]
  [Algebra.IsSeparable F E] in
theorem leadingDerivativeResidue_ne_zero
    (w : ℕ) (pi : ringOfIntegers E)
    (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
    (hderiv : ord E (Polynomial.aeval (pi : E)
      (Polynomial.derivative (minpoly F (pi : E)))) =
      (((w : ℤ) + 2) : WithTop ℤ)) :
    leadingDerivativeResidue F E w pi hpi hderiv ≠ 0 := by
  intro hz
  have hmem := (residueMap_eq_zero_iff E _).1 hz
  change Polynomial.aeval (pi : E) (Polynomial.derivative (minpoly F (pi : E))) /
      (pi : E) ^ (w + 2) ∈ lattice E 1 at hmem
  rw [mem_lattice, normalized_derivative_order F E w pi hpi hderiv] at hmem
  norm_cast at hmem

/-- The leading residual trace identity with the actual derivative residue,
not an independently supplied residual-character coefficient. -/
theorem character_teichmuller_uniformizer_neg_w
    (hdeg : Module.finrank F E = 3)
    (hram : ramificationIndex F E = 3) (hres : residueDegree F E = 1)
    (w : ℕ) (pi : ringOfIntegers E)
    (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
    (hderiv : ord E (Polynomial.aeval (pi : E)
      (Polynomial.derivative (minpoly F (pi : E)))) =
      (((w : ℤ) + 2) : WithTop ℤ))
    (psiF : LocalAddCharData F) (hcondF : psiF.conductor = -1)
    (psiE : LocalAddCharData E) (htrace : psiE.character = psiF.character.compTrace)
    (PsiF : FiniteAddChar (ResidueField F))
    (PsiE : FiniteAddChar (ResidueField E))
    (r : ResidueField F ≃+* ResidueField E)
    (hr : ∀ t : ResidueField F, r t = extensionResidueMap F E t)
    (hnormF : ∀ t : ResidueField F,
      (psiF.character (teichmuller F t : F) : ℂ) = PsiF t)
    (hcompat : ∀ t : ResidueField F, PsiE (r t) = PsiF t)
    (z : ResidueField E) :
    (psiE.character ((teichmuller E z : E) * (pi : E) ^ (-(w : ℤ))) : ℂ) =
      PsiE (leadingDerivativeResidue F E w pi hpi hderiv * z) := by
  let a : ringOfIntegers E :=
    teichmuller E z * normalizedDerivativeIntegral F E w pi hpi hderiv
  have hdelta0 : Polynomial.aeval (pi : E)
      (Polynomial.derivative (minpoly F (pi : E))) ≠ 0 :=
    (ord_ne_top_iff E).1 (by rw [hderiv]; simp)
  have hprod : (a : E) * ((pi : E) ^ 2 /
      Polynomial.aeval (pi : E) (Polynomial.derivative (minpoly F (pi : E)))) =
      (teichmuller E z : E) * (pi : E) ^ (-(w : ℤ)) := by
    dsimp [a, normalizedDerivativeIntegral]
    rw [zpow_neg, zpow_natCast, pow_add]
    field_simp [hdelta0, hpi.ne_zero]
  have h := character_mul_dual_generator F E hdeg hram hres w pi hpi hderiv
    psiF hcondF psiE htrace PsiF PsiE r hr hnormF hcompat a
  rw [hprod] at h
  simpa only [a, map_mul, residueMap_teichmuller, leadingDerivativeResidue, mul_comm] using h

end LocalFields

end GL3LLC.StationaryLeadingTrace
