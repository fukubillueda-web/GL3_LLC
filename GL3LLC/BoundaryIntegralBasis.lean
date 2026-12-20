import GL3LLC.CubicDifferent
import LanglandsFirstMainLemma.LocalField.MonogenicUniformizer
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.Discriminant
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.Tactic

/-!
# The explicit scaled powers in the minimal cubic case

The manuscript's Lemma `lem:minimal-cubic-derivative` asserts that the three
scaled powers form an integral basis, but its proof gives no bibliographic
citation for that assertion.  This file proves that basis by residue-shell
generation and Nakayama assembly, together with the valuation and
discriminant bookkeeping around it.  The remaining manuscript-facing
packaging is an ordinary proposition, not an axiom.
-/

namespace GL3LLC.BoundaryIntegralBasis

open LanglandsFirstMainLemma
open Polynomial

theorem order_product_uniformizer_powers_local
    (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (piF : F) (hpiF : (ValuativeRel.valuation F).IsUniformizer piF)
    (m a b : ℕ) (hab : a + b = m + 1) :
    ord F (1 * piF ^ a * piF ^ b) =
      (((m + 1 : ℕ) : ℤ) : WithTop ℤ) := by
  rw [ord_mul, ord_mul, ord_one, ord_pow, ord_pow, ord_uniformizer F hpiF]
  simp only [nsmul_one, zero_add]
  rw [← Nat.cast_add, hab]
  norm_cast

theorem discr_scaled_power_basis_local
    (F E : Type*) [Field F] [Field E]
    [Algebra F E] [Module.Finite F E]
    (pb : PowerBasis F E) (u : Fin pb.dim → F) :
    Algebra.discr F
        (fun i => algebraMap F E (u i) * pb.basis i) =
      (∏ i, u i) ^ 2 * Algebra.discr F pb.basis := by
  let P : Matrix (Fin pb.dim) (Fin pb.dim) F := Matrix.diagonal u
  have h := Algebra.discr_of_matrix_vecMul
    (A := F) (B := E) (b := (pb.basis : Fin pb.dim → E)) P
  have hvec :
      Matrix.vecMul (pb.basis : Fin pb.dim → E)
          (P.map (algebraMap F E)) =
        (fun i => algebraMap F E (u i) * pb.basis i) := by
    classical
    funext i
    simp [P, Matrix.vecMul, dotProduct, Matrix.diagonal]
    rw [Finset.sum_eq_single i]
    · simp [mul_comm]
    · intro j hj hji
      simp [hji]
    · simp
  rw [hvec] at h
  rw [h]
  simp [P, Matrix.det_diagonal]

theorem power_basis_discriminant_order_local
    (F E : Type*) [Field F] [Field E]
    [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E]
    [Algebra F E] [ValuativeExtension F E]
    [Module.Finite F E] [Algebra.IsSeparable F E]
    (hres : residueDegree F E = 1)
    (pb : PowerBasis F E) (hdim : pb.dim = 3) :
    ord F (Algebra.discr F pb.basis) =
      ord E (aeval pb.gen (derivative (minpoly F pb.gen))) := by
  have hdisc := Algebra.discr_powerBasis_eq_norm F pb
  have hdim' : Module.finrank F E = 3 := by
    calc
      Module.finrank F E = pb.dim := PowerBasis.finrank pb
      _ = 3 := hdim
  rw [hdim'] at hdisc
  have hnorm := ord_norm F E
    (aeval pb.gen (derivative (minpoly F pb.gen)))
  rw [hres, one_nsmul] at hnorm
  rw [hdisc, ord_mul, ord_pow, hnorm]
  simp

/-- The natural-number versions of `ceil (m/3)` and `ceil (2m/3)`. -/
def ceilThird (m : ℕ) : ℕ := (m + 2) / 3

def ceilTwoThird (m : ℕ) : ℕ := (2 * m + 2) / 3

theorem ceilThird_add_ceilTwoThird
    (m : ℕ) (hm : ¬ 3 ∣ m) :
    ceilThird m + ceilTwoThird m = m + 1 := by
  unfold ceilThird ceilTwoThird
  have hm0 : m % 3 ≠ 0 := by
    intro hz
    apply hm
    exact Nat.dvd_iff_mod_eq_zero.mpr hz
  have hm' : m % 3 = 1 ∨ m % 3 = 2 := by omega
  rcases hm' with h1 | h2 <;> omega

theorem ceilThird_lower_bound (m : ℕ) : m ≤ 3 * ceilThird m := by
  unfold ceilThird
  omega

theorem ceilTwoThird_lower_bound (m : ℕ) : 2 * m ≤ 3 * ceilTwoThird m := by
  unfold ceilTwoThird
  omega

/- The valuation ring is the integral closure of the base valuation ring. -/
theorem isIntegral_of_nonneg_order
    (F E : Type*) [Field F] [Field E]
    [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E]
    [Algebra F E] [ValuativeExtension F E]
    [Module.Finite F E]
    (x : E) (hx : 0 ≤ ord E x) :
    IsIntegral (ringOfIntegers F) x := by
  letI : IsIntegralClosure (ringOfIntegers E)
      (ringOfIntegers F) E :=
    ringOfIntegers_isIntegralClosure F E
  apply (IsIntegralClosure.isIntegral_iff (A := ringOfIntegers E)).2
  refine ⟨⟨x, ?_⟩, rfl⟩
  exact (ord_nonneg_iff_mem_integer E x).1 hx

/- The three explicit scaled powers are integral; this is independent of the
classical assertion that they generate the whole valuation ring. -/
theorem scaled_power_elements_integral
    (F E : Type*) [Field F] [Field E]
    [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E]
    [Algebra F E] [ValuativeExtension F E] [Module.Finite F E]
    (piF : F) (hpiF : (ValuativeRel.valuation F).IsUniformizer piF)
    (hram : ramificationIndex F E = 3)
    (gamma : E) (m : ℕ)
    (hgamma : ord E gamma = ((-(m : ℤ) : ℤ) : WithTop ℤ)) :
    IsIntegral (ringOfIntegers F) (1 : E) ∧
      IsIntegral (ringOfIntegers F)
        (algebraMap F E (piF ^ ceilThird m) * gamma) ∧
      IsIntegral (ringOfIntegers F)
        (algebraMap F E (piF ^ ceilTwoThird m) * gamma ^ 2) := by
  have hpi : ord F piF = (1 : WithTop ℤ) := ord_uniformizer F hpiF
  have hmap : ord E (algebraMap F E piF) = (3 : WithTop ℤ) := by
    rw [ord_algebraMap, hram, hpi]
    simp
  have h1 : 0 ≤
      ord E (algebraMap F E (piF ^ ceilThird m) * gamma) := by
    simp only [map_pow]
    rw [ord_mul, ord_pow, ord_algebraMap, hram, hpi, hgamma]
    have hm : m ≤ 3 * ceilThird m := ceilThird_lower_bound m
    norm_num [nsmul_eq_mul, add_assoc, add_comm, add_left_comm]
    have hz : 0 ≤ -(m : ℤ) + ceilThird m • (3 : ℤ) := by
      simpa [Int.nsmul_eq_mul, mul_comm] using
        (show (0 : ℤ) ≤ 3 * (ceilThird m : ℤ) - m by omega)
    change (0 : WithTop ℤ) ≤ -((m : ℤ) : WithTop ℤ) +
      ceilThird m • ((3 : ℤ) : WithTop ℤ)
    rw [← WithTop.LinearOrderedAddCommGroup.coe_neg,
      ← WithTop.coe_nsmul, ← WithTop.coe_add]
    exact_mod_cast hz
  have h2 : 0 ≤
      ord E (algebraMap F E (piF ^ ceilTwoThird m) * gamma ^ 2) := by
    simp only [map_pow]
    rw [ord_mul, ord_pow, ord_algebraMap, hram, hpi, ord_pow, hgamma]
    have hm : 2 * m ≤ 3 * ceilTwoThird m := ceilTwoThird_lower_bound m
    norm_num [nsmul_eq_mul, add_assoc, add_comm, add_left_comm]
    have hz : 0 ≤ -(2 • (m : ℤ)) + ceilTwoThird m • (3 : ℤ) := by
      simpa [Int.nsmul_eq_mul, mul_comm] using
        (show (0 : ℤ) ≤ 3 * (ceilTwoThird m : ℤ) - 2 * m by omega)
    change (0 : WithTop ℤ) ≤ -(2 • ((m : ℤ) : WithTop ℤ)) +
      ceilTwoThird m • ((3 : ℤ) : WithTop ℤ)
    rw [← WithTop.coe_nsmul, ← WithTop.LinearOrderedAddCommGroup.coe_neg,
      ← WithTop.coe_nsmul, ← WithTop.coe_add]
    exact_mod_cast hz
  refine ⟨isIntegral_of_nonneg_order F E 1 (by simp),
    isIntegral_of_nonneg_order F E _ h1, ?_⟩
  exact isIntegral_of_nonneg_order F E _ h2

/-! The explicit scaled powers are also linearly independent over the base
valuation ring.  This is the independence half of the manuscript's integral
basis assertion; generation of the full valuation ring remains separate. -/
theorem scaled_power_elements_linearIndependent
    (F E : Type*) [Field F] [Field E]
    [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E]
    [Algebra F E] [ValuativeExtension F E] [Module.Finite F E]
    (pb : PowerBasis F E) (u : Fin pb.dim → F)
    (hu : ∀ i, u i ≠ 0) :
    LinearIndependent (ringOfIntegers F)
      (fun i => algebraMap F E (u i) * pb.basis i) := by
  let w : Fin pb.dim → Fˣ := fun i => Units.mk0 (u i) (hu i)
  have hF : LinearIndependent F
      (fun i => algebraMap F E (u i) * pb.basis i) := by
    have hw : LinearIndependent F (fun i => (w i : F) • pb.basis i) :=
      pb.basis.linearIndependent.units_smul w
    simpa [w, Algebra.smul_def] using hw
  exact hF.restrict_scalars' (ringOfIntegers F)

/-! The generation half of the integral-basis argument reduces to a concrete
finite-residue calculation.  This is the Nakayama step used below: it is
proved here, while the manuscript-specific verification of the displayed
scaled powers modulo the maximal ideal remains a separate obligation. -/
theorem span_eq_top_of_mod_maximal_generation
    {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    [IsLocalRing A] [Module.Finite A M]
    (N : Submodule A M)
    (hmod : (⊤ : Submodule A M) ≤
      N ⊔ IsLocalRing.maximalIdeal A • (⊤ : Submodule A M)) :
    N = ⊤ := by
  apply top_unique
  exact Submodule.le_of_le_smul_of_le_jacobson_bot
    (N := N) (N' := (⊤ : Submodule A M))
    Module.Finite.fg_top
    (IsLocalRing.maximalIdeal_le_jacobson ⊥)
    hmod

theorem exists_module_basis_of_mod_maximal_generation
    {A M ι : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    [IsLocalRing A] [Module.Finite A M] [Fintype ι]
    (v : ι → M) (hlin : LinearIndependent A v)
    (hmod : (⊤ : Submodule A M) ≤
      Submodule.span A (Set.range v) ⊔
        IsLocalRing.maximalIdeal A • (⊤ : Submodule A M)) :
    ∃ b : Module.Basis ι A M, ∀ i, b i = v i := by
  let hs : (⊤ : Submodule A M) ≤ Submodule.span A (Set.range v) :=
    (span_eq_top_of_mod_maximal_generation
      (Submodule.span A (Set.range v)) hmod).ge
  let b : Module.Basis ι A M := Module.Basis.mk hlin hs
  refine ⟨b, ?_⟩
  intro i
  simpa [b] using (Module.Basis.mk_apply hlin hs i)

/-! The preceding generic Nakayama lemma can now be fed the actual scaled
    power family.  This is the precise assembly point for the boundary
    integral-basis argument: all linear independence is proved here, while
    the manuscript-specific residue calculation is retained as the explicit
    `hmod` hypothesis. -/
theorem exists_scaled_power_basis_of_mod_maximal_generation
    (F E : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E]
    [Algebra F E] [ValuativeExtension F E] [Module.Finite F E]
    [Module.Finite (ringOfIntegers F) (ringOfIntegers E)]
    [Module.IsTorsionFree (ringOfIntegers F) E]
    (pb : PowerBasis F E) (u : Fin pb.dim → F)
    (hu : ∀ i, u i ≠ 0)
    (hintegral : ∀ i,
      (algebraMap F E (u i) * pb.basis i : E) ∈ ringOfIntegers E)
    (hmod : (⊤ : Submodule (ringOfIntegers F) (ringOfIntegers E)) ≤
      Submodule.span (ringOfIntegers F)
          (Set.range (fun i =>
            (⟨algebraMap F E (u i) * pb.basis i, hintegral i⟩ :
              ringOfIntegers E) :
              Fin pb.dim → ringOfIntegers E)) ⊔
        IsLocalRing.maximalIdeal (ringOfIntegers F) •
          (⊤ : Submodule (ringOfIntegers F) (ringOfIntegers E))) :
    ∃ b : Module.Basis (Fin pb.dim) (ringOfIntegers F)
        (ringOfIntegers E),
      ∀ i, b i =
        (algebraMap F E (u i) * pb.basis i : E) := by
  let v : Fin pb.dim → ringOfIntegers E := fun i =>
    ⟨algebraMap F E (u i) * pb.basis i, hintegral i⟩
  have hmod' : (⊤ : Submodule (ringOfIntegers F) (ringOfIntegers E)) ≤
      Submodule.span (ringOfIntegers F) (Set.range v) ⊔
        IsLocalRing.maximalIdeal (ringOfIntegers F) •
          (⊤ : Submodule (ringOfIntegers F) (ringOfIntegers E)) := by
    simpa [v] using hmod
  let f : ringOfIntegers E →ₗ[ringOfIntegers F] E :=
    { toFun := fun z => z.1
      map_add' := by intro x y; rfl
      map_smul' := by
        intro a z
        rfl }
  have hlinE : LinearIndependent (ringOfIntegers F)
      (fun i => algebraMap F E (u i) * pb.basis i) :=
    scaled_power_elements_linearIndependent F E pb u hu
  have hlin : LinearIndependent (ringOfIntegers F) v := by
    apply LinearIndependent.of_comp f
    simpa [v, f, Function.comp_def] using hlinE
  obtain ⟨b, hb⟩ := exists_module_basis_of_mod_maximal_generation v hlin hmod'
  refine ⟨b, ?_⟩
  intro i
  have hi := congrArg Subtype.val (hb i)
  simpa [v] using hi

/- The manuscript-facing packaging of the scaled-power basis.  The existence
 of the displayed basis is proved by `exists_scaled_power_basis_mod_three`
 below; this proposition retains only the displayed discriminant-order datum
 needed by the derivative calculation.  It is deliberately an ordinary
 proposition rather than an axiom. -/
def ClassicalScaledIntegralBasisInput
    (F E : Type*) [Field F] [Field E]
    [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E]
    [Algebra F E] [ValuativeExtension F E]
    (piF : F) (gamma : E) (m : ℕ) (d : ℤ) : Prop :=
  ∃ b : Module.Basis (Fin 3) (ringOfIntegers F) (ringOfIntegers E),
    (b 0 : E) = 1 ∧
    (b 1 : E) = algebraMap F E (piF ^ ceilThird m) * gamma ∧
    (b 2 : E) = algebraMap F E (piF ^ ceilTwoThird m) * gamma ^ 2 ∧
    ord F (Algebra.discr F (fun i => (b i : E))) = (d : WithTop ℤ)

/- The determinant arithmetic used by the manuscript: the two nontrivial
 scalings have total exponent `m+1`, hence their discriminant contribution is
 `2(m+1)`. -/
theorem scaled_determinant_order
    (F E : Type*) [Field F] [Field E]
    [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    [ValuativeRel E] [TopologicalSpace E]
    [Algebra F E] [ValuativeExtension F E]
    (piF : F) (hpiF : (ValuativeRel.valuation F).IsUniformizer piF)
    (m : ℕ) (hm : ¬ 3 ∣ m) :
    ord F
        (1 * piF ^ ceilThird m * piF ^ ceilTwoThird m) =
      (((m + 1 : ℕ) : ℤ) : WithTop ℤ) := by
  apply order_product_uniformizer_powers_local F piF hpiF
  exact ceilThird_add_ceilTwoThird m hm

theorem minimal_cubic_derivative_formula_local
    (F E : Type*) [Field F] [Field E]
    [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E]
    [Algebra F E] [ValuativeExtension F E]
    [Module.Finite F E] [Algebra.IsSeparable F E]
    (hres : residueDegree F E = 1)
    (pb : PowerBasis F E) (hdim : pb.dim = 3)
    (m : ℕ) (u : Fin pb.dim → F)
    (d : ℤ)
    (hdet : ord F (∏ i, u i) = (((m + 1 : ℕ) : ℤ) : WithTop ℤ))
    (hdisc : ord F
        (Algebra.discr F
          (fun i => algebraMap F E (u i) * pb.basis i)) =
        (d : WithTop ℤ))
    (q : ℤ)
    (hderiv : ord E (aeval pb.gen (derivative (minpoly F pb.gen))) =
      (q : WithTop ℤ)) :
    d - 2 = q + 2 * (m : ℤ) := by
  have hscaled := discr_scaled_power_basis_local F E pb u
  have hpower := power_basis_discriminant_order_local F E hres pb hdim
  have horder :
      (d : WithTop ℤ) =
        (((2 * (m + 1 : ℕ) : ℕ) : ℤ) : WithTop ℤ) +
          ord E (aeval pb.gen (derivative (minpoly F pb.gen))) := by
    rw [← hdisc, hscaled, ord_mul, ord_pow, hdet, hpower]
    norm_num [two_nsmul, two_mul, add_assoc, add_comm, add_left_comm]
  rw [hderiv] at horder
  have horderZ : d = 2 * (m + 1 : ℤ) + q := by
    exact_mod_cast horder
  omega

/- This is the exact derivative identity obtained once the manuscript-new
 integral-basis statement is supplied.  No external theorem is being claimed
 here: all order/discriminant bookkeeping is delegated to the proved theorem
 in `BoundaryCubic.lean`. -/
theorem minimal_cubic_derivative_formula_of_classical_input
    (F E : Type*) [Field F] [Field E]
    [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E]
    [Algebra F E] [ValuativeExtension F E]
    [Module.Finite F E] [Algebra.IsSeparable F E]
    (hres : residueDegree F E = 1)
    (pb : PowerBasis F E) (hdim : pb.dim = 3)
    (piF : F) (hpiF : (ValuativeRel.valuation F).IsUniformizer piF)
    (m : ℕ) (hm : ¬ 3 ∣ m)
    (u : Fin pb.dim → F)
    (hu0 : u ⟨0, by omega⟩ = 1)
    (hu1 : u ⟨1, by omega⟩ = piF ^ ceilThird m)
    (hu2 : u ⟨2, by omega⟩ = piF ^ ceilTwoThird m)
    (d q : ℤ)
    (hdisc : ord F
        (Algebra.discr F
          (fun i => algebraMap F E (u i) * pb.basis i)) =
        (d : WithTop ℤ))
    (hderiv : ord E (aeval pb.gen (derivative (minpoly F pb.gen))) =
      (q : WithTop ℤ)) :
    d - 2 = q + 2 * (m : ℤ) := by
  have hdet : ord F (∏ i, u i) =
      (((m + 1 : ℕ) : ℤ) : WithTop ℤ) := by
    have hprod : ∏ i, u i =
        1 * piF ^ ceilThird m * piF ^ ceilTwoThird m := by
      have hp := Fintype.prod_equiv (finCongr hdim) u
        (fun j : Fin 3 => u ((finCongr hdim).symm j)) (by
          intro i
          simp)
      have hi0 : (finCongr hdim).symm (0 : Fin 3) = ⟨0, by omega⟩ := by
        apply Fin.ext
        rfl
      have hi1 : (finCongr hdim).symm (1 : Fin 3) = ⟨1, by omega⟩ := by
        apply Fin.ext
        rfl
      have hi2 : (finCongr hdim).symm (2 : Fin 3) = ⟨2, by omega⟩ := by
        apply Fin.ext
        rfl
      have h0' : u ((finCongr hdim).symm (0 : Fin 3)) = 1 := by
        rw [hi0]
        exact hu0
      have h1' : u ((finCongr hdim).symm (1 : Fin 3)) =
          piF ^ ceilThird m := by
        rw [hi1]
        exact hu1
      have h2' : u ((finCongr hdim).symm (2 : Fin 3)) =
          piF ^ ceilTwoThird m := by
        rw [hi2]
        exact hu2
      rw [hp]
      simp only [Fin.prod_univ_succ, Fin.prod_univ_zero]
      simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
      simp only [mul_one]
      change u ((finCongr hdim).symm (0 : Fin 3)) *
        (u ((finCongr hdim).symm (1 : Fin 3)) *
          u ((finCongr hdim).symm (2 : Fin 3))) =
        1 * piF ^ ceilThird m * piF ^ ceilTwoThird m
      rw [h0', h1', h2']
      ring
    rw [hprod]
    exact scaled_determinant_order F E piF hpiF m hm
  exact minimal_cubic_derivative_formula_local
    F E hres pb hdim m u d hdet hdisc q hderiv

/-! A residue-degree-one shell lift.  This is the elementary digit step used
    in the boundary integral-basis generation argument. -/
theorem lift_digit_mul_sub_mem_lattice_succ
    (F E : Type*) [Field F] [Field E]
    [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E]
    [Algebra F E] [ValuativeExtension F E] [Module.Finite F E]
    (hres : residueDegree F E = 1)
    (r : ℤ) (x b : E)
    (hx : x ∈ lattice E r) (hb : ord E b = (r : WithTop ℤ)) :
    ∃ a : ringOfIntegers F,
      x - algebraMap F E (a : F) * b ∈ lattice E (r + 1) := by
  have hb0 : b ≠ 0 := (ord_ne_top_iff E).1 (by rw [hb]; simp)
  have hq : x / b ∈ lattice E 0 := by
    apply (div_mem_lattice_iff E b x r 0 hb).2
    simpa using hx
  let qO : ringOfIntegers E :=
    ⟨x / b, (mem_lattice_zero_iff E).1 hq⟩
  obtain ⟨a, ha⟩ :=
    exists_ringOfIntegers_sub_mem_maximalIdeal_of_residueDegree_eq_one
      F E hres qO
  refine ⟨a, ?_⟩
  let qdiffO : ringOfIntegers E :=
    qO - algebraMap (ringOfIntegers F) (ringOfIntegers E) a
  have hqdiffO : qdiffO ∈ IsLocalRing.maximalIdeal (ringOfIntegers E) := by
    exact ha
  have hqa : (qdiffO : E) ∈ lattice E 1 :=
    (mem_lattice_one_iff_mem_maximalIdeal E qdiffO).2 hqdiffO
  have hbmem : b ∈ lattice E r := by
    rw [mem_lattice, hb]
  have hmul := mul_mem_lattice E hqa hbmem
  have hident : ((x / b) - algebraMap F E (a : F)) * b =
      x - algebraMap F E (a : F) * b := by
    field_simp [hb0]
  have hident' : (qdiffO : E) * b =
      x - algebraMap F E (a : F) * b := by
    simpa [qdiffO, qO] using hident
  rw [hident'] at hmul
  simpa [add_comm, add_left_comm, add_assoc] using hmul

/-! Three successive residue shells generate modulo the base maximal ideal.
    The only remaining input here is the explicit depth-three containment; it
    is kept as a hypothesis because its concrete cubic realization belongs to
    the manuscript's boundary calculation. -/
theorem shell_generation_mod_maximal
    (F E : Type*) [Field F] [Field E]
    [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E]
    [Algebra F E] [ValuativeExtension F E] [Module.Finite F E]
    [Module.Finite (ringOfIntegers F) (ringOfIntegers E)]
    [Module.IsTorsionFree (ringOfIntegers F) E]
    (hres : residueDegree F E = 1)
    (v : Fin 3 → ringOfIntegers E)
    (hv0 : ord E (v 0 : E) = (0 : WithTop ℤ))
    (hv1 : ord E (v 1 : E) = (1 : WithTop ℤ))
    (hv2 : ord E (v 2 : E) = (2 : WithTop ℤ))
    (hdeep : ∀ z : ringOfIntegers E,
      (z : E) ∈ lattice E 3 →
        z ∈ IsLocalRing.maximalIdeal (ringOfIntegers F) •
          (⊤ : Submodule (ringOfIntegers F) (ringOfIntegers E))) :
    (⊤ : Submodule (ringOfIntegers F) (ringOfIntegers E)) ≤
      Submodule.span (ringOfIntegers F) (Set.range v) ⊔
        IsLocalRing.maximalIdeal (ringOfIntegers F) •
          (⊤ : Submodule (ringOfIntegers F) (ringOfIntegers E)) := by
  intro z hz
  have hzE : (z : E) ∈ lattice E 0 :=
    (mem_lattice_zero_iff E).2 z.property
  obtain ⟨a0, h0⟩ := lift_digit_mul_sub_mem_lattice_succ
    F E hres 0 (z : E) (v 0 : E) hzE hv0
  have h1x : ((z : E) - algebraMap F E (a0 : F) * (v 0 : E)) ∈
      lattice E 1 := by simpa using h0
  obtain ⟨a1, h1⟩ := lift_digit_mul_sub_mem_lattice_succ
    F E hres 1 ((z : E) - algebraMap F E (a0 : F) * (v 0 : E))
    (v 1 : E) h1x hv1
  have h2x : ((z : E) - algebraMap F E (a0 : F) * (v 0 : E) -
      algebraMap F E (a1 : F) * (v 1 : E)) ∈ lattice E 2 := by
    simpa using h1
  obtain ⟨a2, h2⟩ := lift_digit_mul_sub_mem_lattice_succ
    F E hres 2 ((z : E) - algebraMap F E (a0 : F) * (v 0 : E) -
      algebraMap F E (a1 : F) * (v 1 : E)) (v 2 : E) h2x hv2
  have h3x : ((z : E) - algebraMap F E (a0 : F) * (v 0 : E) -
      algebraMap F E (a1 : F) * (v 1 : E) -
      algebraMap F E (a2 : F) * (v 2 : E)) ∈ lattice E 3 := by
    simpa using h2
  let N := Submodule.span (ringOfIntegers F) (Set.range v)
  have hdeep' :
      (⟨(z : E) - algebraMap F E (a0 : F) * (v 0 : E) -
        algebraMap F E (a1 : F) * (v 1 : E) -
        algebraMap F E (a2 : F) * (v 2 : E), by
          exact (mem_lattice_zero_iff E).1
            (lattice_antitone E (by norm_num) h3x)⟩ : ringOfIntegers E) ∈
        IsLocalRing.maximalIdeal (ringOfIntegers F) •
          (⊤ : Submodule (ringOfIntegers F) (ringOfIntegers E)) :=
    hdeep _ h3x
  have hv0nonneg : (0 : WithTop ℤ) ≤ ord E (v 0 : E) := by
    rw [hv0]
  have hv1nonneg : (0 : WithTop ℤ) ≤ ord E (v 1 : E) := by
    rw [hv1]
    norm_num
  have hv2nonneg : (0 : WithTop ℤ) ≤ ord E (v 2 : E) := by
    rw [hv2]
    norm_num
  have ha0nonneg : (0 : WithTop ℤ) ≤ ord F (a0 : F) :=
    (ord_nonneg_iff_mem_integer F (a0 : F)).2 a0.property
  have ha1nonneg : (0 : WithTop ℤ) ≤ ord F (a1 : F) :=
    (ord_nonneg_iff_mem_integer F (a1 : F)).2 a1.property
  have ha2nonneg : (0 : WithTop ℤ) ≤ ord F (a2 : F) :=
    (ord_nonneg_iff_mem_integer F (a2 : F)).2 a2.property
  have hscaled0 : algebraMap F E (a0 : F) * (v 0 : E) ∈ lattice E 0 := by
    rw [mem_lattice, ord_mul, ord_algebraMap]
    exact add_nonneg (nsmul_nonneg ha0nonneg _) hv0nonneg
  have hscaled1 : algebraMap F E (a1 : F) * (v 1 : E) ∈ lattice E 0 := by
    rw [mem_lattice, ord_mul, ord_algebraMap]
    exact add_nonneg (nsmul_nonneg ha1nonneg _) hv1nonneg
  have hscaled2 : algebraMap F E (a2 : F) * (v 2 : E) ∈ lattice E 0 := by
    rw [mem_lattice, ord_mul, ord_algebraMap]
    exact add_nonneg (nsmul_nonneg ha2nonneg _) hv2nonneg
  let t0 : ringOfIntegers E :=
    ⟨algebraMap F E (a0 : F) * (v 0 : E),
      (mem_lattice_zero_iff E).1 hscaled0⟩
  let t1 : ringOfIntegers E :=
    ⟨algebraMap F E (a1 : F) * (v 1 : E),
      (mem_lattice_zero_iff E).1 hscaled1⟩
  let t2 : ringOfIntegers E :=
    ⟨algebraMap F E (a2 : F) * (v 2 : E),
      (mem_lattice_zero_iff E).1 hscaled2⟩
  let tr : ringOfIntegers E :=
    ⟨(z : E) - algebraMap F E (a0 : F) * (v 0 : E) -
        algebraMap F E (a1 : F) * (v 1 : E) -
        algebraMap F E (a2 : F) * (v 2 : E),
      (mem_lattice_zero_iff E).1 (lattice_antitone E (by norm_num) h3x)⟩
  have hspan0 : t0 ∈ N := by
    have hbase : v 0 ∈ N := Submodule.subset_span (Set.mem_range_self 0)
    have hsmul := N.smul_mem a0 hbase
    convert hsmul using 1
    apply Subtype.ext
    simp [t0, Algebra.smul_def, IsScalarTower.algebraMap_apply]
  have hspan1 : t1 ∈ N := by
    have hbase : v 1 ∈ N := Submodule.subset_span (Set.mem_range_self 1)
    have hsmul := N.smul_mem a1 hbase
    convert hsmul using 1
    apply Subtype.ext
    simp [t1, Algebra.smul_def, IsScalarTower.algebraMap_apply]
  have hspan2 : t2 ∈ N := by
    have hbase : v 2 ∈ N := Submodule.subset_span (Set.mem_range_self 2)
    have hsmul := N.smul_mem a2 hbase
    convert hsmul using 1
    apply Subtype.ext
    simp [t2, Algebra.smul_def, IsScalarTower.algebraMap_apply]
  have hsumMem : t0 + t1 + t2 + tr ∈
      N ⊔ IsLocalRing.maximalIdeal (ringOfIntegers F) •
        (⊤ : Submodule (ringOfIntegers F) (ringOfIntegers E)) := by
    let I := IsLocalRing.maximalIdeal (ringOfIntegers F) •
      (⊤ : Submodule (ringOfIntegers F) (ringOfIntegers E))
    have h0' : t0 ∈ N ⊔ I := (show N ≤ N ⊔ I from le_sup_left) hspan0
    have h1' : t1 ∈ N ⊔ I := (show N ≤ N ⊔ I from le_sup_left) hspan1
    have h2' : t2 ∈ N ⊔ I := (show N ≤ N ⊔ I from le_sup_left) hspan2
    have hr' : tr ∈ N ⊔ I :=
      (show I ≤ N ⊔ I from le_sup_right) (by simpa [I] using hdeep')
    exact (N ⊔ I).add_mem ((N ⊔ I).add_mem ((N ⊔ I).add_mem h0' h1') h2') hr'
  have hsum_eq :
      (z : ringOfIntegers E) = t0 + t1 + t2 + tr := by
    apply Subtype.ext
    simp [t0, t1, t2, tr, Algebra.smul_def, IsScalarTower.algebraMap_apply]
  rw [hsum_eq]
  exact hsumMem

/-! In ramification index three the depth-three remainder is a base maximal-
    ideal multiple.  This is the concrete input needed to instantiate the
    preceding shell argument. -/
theorem lattice_three_mem_base_maximal_smul_top
    (F E : Type*) [Field F] [Field E]
    [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E]
    [Algebra F E] [ValuativeExtension F E] [Module.Finite F E]
    (hram : ramificationIndex F E = 3)
    (piF : F) (hpiF : (ValuativeRel.valuation F).IsUniformizer piF) :
    ∀ z : ringOfIntegers E, (z : E) ∈ lattice E 3 →
      z ∈ IsLocalRing.maximalIdeal (ringOfIntegers F) •
        (⊤ : Submodule (ringOfIntegers F) (ringOfIntegers E)) := by
  have hpi0 : piF ≠ 0 := (ord_ne_top_iff F).1 (by
    rw [ord_uniformizer F hpiF]
    simp)
  let piO : ringOfIntegers F :=
    ⟨piF, (mem_lattice_zero_iff F).1 (by
      rw [mem_lattice, ord_uniformizer F hpiF]
      norm_num)⟩
  have hpiMax : piO ∈ IsLocalRing.maximalIdeal (ringOfIntegers F) := by
    apply (mem_lattice_one_iff_mem_maximalIdeal F piO).1
    change piF ∈ lattice F 1
    rw [mem_lattice, ord_uniformizer F hpiF]
    norm_num
  have hpiEord : ord E (algebraMap F E piF) = (3 : WithTop ℤ) := by
    rw [ord_algebraMap, hram, ord_uniformizer F hpiF]
    norm_num
  have hpiE0 : algebraMap F E piF ≠ 0 :=
    (map_ne_zero (algebraMap F E)).2 hpi0
  intro z hz
  have hy : (z : E) / algebraMap F E piF ∈ lattice E 0 := by
    apply (div_mem_lattice_iff E (algebraMap F E piF) (z : E) 3 0 hpiEord).2
    simpa using hz
  let y : ringOfIntegers E :=
    ⟨(z : E) / algebraMap F E piF, (mem_lattice_zero_iff E).1 hy⟩
  have hsmul : piO • y ∈ IsLocalRing.maximalIdeal (ringOfIntegers F) •
      (⊤ : Submodule (ringOfIntegers F) (ringOfIntegers E)) := by
    exact Submodule.smul_mem_smul hpiMax (Submodule.mem_top)
  have hzy : z = piO • y := by
    apply Subtype.ext
    have hid : (z : E) = algebraMap F E piF *
        ((z : E) / algebraMap F E piF) := by
      field_simp [hpiE0]
    simpa [piO, y, Algebra.smul_def, IsScalarTower.algebraMap_apply] using hid
  rw [hzy]
  exact hsmul

/-! Exact orders of the two scaled powers, separated by the two possible
    nonzero residues of `m` modulo three. -/
theorem scaled_power_orders_mod_three
    (F E : Type*) [Field F] [Field E]
    [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E]
    [Algebra F E] [ValuativeExtension F E] [Module.Finite F E]
    (piF : F) (hpiF : (ValuativeRel.valuation F).IsUniformizer piF)
    (hram : ramificationIndex F E = 3)
    (gamma : E) (m : ℕ)
    (hm : ¬ 3 ∣ m)
    (hgamma : ord E gamma = ((-(m : ℤ) : ℤ) : WithTop ℤ)) :
    (m % 3 = 1 →
      ord E (algebraMap F E (piF ^ ceilThird m) * gamma) = (2 : WithTop ℤ) ∧
      ord E (algebraMap F E (piF ^ ceilTwoThird m) * gamma ^ 2) =
        (1 : WithTop ℤ)) ∧
    (m % 3 = 2 →
      ord E (algebraMap F E (piF ^ ceilThird m) * gamma) = (1 : WithTop ℤ) ∧
      ord E (algebraMap F E (piF ^ ceilTwoThird m) * gamma ^ 2) =
        (2 : WithTop ℤ)) := by
  have hm0 : m % 3 ≠ 0 := by
    intro hz
    apply hm
    exact Nat.dvd_iff_mod_eq_zero.mpr hz
  have hcases : m % 3 = 1 ∨ m % 3 = 2 := by omega
  constructor
  · intro h1
    constructor
    · simp only [map_pow]
      rw [ord_mul, ord_pow, ord_algebraMap, hram, ord_uniformizer F hpiF, hgamma]
      unfold ceilThird
      norm_num [nsmul_eq_mul, add_assoc, add_comm, add_left_comm]
      have hdiv := Nat.mod_add_div (m + 2) 3
      have hrem : (m + 2) % 3 = 0 := by
        norm_num [Nat.add_mod, h1]
      have hq : 3 * ((m + 2) / 3) = m + 2 := by omega
      have he : -(m : ℤ) + ((m + 2) / 3) • (3 : ℤ) = 2 := by
        rw [Int.nsmul_eq_mul]
        have hqI : (3 : ℤ) * (((m + 2) / 3 : ℕ) : ℤ) = (m : ℤ) + 2 := by
          exact_mod_cast hq
        omega
      change -((m : ℤ) : WithTop ℤ) + ((m + 2) / 3) •
        ((3 : ℤ) : WithTop ℤ) = (2 : WithTop ℤ)
      rw [← WithTop.coe_nsmul, ← WithTop.LinearOrderedAddCommGroup.coe_neg,
        ← WithTop.coe_add]
      simpa using congrArg (fun n : ℤ => (n : WithTop ℤ)) he
    · simp only [map_pow]
      rw [ord_mul, ord_pow, ord_algebraMap, hram, ord_uniformizer F hpiF,
        ord_pow, hgamma]
      unfold ceilTwoThird
      norm_num [nsmul_eq_mul, add_assoc, add_comm, add_left_comm]
      have hdiv := Nat.mod_add_div (2 + 2 * m) 3
      have hrem : (2 + 2 * m) % 3 = 1 := by
        norm_num [Nat.add_mod, Nat.mul_mod, h1]
      have hq : 3 * ((2 + 2 * m) / 3) = 2 * m + 1 := by omega
      have he : -(2 • (m : ℤ)) + ((2 + 2 * m) / 3) • (3 : ℤ) = 1 := by
        rw [Int.nsmul_eq_mul, Int.nsmul_eq_mul]
        have hqI : (3 : ℤ) * (((2 + 2 * m) / 3 : ℕ) : ℤ) =
            2 * (m : ℤ) + 1 := by
          exact_mod_cast hq
        omega
      change -(2 • ((m : ℤ) : WithTop ℤ)) + ((2 + 2 * m) / 3) •
        ((3 : ℤ) : WithTop ℤ) = (1 : WithTop ℤ)
      rw [← WithTop.coe_nsmul, ← WithTop.coe_nsmul,
        ← WithTop.LinearOrderedAddCommGroup.coe_neg,
        ← WithTop.coe_add]
      simpa using congrArg (fun n : ℤ => (n : WithTop ℤ)) he
  · intro h2
    constructor
    · simp only [map_pow]
      rw [ord_mul, ord_pow, ord_algebraMap, hram, ord_uniformizer F hpiF, hgamma]
      unfold ceilThird
      norm_num [nsmul_eq_mul, add_assoc, add_comm, add_left_comm]
      have hdiv := Nat.mod_add_div (m + 2) 3
      have hrem : (m + 2) % 3 = 1 := by
        norm_num [Nat.add_mod, h2]
      have hq : 3 * ((m + 2) / 3) = m + 1 := by omega
      have he : -(m : ℤ) + ((m + 2) / 3) • (3 : ℤ) = 1 := by
        rw [Int.nsmul_eq_mul]
        have hqI : (3 : ℤ) * (((m + 2) / 3 : ℕ) : ℤ) = (m : ℤ) + 1 := by
          exact_mod_cast hq
        omega
      change -((m : ℤ) : WithTop ℤ) + ((m + 2) / 3) •
        ((3 : ℤ) : WithTop ℤ) = (1 : WithTop ℤ)
      rw [← WithTop.coe_nsmul, ← WithTop.LinearOrderedAddCommGroup.coe_neg,
        ← WithTop.coe_add]
      simpa using congrArg (fun n : ℤ => (n : WithTop ℤ)) he
    · simp only [map_pow]
      rw [ord_mul, ord_pow, ord_algebraMap, hram, ord_uniformizer F hpiF,
        ord_pow, hgamma]
      unfold ceilTwoThird
      norm_num [nsmul_eq_mul, add_assoc, add_comm, add_left_comm]
      have hdiv := Nat.mod_add_div (2 + 2 * m) 3
      have hrem : (2 + 2 * m) % 3 = 0 := by
        norm_num [Nat.add_mod, Nat.mul_mod, h2]
      have hq : 3 * ((2 + 2 * m) / 3) = 2 * m + 2 := by omega
      have he : -(2 • (m : ℤ)) + ((2 + 2 * m) / 3) • (3 : ℤ) = 2 := by
        rw [Int.nsmul_eq_mul, Int.nsmul_eq_mul]
        have hqI : (3 : ℤ) * (((2 + 2 * m) / 3 : ℕ) : ℤ) =
            2 * (m : ℤ) + 2 := by
          exact_mod_cast hq
        omega
      change -(2 • ((m : ℤ) : WithTop ℤ)) + ((2 + 2 * m) / 3) •
        ((3 : ℤ) : WithTop ℤ) = (2 : WithTop ℤ)
      rw [← WithTop.coe_nsmul, ← WithTop.coe_nsmul,
        ← WithTop.LinearOrderedAddCommGroup.coe_neg,
        ← WithTop.coe_add]
      simpa using congrArg (fun n : ℤ => (n : WithTop ℤ)) he

/-! Concrete residue generation in the `m % 3 = 1` branch.  The order-one
    and order-two powers occur in the reverse order, which is handled by the
    displayed permutation. -/
theorem scaled_power_shell_generation_mod_three_one
    (F E : Type*) [Field F] [Field E]
    [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E]
    [Algebra F E] [ValuativeExtension F E] [Module.Finite F E]
    [Module.Finite (ringOfIntegers F) (ringOfIntegers E)]
    [Module.IsTorsionFree (ringOfIntegers F) E]
    (hres : residueDegree F E = 1)
    (hram : ramificationIndex F E = 3)
    (piF : F) (hpiF : (ValuativeRel.valuation F).IsUniformizer piF)
    (gamma : E) (m : ℕ) (hm : ¬ 3 ∣ m)
    (hgamma : ord E gamma = ((-(m : ℤ) : ℤ) : WithTop ℤ))
    (hmod : m % 3 = 1) :
    (⊤ : Submodule (ringOfIntegers F) (ringOfIntegers E)) ≤
      Submodule.span (ringOfIntegers F) (Set.range
        ![(1 : ringOfIntegers E),
          (⟨algebraMap F E (piF ^ ceilTwoThird m) * gamma ^ 2, by
            have hh := (scaled_power_orders_mod_three F E piF hpiF hram gamma m hm
              hgamma).1 hmod
            apply (ord_nonneg_iff_mem_integer E _).1
            rw [hh.2]
            norm_num⟩ : ringOfIntegers E),
          (⟨algebraMap F E (piF ^ ceilThird m) * gamma, by
            have hh := (scaled_power_orders_mod_three F E piF hpiF hram gamma m hm
              hgamma).1 hmod
            apply (ord_nonneg_iff_mem_integer E _).1
            rw [hh.1]
            norm_num⟩ : ringOfIntegers E)]) ⊔
        IsLocalRing.maximalIdeal (ringOfIntegers F) •
          (⊤ : Submodule (ringOfIntegers F) (ringOfIntegers E)) := by
  let b2 : ringOfIntegers E :=
    ⟨algebraMap F E (piF ^ ceilTwoThird m) * gamma ^ 2, by
      have hh := (scaled_power_orders_mod_three F E piF hpiF hram gamma m hm
        hgamma).1 hmod
      apply (ord_nonneg_iff_mem_integer E _).1
      rw [hh.2]
      norm_num⟩
  let b1 : ringOfIntegers E :=
    ⟨algebraMap F E (piF ^ ceilThird m) * gamma, by
      have hh := (scaled_power_orders_mod_three F E piF hpiF hram gamma m hm
        hgamma).1 hmod
      apply (ord_nonneg_iff_mem_integer E _).1
      rw [hh.1]
      norm_num⟩
  let v : Fin 3 → ringOfIntegers E := ![(1 : ringOfIntegers E), b2, b1]
  have hv0 : ord E (v 0 : E) = (0 : WithTop ℤ) := by
    simp [v]
  have hh := (scaled_power_orders_mod_three F E piF hpiF hram gamma m hm
    hgamma).1 hmod
  have hv1 : ord E (v 1 : E) = (1 : WithTop ℤ) := by
    simpa [v, b2] using hh.2
  have hv2 : ord E (v 2 : E) = (2 : WithTop ℤ) := by
    simpa [v, b1] using hh.1
  have hdeep := lattice_three_mem_base_maximal_smul_top F E hram piF hpiF
  simpa [v, b1, b2] using
    (shell_generation_mod_maximal F E hres v hv0 hv1 hv2 hdeep)

/-! Concrete residue generation in the `m % 3 = 2` branch. -/
theorem scaled_power_shell_generation_mod_three_two
    (F E : Type*) [Field F] [Field E]
    [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E]
    [Algebra F E] [ValuativeExtension F E] [Module.Finite F E]
    [Module.Finite (ringOfIntegers F) (ringOfIntegers E)]
    [Module.IsTorsionFree (ringOfIntegers F) E]
    (hres : residueDegree F E = 1)
    (hram : ramificationIndex F E = 3)
    (piF : F) (hpiF : (ValuativeRel.valuation F).IsUniformizer piF)
    (gamma : E) (m : ℕ) (hm : ¬ 3 ∣ m)
    (hgamma : ord E gamma = ((-(m : ℤ) : ℤ) : WithTop ℤ))
    (hmod : m % 3 = 2) :
    (⊤ : Submodule (ringOfIntegers F) (ringOfIntegers E)) ≤
      Submodule.span (ringOfIntegers F) (Set.range
        ![(1 : ringOfIntegers E),
          (⟨algebraMap F E (piF ^ ceilThird m) * gamma, by
            have hh := (scaled_power_orders_mod_three F E piF hpiF hram gamma m hm
              hgamma).2 hmod
            apply (ord_nonneg_iff_mem_integer E _).1
            rw [hh.1]
            norm_num⟩ : ringOfIntegers E),
          (⟨algebraMap F E (piF ^ ceilTwoThird m) * gamma ^ 2, by
            have hh := (scaled_power_orders_mod_three F E piF hpiF hram gamma m hm
              hgamma).2 hmod
            apply (ord_nonneg_iff_mem_integer E _).1
            rw [hh.2]
            norm_num⟩ : ringOfIntegers E)]) ⊔
        IsLocalRing.maximalIdeal (ringOfIntegers F) •
          (⊤ : Submodule (ringOfIntegers F) (ringOfIntegers E)) := by
  let b1 : ringOfIntegers E :=
    ⟨algebraMap F E (piF ^ ceilThird m) * gamma, by
      have hh := (scaled_power_orders_mod_three F E piF hpiF hram gamma m hm
        hgamma).2 hmod
      apply (ord_nonneg_iff_mem_integer E _).1
      rw [hh.1]
      norm_num⟩
  let b2 : ringOfIntegers E :=
    ⟨algebraMap F E (piF ^ ceilTwoThird m) * gamma ^ 2, by
      have hh := (scaled_power_orders_mod_three F E piF hpiF hram gamma m hm
        hgamma).2 hmod
      apply (ord_nonneg_iff_mem_integer E _).1
      rw [hh.2]
      norm_num⟩
  let v : Fin 3 → ringOfIntegers E := ![(1 : ringOfIntegers E), b1, b2]
  have hv0 : ord E (v 0 : E) = (0 : WithTop ℤ) := by
    simp [v]
  have hh := (scaled_power_orders_mod_three F E piF hpiF hram gamma m hm
    hgamma).2 hmod
  have hv1 : ord E (v 1 : E) = (1 : WithTop ℤ) := by
    simpa [v, b1] using hh.1
  have hv2 : ord E (v 2 : E) = (2 : WithTop ℤ) := by
    simpa [v, b2] using hh.2
  have hdeep := lattice_three_mem_base_maximal_smul_top F E hram piF hpiF
  simpa [v, b1, b2] using
    (shell_generation_mod_maximal F E hres v hv0 hv1 hv2 hdeep)

/-! The preceding shell calculation now closes the indexing gap in the
    manuscript's displayed integral basis.  The power-basis family is first
    transported along `Fin pb.dim ≃ Fin 3`; its linear independence is
    inherited from the scaled power-basis theorem, and the two residue-shell
    orderings are identified by equality of finite ranges. -/
theorem exists_scaled_power_basis_mod_three
    (F E : Type*) [Field F] [Field E]
    [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E]
    [Algebra F E] [ValuativeExtension F E] [Module.Finite F E]
    [Module.Finite (ringOfIntegers F) (ringOfIntegers E)]
    [Module.IsTorsionFree (ringOfIntegers F) E]
    (hres : residueDegree F E = 1)
    (pb : PowerBasis F E) (hdim : pb.dim = 3)
    (piF : F) (hpiF : (ValuativeRel.valuation F).IsUniformizer piF)
    (hram : ramificationIndex F E = 3)
    (m : ℕ) (hm : ¬ 3 ∣ m)
    (hgamma : ord E pb.gen = ((-(m : ℤ) : ℤ) : WithTop ℤ)) :
    ∃ b : Module.Basis (Fin 3) (ringOfIntegers F) (ringOfIntegers E),
      (b 0 : E) = 1 ∧
      (b 1 : E) = algebraMap F E (piF ^ ceilThird m) * pb.gen ∧
      (b 2 : E) = algebraMap F E (piF ^ ceilTwoThird m) * pb.gen ^ 2 := by
  let e : Fin pb.dim ≃ Fin 3 := finCongr hdim
  let p1 : F := piF ^ ceilThird m
  let p2 : F := piF ^ ceilTwoThird m
  have hpi0 : piF ≠ 0 := (ord_ne_top_iff F).1 (by
    rw [ord_uniformizer F hpiF]
    simp)
  let b1e : E := algebraMap F E p1 * pb.gen
  let b2e : E := algebraMap F E p2 * pb.gen ^ 2
  have hcases : m % 3 = 1 ∨ m % 3 = 2 := by
    have hm0 : m % 3 ≠ 0 := by
      intro hz
      apply hm
      exact Nat.dvd_iff_mod_eq_zero.mpr hz
    omega
  have horders := scaled_power_orders_mod_three F E piF hpiF hram pb.gen m hm hgamma
  have h1nonneg : 0 ≤ ord E b1e := by
    dsimp [b1e, p1]
    rcases hcases with h1 | h2
    · rw [(horders.1 h1).1]
      norm_num
    · rw [(horders.2 h2).1]
      norm_num
  have h2nonneg : 0 ≤ ord E b2e := by
    dsimp [b2e, p2]
    rcases hcases with h1 | h2
    · rw [(horders.1 h1).2]
      norm_num
    · rw [(horders.2 h2).2]
      norm_num
  let b1 : ringOfIntegers E :=
    ⟨b1e, (mem_lattice_zero_iff E).1 h1nonneg⟩
  let b2 : ringOfIntegers E :=
    ⟨b2e, (mem_lattice_zero_iff E).1 h2nonneg⟩
  let w : Fin 3 → ringOfIntegers E := ![(1 : ringOfIntegers E), b1, b2]
  let u : Fin pb.dim → F := fun i => ![(1 : F), p1, p2] (e i)
  have hu : ∀ i, u i ≠ 0 := by
    intro i
    have hj : (e i).val = 0 ∨ (e i).val = 1 ∨ (e i).val = 2 := by omega
    rcases hj with h0 | h1 | h2
    · have hi : e i = 0 := Fin.ext h0
      simp [u, hi]
    · have hi : e i = 1 := Fin.ext h1
      simpa [u, hi, p1] using pow_ne_zero (ceilThird m) hpi0
    · have hi : e i = 2 := Fin.ext h2
      simpa [u, hi, p2] using pow_ne_zero (ceilTwoThird m) hpi0
  let f : ringOfIntegers E →ₗ[ringOfIntegers F] E :=
    { toFun := fun z => z.1
      map_add' := by intro x y; rfl
      map_smul' := by intro a z; rfl }
  have hlinE : LinearIndependent (ringOfIntegers F)
      (fun i => algebraMap F E (u i) * pb.basis i) :=
    scaled_power_elements_linearIndependent F E pb u hu
  have hlinW : LinearIndependent (ringOfIntegers F)
      (fun j : Fin 3 => w j) := by
    have hlinf : LinearIndependent (ringOfIntegers F)
        (fun j : Fin 3 => f (w j)) := by
      have hli := hlinE.comp (fun j : Fin 3 => e.symm j) e.symm.injective
      convert hli using 1
      funext j
      fin_cases j
      · simp [w, b1, b2, b1e, b2e, u, e, p1, p2, pb.basis_eq_pow, f]
      · simp [w, b1, b2, b1e, b2e, u, e, p1, p2, pb.basis_eq_pow, f]
      · simp [w, b1, b2, b1e, b2e, u, e, p1, p2, pb.basis_eq_pow, f]
    exact LinearIndependent.of_comp f hlinf
  have hmod : (⊤ : Submodule (ringOfIntegers F) (ringOfIntegers E)) ≤
      Submodule.span (ringOfIntegers F) (Set.range w) ⊔
        IsLocalRing.maximalIdeal (ringOfIntegers F) •
          (⊤ : Submodule (ringOfIntegers F) (ringOfIntegers E)) := by
    rcases hcases with hc | hc
    · have hs := scaled_power_shell_generation_mod_three_one F E hres hram
        piF hpiF pb.gen m hm hgamma hc
      have hrange : Set.range w = Set.range
          ![(1 : ringOfIntegers E), b2, b1] := by
        ext x
        constructor <;> rintro ⟨i, rfl⟩ <;>
          fin_cases i <;> simp [w]
      rw [hrange]
      exact hs
    · simpa [w, b1, b2, b1e, b2e, p1, p2] using
        (scaled_power_shell_generation_mod_three_two F E hres hram
          piF hpiF pb.gen m hm hgamma hc)
  obtain ⟨b, hb⟩ := exists_module_basis_of_mod_maximal_generation w hlinW hmod
  refine ⟨b, ?_, ?_, ?_⟩
  · simpa [w] using hb 0
  · simpa [w, b1, b1e, p1] using congrArg Subtype.val (hb 1)
  · simpa [w, b2, b2e, p2] using congrArg Subtype.val (hb 2)

/-! The residue-degree-one, degree-three specialization supplies the
    ramification index used by the shell argument.  Keeping this transport as
    a theorem removes an otherwise redundant `ramificationIndex = 3` premise
    from the manuscript-facing basis construction. -/
theorem exists_scaled_power_basis_of_degree_three_residue_one
    (F E : Type*) [Field F] [Field E]
    [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E]
    [Algebra F E] [ValuativeExtension F E] [Module.Finite F E]
    [Module.Finite (ringOfIntegers F) (ringOfIntegers E)]
    [Module.IsTorsionFree (ringOfIntegers F) E]
    (hdegree : Module.finrank F E = 3)
    (hres : residueDegree F E = 1)
    (pb : PowerBasis F E) (hdim : pb.dim = 3)
    (piF : F) (hpiF : (ValuativeRel.valuation F).IsUniformizer piF)
    (m : ℕ) (hm : ¬ 3 ∣ m)
    (hgamma : ord E pb.gen = ((-(m : ℤ) : ℤ) : WithTop ℤ)) :
    ∃ b : Module.Basis (Fin 3) (ringOfIntegers F) (ringOfIntegers E),
      (b 0 : E) = 1 ∧
      (b 1 : E) = algebraMap F E (piF ^ ceilThird m) * pb.gen ∧
      (b 2 : E) = algebraMap F E (piF ^ ceilTwoThird m) * pb.gen ^ 2 := by
  have hfund := finrank_eq_ramificationIndex_mul_residueDegree F E
  rw [hdegree, hres, mul_one] at hfund
  have hram : ramificationIndex F E = 3 := by
    omega
  exact exists_scaled_power_basis_mod_three
    F E hres pb hdim piF hpiF hram m hm hgamma

/-! The preceding theorem proves the manuscript-new basis assertion.  The only
remaining datum in `ClassicalScaledIntegralBasisInput` is the independently
specified order of the displayed discriminant.  This wrapper makes that
separation explicit: once the manuscript supplies that one order equality,
the full input record follows from the proved basis construction, with no
additional integral-basis theorem hidden in a hypothesis. -/
theorem classical_scaled_integral_basis_input_of_discriminant_order
    (F E : Type*) [Field F] [Field E]
    [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E]
    [Algebra F E] [ValuativeExtension F E] [Module.Finite F E]
    [Module.Finite (ringOfIntegers F) (ringOfIntegers E)]
    [Module.IsTorsionFree (ringOfIntegers F) E]
    (hres : residueDegree F E = 1)
    (pb : PowerBasis F E) (hdim : pb.dim = 3)
    (piF : F) (hpiF : (ValuativeRel.valuation F).IsUniformizer piF)
    (hram : ramificationIndex F E = 3)
    (m : ℕ) (hm : ¬ 3 ∣ m)
    (hgamma : ord E pb.gen = ((-(m : ℤ) : ℤ) : WithTop ℤ))
    (d : ℤ)
    (hdisc : ord F
        (Algebra.discr F
          (fun i : Fin 3 =>
            ![(1 : E),
              algebraMap F E (piF ^ ceilThird m) * pb.gen,
              algebraMap F E (piF ^ ceilTwoThird m) * pb.gen ^ 2] i)) =
        (d : WithTop ℤ)) :
    ClassicalScaledIntegralBasisInput F E piF pb.gen m d := by
  obtain ⟨b, hb0, hb1, hb2⟩ := exists_scaled_power_basis_mod_three
    F E hres pb hdim piF hpiF hram m hm hgamma
  refine ⟨b, hb0, hb1, hb2, ?_⟩
  have hfun : (fun i : Fin 3 => (b i : E)) =
      (fun i : Fin 3 =>
        ![(1 : E),
          algebraMap F E (piF ^ ceilThird m) * pb.gen,
          algebraMap F E (piF ^ ceilTwoThird m) * pb.gen ^ 2] i) := by
    funext i
    fin_cases i
    · exact hb0
    · exact hb1
    · exact hb2
  rw [hfun]
  exact hdisc

/-! The displayed discriminant order is also a consequence of the proved
power-basis and diagonal-scaling formulas.  This closes the bookkeeping gap
without asserting the separate existence of an integral basis: the latter is
still supplied by `exists_scaled_power_basis_mod_three` above. -/
theorem classical_scaled_integral_basis_input_of_derivative_order
    (F E : Type*) [Field F] [Field E]
    [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E]
    [Algebra F E] [ValuativeExtension F E] [Module.Finite F E]
    [Module.Finite (ringOfIntegers F) (ringOfIntegers E)]
    [Module.IsTorsionFree (ringOfIntegers F) E]
    [Algebra.IsSeparable F E]
    (hres : residueDegree F E = 1)
    (pb : PowerBasis F E) (hdim : pb.dim = 3)
    (piF : F) (hpiF : (ValuativeRel.valuation F).IsUniformizer piF)
    (hram : ramificationIndex F E = 3)
    (m : ℕ) (hm : ¬ 3 ∣ m)
    (hgamma : ord E pb.gen = ((-(m : ℤ) : ℤ) : WithTop ℤ))
    (q : ℤ)
    (hderiv : ord E (aeval pb.gen (derivative (minpoly F pb.gen))) =
      (q : WithTop ℤ)) :
    ClassicalScaledIntegralBasisInput F E piF pb.gen m
      (q + 2 * (m + 1 : ℤ)) := by
  obtain ⟨b, hb0, hb1, hb2⟩ := exists_scaled_power_basis_mod_three
    F E hres pb hdim piF hpiF hram m hm hgamma
  let e : Fin pb.dim ≃ Fin 3 := finCongr hdim
  let p1 : F := piF ^ ceilThird m
  let p2 : F := piF ^ ceilTwoThird m
  let u : Fin 3 → F := ![(1 : F), p1, p2]
  let b0 : Fin 3 → E := fun j => pb.basis (e.symm j)
  let P : Matrix (Fin 3) (Fin 3) F := Matrix.diagonal u
  have hscaled := Algebra.discr_of_matrix_vecMul
    (A := F) (B := E) (b := b0) P
  have hvec :
      Matrix.vecMul b0 (P.map (algebraMap F E)) =
        (fun j => algebraMap F E (u j) * pb.basis (e.symm j)) := by
    classical
    funext j
    simp [b0, P, Matrix.vecMul, dotProduct, Matrix.diagonal]
    rw [Finset.sum_eq_single j]
    · simp [mul_comm]
    · intro i hi hij
      simp [hij]
    · simp
  rw [hvec] at hscaled
  have hbase : Algebra.discr F b0 = Algebra.discr F pb.basis := by
    exact Algebra.discr_reindex (A := F) (B := E) pb.basis e
  have hscaled' :
      Algebra.discr F
          (fun j : Fin 3 => algebraMap F E (u j) * pb.basis (e.symm j)) =
        (∏ j, u j) ^ 2 * Algebra.discr F pb.basis := by
    rw [hscaled, hbase]
    simp [P, Matrix.det_diagonal]
  have hprod : ∏ j, u j = 1 * p1 * p2 := by
    simp [u, Fin.prod_univ_succ]
  have hdisc_values :
      Algebra.discr F (fun j : Fin 3 => (b j : E)) =
        (1 * p1 * p2) ^ 2 * Algebra.discr F pb.basis := by
    have hfun : (fun j : Fin 3 => (b j : E)) =
        (fun j : Fin 3 => algebraMap F E (u j) * pb.basis (e.symm j)) := by
      funext j
      fin_cases j
      · simpa [u, b0, p1, p2, e] using hb0
      · simpa [u, b0, p1, p2, e] using hb1
      · simpa [u, b0, p1, p2, e] using hb2
    rw [hfun, hscaled', hprod]
  have hdet : ord F (1 * p1 * p2) =
      (((m + 1 : ℕ) : ℤ) : WithTop ℤ) := by
    dsimp [p1, p2]
    exact scaled_determinant_order F E piF hpiF m hm
  have hpower := power_basis_discriminant_order_local F E hres pb hdim
  have hdisc : ord F (Algebra.discr F (fun j : Fin 3 => (b j : E))) =
      ((q + 2 * (m + 1 : ℤ) : ℤ) : WithTop ℤ) := by
    rw [hdisc_values, ord_mul, ord_pow, hdet, hpower, hderiv]
    norm_num [two_nsmul, two_mul, add_assoc, add_comm, add_left_comm]
  apply classical_scaled_integral_basis_input_of_discriminant_order
    F E hres pb hdim piF hpiF hram m hm hgamma
    (q + 2 * (m + 1 : ℤ))
  have hdisp :
      (fun i : Fin 3 =>
        ![(1 : E),
          algebraMap F E (piF ^ ceilThird m) * pb.gen,
          algebraMap F E (piF ^ ceilTwoThird m) * pb.gen ^ 2] i) =
        (fun i : Fin 3 => (b i : E)) := by
    funext i
    fin_cases i
    · exact hb0.symm
    · exact hb1.symm
    · exact hb2.symm
  rw [hdisp]
  exact hdisc

/-! The manuscript's degree-three/residue-degree-one boundary setup already
determines the ramification index.  This wrapper exposes the complete
integral-basis certificate with that redundant index hypothesis eliminated;
the derivative-order equality remains explicit, as it is the actual
discriminant input of the minimal-cubic calculation. -/
theorem classical_scaled_integral_basis_input_of_degree_three_residue_one_derivative_order
    (F E : Type*) [Field F] [Field E]
    [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E]
    [Algebra F E] [ValuativeExtension F E] [Module.Finite F E]
    [Module.Finite (ringOfIntegers F) (ringOfIntegers E)]
    [Module.IsTorsionFree (ringOfIntegers F) E]
    [Algebra.IsSeparable F E]
    (hdegree : Module.finrank F E = 3)
    (hres : residueDegree F E = 1)
    (pb : PowerBasis F E) (hdim : pb.dim = 3)
    (piF : F) (hpiF : (ValuativeRel.valuation F).IsUniformizer piF)
    (m : ℕ) (hm : ¬ 3 ∣ m)
    (hgamma : ord E pb.gen = ((-(m : ℤ) : ℤ) : WithTop ℤ))
    (q : ℤ)
    (hderiv : ord E (aeval pb.gen (derivative (minpoly F pb.gen))) =
      (q : WithTop ℤ)) :
    ClassicalScaledIntegralBasisInput F E piF pb.gen m
      (q + 2 * (m + 1 : ℤ)) := by
  have hfund := finrank_eq_ramificationIndex_mul_residueDegree F E
  rw [hdegree, hres, mul_one] at hfund
  have hram : ramificationIndex F E = 3 := by
    omega
  exact classical_scaled_integral_basis_input_of_derivative_order
    F E hres pb hdim piF hpiF hram m hm hgamma q hderiv

/-! Separability supplies the finite derivative order needed by the preceding
wrapper.  No independent discriminant or integral-basis input is hidden here:
the nonzero evaluated derivative has a finite valuation, and the already proved
scaled-power/discriminant calculation is then applied at that integer order. -/
theorem classical_scaled_integral_basis_input_of_degree_three_residue_one
    (F E : Type*) [Field F] [Field E]
    [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E]
    [Algebra F E] [ValuativeExtension F E] [Module.Finite F E]
    [Module.Finite (ringOfIntegers F) (ringOfIntegers E)]
    [Module.IsTorsionFree (ringOfIntegers F) E]
    [Algebra.IsSeparable F E]
    (hdegree : Module.finrank F E = 3)
    (hres : residueDegree F E = 1)
    (pb : PowerBasis F E) (hdim : pb.dim = 3)
    (piF : F) (hpiF : (ValuativeRel.valuation F).IsUniformizer piF)
    (m : ℕ) (hm : ¬ 3 ∣ m)
    (hgamma : ord E pb.gen = ((-(m : ℤ) : ℤ) : WithTop ℤ)) :
    ∃ q : ℤ, ClassicalScaledIntegralBasisInput F E piF pb.gen m
      (q + 2 * (m + 1 : ℤ)) := by
  have hderiv0 :
      aeval pb.gen (derivative (minpoly F pb.gen)) ≠ 0 :=
    GL3LLC.CubicDifferent.field_minpoly_derivative_ne_zero F E pb.gen
  have htop :
      ord E (aeval pb.gen (derivative (minpoly F pb.gen))) ≠ ⊤ :=
    (ord_ne_top_iff E).2 hderiv0
  obtain ⟨q, hq⟩ := WithTop.ne_top_iff_exists.mp htop
  refine ⟨q, ?_⟩
  apply classical_scaled_integral_basis_input_of_degree_three_residue_one_derivative_order
    F E hdegree hres pb hdim piF hpiF m hm hgamma q
  exact hq.symm

end GL3LLC.BoundaryIntegralBasis
