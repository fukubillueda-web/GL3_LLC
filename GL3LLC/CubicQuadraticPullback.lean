import GL3LLC.CubicSourceUnits
import GL3LLC.CubicDiscriminantSquareClass
import GL3LLC.QuadraticNormCharacterProperties
import Mathlib.Algebra.QuadraticAlgebra.Basic

/-!
# Quadratic norm characters under totally ramified cubic extension

The determinant of multiplication by x + ωy over the quadratic
algebra gives a representation of the norm of x² - ay². Conversely,
the cube of a field unit agrees with its norm up to a principal unit,
and principal units are squares in odd residue characteristic.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.CubicQuadraticPullback

open ClassicalQuadraticNormCharacter QuadraticNormCharacterProperties
noncomputable section

private theorem det_norm {F : Type} [Field F] {ι : Type} [DecidableEq ι] [Fintype ι]
    (a : F) (X Y : Matrix ι ι F) (hc : X * Y = Y * X) :
    ∃ u v : F, (X^2 - a • (Y^2)).det = u^2 - a * v^2 := by
  let A := QuadraticAlgebra F a 0
  let f := algebraMap F A
  let w : A := QuadraticAlgebra.omega
  let Z := f.mapMatrix X + w • f.mapMatrix Y
  have hstar : (starRingEnd A).mapMatrix Z = f.mapMatrix X - w • f.mapMatrix Y := by
    ext i j <;> simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.sub_apply, starRingEnd_apply, Z, f, A, w, smul_eq_mul,
      star_add, star_mul, QuadraticAlgebra.algebraMap_eq, QuadraticAlgebra.omega,
      QuadraticAlgebra.star_mk]
    all_goals simp
  have hw : w * w = f a := QuadraticAlgebra.omega_mul_omega_eq_mk
  have hm : f.mapMatrix (a • (Y^2)) = (f a) • (f.mapMatrix (Y^2)) := by
    ext i j
    all_goals simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply,
      smul_eq_mul, map_mul]
  have hmul : Z * (starRingEnd A).mapMatrix Z = f.mapMatrix (X^2 - a • (Y^2)) := by
    rw [hstar, map_sub, hm, map_pow, map_pow]
    dsimp only [Z]
    rw [add_mul, mul_sub, mul_sub, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, hw,
      ← map_mul f.mapMatrix X Y, hc, map_mul, pow_two, pow_two]
    abel
  refine ⟨Z.det.re, Z.det.im, ?_⟩
  have hnorm : (X^2 - a • (Y^2)).det = QuadraticAlgebra.norm Z.det := by
    apply QuadraticAlgebra.algebraMap_injective (a := a) (b := 0)
    rw [QuadraticAlgebra.algebraMap_norm_eq_mul_star, RingHom.map_det, ← hmul,
      Matrix.det_mul, ← RingHom.map_det, starRingEnd_apply]
  rw [hnorm, QuadraticAlgebra.norm_def]
  ring

/-- A conic norm from the quadratic algebra stays a conic norm under
the norm down an arbitrary finite extension. -/
theorem norm_conic (F E : Type) [Field F] [Field E] [Algebra F E] [Module.Finite F E]
    (a : F) (x y : E) :
    ∃ u v : F, Algebra.norm F (x^2 - algebraMap F E a * y^2) = u^2 - a * v^2 := by
  let b := Module.finBasis F E
  rw [← Algebra.smul_def, Algebra.norm_eq_matrix_det b, map_sub, map_pow, map_smul, map_pow]
  apply det_norm
  rw [← map_mul, ← map_mul, mul_comm]

variable (F E : Type) [Field F] [Field E]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [ValuativeExtension F E] [Module.Finite F E]

/-- Hensel lifting for a principal unit, in field notation. -/
theorem square_principal (hc : ringChar (ResidueField F) ≠ 2)
    (x : F) (hx : x-1 ∈ lattice F 1) : ∃ v : F, v ≠ 0 ∧ x = v^2 := by
  have hi : x ∈ lattice F 0 := by
    have h1 : (1 : F) ∈ lattice F 0 := by rw [mem_lattice, ord_one]; simp
    simpa only [sub_add_cancel] using add_mem_lattice F
      (lattice_antitone F (show (0:ℤ) ≤ 1 by decide) hx) h1
  let u : ringOfIntegers F := ⟨x, (mem_lattice_zero_iff F).mp hi⟩
  have hu : residueMap F u = 1 := by
    rw [← map_one (residueMap F), residueMap_eq_residueMap_iff]
    exact hx
  obtain ⟨v, hv⟩ := CubicDiscriminantSquareClass.exists_square_of_residue_one F hc u hu
  refine ⟨v, ?_, hv.symm⟩
  intro he
  have hz : u = 0 := Subtype.ext (hv.symm.trans (by rw [he]; simp))
  rw [hz, map_zero] at hu
  exact zero_ne_one hu

variable (hdeg : Module.finrank F E = 3) (hres : residueDegree F E = 1)
  (hc : ringChar (ResidueField F) ≠ 2) (hc' : ringChar (ResidueField E) ≠ 2)

include hdeg hres hc' in
/-- A cubic norm viewed upstairs differs by a square from its input. -/
theorem norm_square (x : E) (hx : x ≠ 0) :
    ∃ s : E, s ≠ 0 ∧ algebraMap F E (Algebra.norm F x) = x * s^2 := by
  have h := CubicSourceUnits.cube_div_norm_mem F E hdeg hres (Units.mk0 x hx)
  rw [mem_unitFiltration_succ_iff_sub_mem_lattice E 0, Units.val_div_eq_div_val,
    Units.val_pow_eq_pow_val] at h
  change x^3 / algebraMap F E (Algebra.norm F x) - 1 ∈ lattice E 1 at h
  obtain ⟨v, hv, he⟩ := square_principal E hc' _ h
  have hn : algebraMap F E (Algebra.norm F x) ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap F E).injective).mpr (Algebra.norm_ne_zero_iff.mpr hx)
  refine ⟨x/v, div_ne_zero hx hv, ?_⟩
  rw [div_pow, ← mul_div_assoc, ← pow_succ', eq_div_iff (pow_ne_zero _ hv), mul_comm]
  exact ((div_eq_iff hn).mp he).symm

include hdeg hres in
/-- Pulling a quadratic norm character back through a totally ramified
cubic norm simply extends its radicand to the cubic field. -/
theorem compNorm (a : Fˣ) :
    (quadraticNormCharacter F hc a).compNorm =
      quadraticNormCharacter E hc' (Units.map (algebraMap F E).toMonoidHom a) := by
  apply quadraticNormCharacter_unique_of_sq_and_norm
  · intro b
    exact quadraticNormCharacter_sq F hc a (normUnits F E b)
  intro b
  change quadraticNormCharacter F hc a (normUnits F E b) = 1 ↔ _
  rw [quadraticNormCharacter_norm_iff]
  change (∃ x y : F, Algebra.norm F (b:E) = x^2 - (a:F) * y^2) ↔
    ∃ x y : E, (b:E) = x^2 - algebraMap F E (a:F) * y^2
  constructor
  · rintro ⟨x,y,h⟩
    obtain ⟨s, hs, he⟩ := norm_square F E hdeg hres hc' _ b.ne_zero
    rw [h, map_sub, map_mul, map_pow, map_pow] at he
    refine ⟨algebraMap F E x / s, algebraMap F E y / s, ?_⟩
    rw [div_pow, div_pow, ← mul_div_assoc, ← sub_div, eq_div_iff (pow_ne_zero _ hs)]
    exact he.symm
  rintro ⟨x,y,h⟩
  rw [h]
  exact norm_conic F E (a:F) x y

end
end GL3LLC.CubicQuadraticPullback
