import GL3LLC.CubicWildDifferent
import LanglandsFirstMainLemma.Ramification.SymmetricBounds

/-!
# The unique lower break of a cyclic totally ramified cubic

The minimal polynomial of a uniformizer has three distinct conjugates
as roots. Differentiation at that uniformizer gives two differences of
equal order. Positivity of the wild different then proves positivity of
the break and gives the exponent `2*b + 2`.
-/

open LanglandsFirstMainLemma Polynomial

namespace GL3LLC.CyclicCubicDerivative

variable (F E : Type) [Field F] [Field E]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [ValuativeExtension F E] [Module.Finite F E] [IsGalois F E]
  (hdeg : Module.finrank F E = 3) (hres : residueDegree F E = 1)
  (pi : ringOfIntegers E) (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
  (g : E ≃ₐ[F] E) (hg : g ≠ 1)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [ValuativeExtension F E] in
include hdeg in
theorem cube : g ^ 3 = 1 := by
  rw [← hdeg, ← IsGalois.card_aut_eq_finrank]
  exact pow_card_eq_one'

omit [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E] in
private theorem split_three (f : E[X]) (hf : f.Monic) (hn : f.natDegree = 3)
    (x y z : E) (hxy : y ≠ x) (hxz : z ≠ x) (hyz : z ≠ y)
    (hx : f.IsRoot x) (hy : f.IsRoot y) (hz : f.IsRoot z) :
    f = (X - C x) * (X - C y) * (X - C z) := by
  have hm := ((monic_X_sub_C x).mul (monic_X_sub_C y)).mul (monic_X_sub_C z)
  refine eq_of_monic_of_dvd_of_natDegree_le hm hf ?_ ?_
  · obtain ⟨p, hp⟩ := dvd_iff_isRoot.mpr hx
    rw [IsRoot, hp, eval_mul, eval_sub, eval_X, eval_C] at hy hz
    obtain ⟨q, hq⟩ := dvd_iff_isRoot.mpr (show p.IsRoot y from
      (mul_eq_zero.mp hy).resolve_left (sub_ne_zero.mpr hxy))
    have hqz := (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hxz)
    rw [hq, eval_mul, eval_sub, eval_X, eval_C] at hqz
    obtain ⟨r, hr⟩ := dvd_iff_isRoot.mpr (show q.IsRoot z from
      (mul_eq_zero.mp hqz).resolve_left (sub_ne_zero.mpr hyz))
    exact ⟨r, by rw [hp, hq, hr]; simp only [mul_assoc]⟩
  · rw [hn]
    simp [natDegree_mul, X_sub_C_ne_zero]

omit [IsGalois F E] in
include hres hpi hg in
theorem moves_uniformizer : g (pi:E) ≠ (pi:E) := by
  have hgen := CubicDifferent.field_adjoin_eq_top_of_integer_adjoin_eq_top F E pi
    (algebra_adjoin_uniformizer_eq_top_of_residueDegree_eq_one F E hres pi hpi)
  intro he
  have heq : g.toAlgHom = AlgHom.id F E := AlgHom.ext_of_adjoin_eq_top hgen (by
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst x
    exact he)
  exact hg (AlgEquiv.ext fun x => DFunLike.congr_fun heq x)

include hdeg hres hpi hg

theorem factorization :
    (minpoly F (pi:E)).map (algebraMap F E) =
      (X - C (pi:E)) * (X - C (g (pi:E))) * (X - C (g (g (pi:E)))) := by
  have hgen := CubicDifferent.field_adjoin_eq_top_of_integer_adjoin_eq_top F E pi
    (algebra_adjoin_uniformizer_eq_top_of_residueDegree_eq_one F E hres pi hpi)
  have hg1 := moves_uniformizer F E hres pi hpi g hg
  have hg2 : g (g (pi:E)) ≠ (pi:E) := by
    intro he
    apply hg1
    calc
      g (pi:E) = g (g (g (pi:E))) := congrArg g he.symm
      _ = (g^3) (pi:E) := by rw [pow_succ, pow_two, AlgEquiv.mul_apply, AlgEquiv.mul_apply]
      _ = (pi:E) := by rw [cube F E hdeg, AlgEquiv.one_apply]
  refine split_three E _ ((minpoly.monic (Algebra.IsIntegral.isIntegral (pi:E))).map _)
    ?_ _ _ _ hg1 hg2 (g.injective.ne hg1) ?_ ?_ ?_
  · rw [natDegree_map, CubicDifferent.minpoly_natDegree_eq_three F E _ hgen hdeg]
  · rw [IsRoot, eval_map_algebraMap, minpoly.aeval]
  · rw [IsRoot, eval_map_algebraMap, aeval_algHom_apply, minpoly.aeval, map_zero]
  · rw [IsRoot, eval_map_algebraMap, aeval_algHom_apply, aeval_algHom_apply, minpoly.aeval,
      map_zero, map_zero]

theorem derivative :
    aeval (pi:E) (Polynomial.derivative (minpoly F (pi:E))) =
      ((pi:E) - g (pi:E)) * ((pi:E) - g (g (pi:E))) := by
  rw [← eval_map_algebraMap, ← derivative_map, factorization F E hdeg hres pi hpi g hg]
  simp [derivative_mul]

/-- The two factors of the derivative have the same order by conjugation. -/
private theorem derivative_order :
    ord E (aeval (pi:E) (Polynomial.derivative (minpoly F (pi:E)))) =
      ord E (g (pi:E) - (pi:E)) + ord E (g (pi:E) - (pi:E)) := by
  have hg3 : g (g (g (pi:E))) = (pi:E) := by
    rw [← AlgEquiv.mul_apply, ← AlgEquiv.mul_apply, ← pow_two, ← pow_succ,
      cube F E hdeg, AlgEquiv.one_apply]
  have ho := ord_galoisConjugate F E g ((pi:E) - g (g (pi:E)))
  rw [map_sub, hg3] at ho
  rw [derivative F E hdeg hres pi hpi g hg, ord_mul, ← ho,
    ← ord_neg E ((pi:E) - g (pi:E)), neg_sub]

/-- The displacement of the uniformizer quotient has positive order
`b`, and the different has exponent `2*b+2`. -/
theorem exists_break [CharP (ResidueField F) 3] :
    ∃ b : ℕ, 0 < b ∧
      ord E (g (pi:E) / (pi:E) - 1) = ((b:ℤ) : WithTop ℤ) ∧
      ord E (aeval (pi:E) (Polynomial.derivative (minpoly F (pi:E)))) =
        ((2*(b:ℤ)+2 : ℤ) : WithTop ℤ) := by
  obtain ⟨w, hw, hd⟩ :=
    CubicWildDifferent.exists_w F E hdeg hres (ringChar.eq _ 3) pi hpi
  have hne := sub_ne_zero.mpr (moves_uniformizer F E hres pi hpi g hg)
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp ((ord_ne_top_iff E).mpr hne)
  rw [derivative_order F E hdeg hres pi hpi g hg, ← hn, ← WithTop.coe_add,
    ← WithTop.coe_ofNat, ← WithTop.coe_add, WithTop.coe_eq_coe] at hd
  refine ⟨(n-1).toNat, by omega, ?_, ?_⟩
  · rw [div_sub_one hpi.ne_zero, ord_div, ord_uniformizer E hpi, ← hn,
      ← WithTop.coe_one, ← WithTop.LinearOrderedAddCommGroup.coe_sub, WithTop.coe_eq_coe]
    omega
  · rw [derivative_order F E hdeg hres pi hpi g hg, ← hn, ← WithTop.coe_add,
      WithTop.coe_eq_coe]
    omega

end GL3LLC.CyclicCubicDerivative
