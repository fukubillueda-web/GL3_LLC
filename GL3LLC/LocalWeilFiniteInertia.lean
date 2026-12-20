import GL3LLC.LocalWeilInertia

/-!
# The inertia image and the Frobenius quotient

A smooth representation on inertia is determined by the values of the
automorphism on a fixed finite set of algebraic elements. Modulo inertia
all Frobenius lifts agree, so any one of them generates the quotient.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.LocalWeil

variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- A smooth Weil representation has finite image on inertia. -/
theorem finite_inertia_image (V : FDRep ℂ (W F)) (hV : smooth F V) :
    Set.Finite (V.ρ '' (inertia F : Set (W F))) := by
  classical
  obtain ⟨S, hS⟩ := hV
  let J := V.ρ '' (inertia F : Set (W F))
  have hrep (x : J) : ∃ g ∈ inertia F, V.ρ g = x.val := x.property
  choose g hg hρ using hrep
  let T (z : S) := ((minpoly F z.val).aroots (AlgebraicClosure F)).toFinset
  have hT (x : J) (z : S) : (g x).val z.val ∈ T z := by
    apply Multiset.mem_toFinset.mpr
    apply Polynomial.mem_aroots.mpr
    refine ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral _), ?_⟩
    rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
  let f (x : J) (z : S) : T z := ⟨_, hT x z⟩
  apply Set.finite_coe_iff.mp
  apply Finite.of_injective f
  intro x y hxy
  have hsmall : small F S ((g x)⁻¹ * g y) := by
    have hi := (inertia F).mul_mem ((inertia F).inv_mem (hg x)) (hg y)
    refine ⟨((mem_inertia F _).mp hi).1, fun z hz => ?_⟩
    change (g x).val.symm ((g y).val z) = z
    apply (g x).val.symm_apply_eq.mpr
    exact congrArg Subtype.val (congrFun hxy ⟨z, hz⟩).symm
  have heq := congrArg (fun u => V.ρ (g x) * u) (hS _ hsmall)
  rw [← map_mul, mul_inv_cancel_left, mul_one, hρ, hρ] at heq
  exact Subtype.ext heq.symm

/-- A fixed Frobenius lift and inertia generate the Weil group. -/
theorem exists_zpow_mul_inertia (t : W F) (ht : t ∈ frobeniusLifts F) (g : W F) :
    ∃ z : ℤ, ∃ h ∈ inertia F, g = t ^ z * h := by
  let q := QuotientGroup.mk' (inertia F)
  have hle : Subgroup.closure (frobeniusLifts F) ≤ (Subgroup.zpowers (q t)).comap q := by
    apply (Subgroup.closure_le _).mpr
    intro s hs
    have heq : q t = q s := QuotientGroup.eq.mpr (inv_mul_mem_inertia F ht hs)
    exact Subgroup.mem_comap.mpr (heq ▸ Subgroup.mem_zpowers (q t))
  rw [closure_frobeniusLifts] at hle
  have hq : q g ∈ Subgroup.zpowers (q t) := hle (Subgroup.mem_top g)
  obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp hq
  rw [← map_zpow] at hz
  exact ⟨z, (t ^ z)⁻¹ * g, QuotientGroup.eq.mp hz, (mul_inv_cancel_left _ _).symm⟩

end GL3LLC.LocalWeil
