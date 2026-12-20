import GL3LLC.LocalWeilFiniteInertia
import GL3LLC.MonomialTwist
import GL3LLC.CyclicRestriction

/-!
# Frobenius powers in irreducible Weil representations

Conjugation by a Frobenius lift permutes the finite inertia image.
Some positive power therefore centralizes the whole representation, and
irreducibility makes this power scalar. Finite order of the determinant
then forces the whole representation to have finite image.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.LocalWeil

open CubicInductionConstant

variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] (V : FDRep ℂ (W F))

/-- Two powers of `t` act identically by conjugation on the finite inertia
image. The difference of the exponents centralizes that image. -/
private theorem exists_pow_commute_inertia (hV : smooth F V) (t : W F) :
    ∃ r : ℕ, 0 < r ∧ ∀ h ∈ inertia F, Commute (V.ρ (t ^ r)) (V.ρ h) := by
  let J := V.ρ '' (inertia F : Set (W F))
  haveI : Finite J := finite_inertia_image F V hV
  have hmem (n : ℕ) (x : J) : V.ρ (t ^ n) * x.val * V.ρ ((t ^ n)⁻¹) ∈ J := by
    obtain ⟨h, hh, hx⟩ := x.property
    rw [← hx, ← map_mul, ← map_mul]
    exact ⟨_, (inertia_normal F).conj_mem h hh _, rfl⟩
  let f (n : ℕ) (x : J) : J := ⟨_, hmem n x⟩
  obtain ⟨i, j, hij, heq⟩ := Set.finite_univ.exists_lt_map_eq_of_forall_mem
    (f := f) (fun _ => Set.mem_univ _)
  refine ⟨j - i, Nat.sub_pos_of_lt hij, fun h hh => ?_⟩
  have hc : V.ρ (t ^ i * h * (t ^ i)⁻¹) = V.ρ (t ^ j * h * (t ^ j)⁻¹) := by
    simp only [map_mul]
    exact congrArg Subtype.val (congrFun heq ⟨_, ⟨h, hh, rfl⟩⟩)
  have h' := congrArg (fun A => V.ρ ((t ^ i)⁻¹) * A * V.ρ (t ^ j)) hc
  have hpow : (t ^ i)⁻¹ * t ^ j = t ^ (j - i) :=
    inv_mul_eq_iff_eq_mul.mpr (pow_mul_pow_sub t hij.le).symm
  simp only [← map_mul, mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one, hpow] at h'
  rw [← mul_assoc, hpow, map_mul, map_mul] at h'
  exact h'.symm

/-- A positive power of a Frobenius lift acts by a nonzero scalar. -/
theorem exists_frobenius_scalar_pow (hV : smooth F V) (hirr : Irreducible F V)
    (t : W F) (ht : t ∈ frobeniusLifts F) :
    ∃ r : ℕ, 0 < r ∧ ∃ z : ℂˣ, V.ρ t ^ r = (z : ℂ) • (1 : Module.End ℂ V) := by
  obtain ⟨r, hr, hc⟩ := exists_pow_commute_inertia F V hV t
  refine ⟨r, hr, ?_⟩
  rw [← map_pow]
  letI : Nontrivial V := Module.finrank_pos_iff.mp hirr.2
  have hcomm (g : W F) : Commute (V.ρ (t ^ r)) (V.ρ g) := by
    obtain ⟨k, h, hh, rfl⟩ := exists_zpow_mul_inertia F t ht g
    rw [map_mul]
    exact ((((Commute.refl t).pow_left r).zpow_right k).map V.ρ).mul_right (hc h hh)
  obtain ⟨z, he⟩ := CyclicRestriction.scalar_of_commuting V hirr.1 (V.ρ (t ^ r)) hcomm
  have hn : z ≠ 0 := by
    intro hzero
    rw [hzero, zero_smul] at he
    exact ((Group.isUnit (t ^ r)).map V.ρ).ne_zero he
  exact ⟨Units.mk0 z hn, he⟩

/-- Finite order on Frobenius and finite inertia image give finite image. -/
theorem finite_image_of_frobenius_pow (hV : smooth F V)
    (t : W F) (ht : t ∈ frobeniusLifts F) (r : ℕ) (hr : 0 < r) (he : V.ρ t ^ r = 1) :
    Set.Finite (Set.range V.ρ) := by
  have hfin : IsOfFinOrder (V.ρ.toHomUnits t) :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨r, hr, Units.ext he⟩
  have hpow := hfin.finite_zpowers.image Units.val
  apply (hpow.mul (finite_inertia_image F V hV)).subset
  rintro _ ⟨g, rfl⟩
  obtain ⟨k, h, hh, rfl⟩ := exists_zpow_mul_inertia F t ht g
  refine ⟨V.ρ (t ^ k), ?_, V.ρ h, ⟨h, hh, rfl⟩, (map_mul _ _ _).symm⟩
  exact ⟨V.ρ.toHomUnits (t ^ k), Subgroup.mem_zpowers_iff.mpr ⟨k, (map_zpow _ _ _).symm⟩, rfl⟩

/-- If the determinant has finite order, the scalar in the Frobenius
power has finite order as well. -/
theorem finite_image_of_finite_determinant_of_lift (hV : smooth F V)
    (hirr : Irreducible F V) (t : W F) (ht : t ∈ frobeniusLifts F)
    (hdet : ∃ n : ℕ, 0 < n ∧ (determinantCharacter V) ^ n = 1) :
    Set.Finite (Set.range V.ρ) := by
  obtain ⟨r, hr, z, he⟩ := exists_frobenius_scalar_pow F V hV hirr t ht
  obtain ⟨n, hn, hdet⟩ := hdet
  have hz : (z : ℂ) ^ (Module.finrank ℂ V * n) = 1 := by
    have hd := DFunLike.congr_fun hdet (t ^ r)
    rw [MonoidHom.pow_apply] at hd
    have hc : LinearMap.det (V.ρ (t ^ r)) ^ n = 1 := congrArg Units.val hd
    rw [map_pow V.ρ, he, LinearMap.det_smul, map_one, mul_one, ← pow_mul] at hc
    exact hc
  apply finite_image_of_frobenius_pow F V hV t ht (r * (Module.finrank ℂ V * n))
    (Nat.mul_pos hr (Nat.mul_pos hirr.2 hn))
  rw [pow_mul, he, smul_pow, hz, one_pow, one_smul]

/-- An irreducible smooth Weil representation with finite-order
determinant has finite image. -/
theorem finite_image_of_finite_determinant (hV : smooth F V) (hirr : Irreducible F V)
    (hdet : ∃ n : ℕ, 0 < n ∧ (determinantCharacter V) ^ n = 1) :
    Set.Finite (Set.range V.ρ) := by
  by_cases h : (frobeniusLifts F).Nonempty
  · obtain ⟨t, ht⟩ := h
    exact finite_image_of_finite_determinant_of_lift F V hV hirr t ht hdet
  apply (finite_inertia_image F V hV).subset
  rintro _ ⟨g, rfl⟩
  have hg : g ∈ Subgroup.closure (frobeniusLifts F) := by
    rw [closure_frobeniusLifts]
    exact Subgroup.mem_top _
  rw [Set.not_nonempty_iff_eq_empty.mp h, Subgroup.closure_empty, Subgroup.mem_bot] at hg
  exact ⟨g, hg.symm ▸ (inertia F).one_mem, rfl⟩

end GL3LLC.LocalWeil
