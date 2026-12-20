import LanglandsFirstMainLemma.Ramification.NormFiltration

/-!
# Galois descent of the last nontrivial character layer

For degree prime to three, the degree itself is its inverse modulo
three. Raising the restricted character to that power gives a global
continuous extension whose norm pullback agrees on the specified layer.
This works for a noncommutative Galois group as well.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.TameLoweringLayer

variable (F T : Type) [Field F] [Field T]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel T] [TopologicalSpace T] [IsNonarchimedeanLocalField T]
  [Algebra F T] [ValuativeExtension F T]

local notation "e" => ramificationIndex F T
local notation "ι" => Units.map (RingHom.toMonoidHom (algebraMap F T))

private theorem layer_iff (d : ℕ) (hd : 0 < d) (u : Fˣ) :
    u ∈ unitFiltration F d ↔ ((d:ℤ):WithTop ℤ) ≤ ord F ((u:F)-1) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  rw [mem_unitFiltration_succ_iff_sub_mem_lattice, mem_lattice]

/-- Scalar extension reflects the scaled unit layer. -/
theorem scalar_mem (d : ℕ) (hd : 0 < d) (u : Fˣ) :
    ι u ∈ unitFiltration T (e*d) ↔ u ∈ unitFiltration F d := by
  have he := ramificationIndex_pos F T
  rw [layer_iff T _ (Nat.mul_pos he hd), layer_iff F _ hd]
  change _ ≤ ord T (algebraMap F T (u:F)-1) ↔ _
  rw [← map_one (algebraMap F T), ← map_sub, ord_algebraMap, Nat.cast_mul,
    ← nsmul_eq_mul, WithTop.coe_nsmul]
  refine ⟨fun h => ?_, fun h => nsmul_le_nsmul_right h _⟩
  by_contra! hlt
  obtain ⟨z,hz⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt (hlt.trans_le le_top))
  rw [← hz, ← WithTop.coe_nsmul, ← WithTop.coe_nsmul, WithTop.coe_le_coe,
    nsmul_le_nsmul_iff_right he.ne'] at h
  exact hlt.not_ge (hz ▸ WithTop.coe_le_coe.mpr h)

private theorem cube_mem (hchar : residueCharacteristic F = 3) (d : ℕ)
    (hd : 0 < d) (u : Fˣ) (hu : u ∈ unitFiltration F d) :
    u^3 ∈ unitFiltration F (d+1) := by
  have h3 : (3 : F) ∈ lattice F 1 := by
    have h := (residueMap_eq_zero_iff F ((3 : ℕ) : ringOfIntegers F)).mp
      (by rw [map_natCast, ringChar.spec]; change residueCharacteristic F ∣ 3; rw [hchar])
    rwa [Subring.coe_natCast, Nat.cast_three] at h
  have hx : (u:F)-1 ∈ lattice F (d:ℤ) := (layer_iff F d hd u).mp hu
  have h0 : (u:F) ∈ lattice F 0 := by
    rw [mem_lattice, (mem_unitGroup_iff_ord_eq_zero F _).mp (unitFiltration_le_unitGroup F _ hu)]
    simp
  have ha : ((u:F)-1)^2 + 3*(u:F) ∈ lattice F 1 := by
    rw [pow_two]
    exact add_mem_lattice F (lattice_antitone F (by omega) (mul_mem_lattice F hx hx))
      (mul_mem_lattice F h3 h0)
  rw [mem_unitFiltration_succ_iff_sub_mem_lattice, Units.val_pow_eq_pow_val,
    show (u:F)^3 - 1 = ((u:F)-1) * (((u:F)-1)^2 + 3*(u:F)) by ring]
  push_cast
  exact mul_mem_lattice F hx ha

variable [Module.Finite F T] [IsGalois F T]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel T] [TopologicalSpace T] [IsNonarchimedeanLocalField T]
  [ValuativeExtension F T] in
theorem norm_product (u : Tˣ) :
    ι (normUnits F T u) = ∏ g : T ≃ₐ[F] T, Units.map g.toMonoidHom u := by
  apply Units.ext
  change algebraMap F T (normUnits F T u : F) =
    Units.coeHom T (∏ g : T ≃ₐ[F] T, Units.map g.toMonoidHom u)
  rw [coe_normUnits, norm_apply, Algebra.norm_eq_prod_automorphisms, map_prod]
  rfl

/-- The norm of a unit on the scaled layer lies on the corresponding base layer. -/
theorem norm_mem (d : ℕ) (hd : 0 < d) (u : Tˣ) (hu : u ∈ unitFiltration T (e*d)) :
    normUnits F T u ∈ unitFiltration F d := by
  rw [← scalar_mem F T d hd, norm_product]
  apply Subgroup.prod_mem
  intro g _
  have h := layer_iff T _ (Nat.mul_pos (ramificationIndex_pos F T) hd)
  rw [h] at hu ⊢
  change _ ≤ ord T (g (u:T)-1)
  rw [← map_one g, ← map_sub, ord_galoisConjugate F T]
  exact hu

private theorem degree_square (n : ℕ) (hn : ¬ 3 ∣ n) (z : ℂˣ) (hz : z^3 = 1) :
    (z^n)^n = z := by
  have hm : n*n % 3 = 1 := by
    rcases show n % 3 = 1 ∨ n % 3 = 2 by omega with h | h <;>
      rw [Nat.mul_mod, h]
  have he := Nat.mod_add_div (n*n) 3
  rw [hm] at he
  rw [← pow_mul, ← he, pow_add, pow_mul, hz, one_pow, pow_one, mul_one]

/-- Descend a Galois invariant character on the last nontrivial layer of a
tame extension of degree prime to three, retaining the exact conductor. -/
theorem descend (hchar : residueCharacteristic F = 3) (ht : ¬ 3 ∣ Module.finrank F T)
    (d : ℕ) (hd : 0 < d) (η : ContinuousQuasiChar T)
    (hη : IsMultiplicativeConductor T η (e*d+1))
    (hinv : ∀ g : T ≃ₐ[F] T, ∀ u ∈ unitFiltration T (e*d), η (Units.map g.toMonoidHom u) = η u) :
    ∃ χ : ContinuousQuasiChar F, IsMultiplicativeConductor F χ (d+1) ∧
      ∀ u ∈ unitFiltration T (e*d), χ (normUnits F T u) = η u := by
  let n := Module.finrank F T
  let χ : ContinuousQuasiChar F :=
    (η.comp ⟨ι, Units.continuous_map (LanglandsFirstMainLemma.continuous_algebraMap F T)⟩)^n
  have hval (t : Fˣ) : χ t = η (ι t)^n := ContinuousQuasiChar.pow_apply _ _ _
  have he := ramificationIndex_pos F T
  have hcharT : residueCharacteristic T = 3 := by
    letI := (extensionResidueMap F T).toAlgebra
    exact (Algebra.ringChar_eq (ResidueField F) (ResidueField T)).symm.trans hchar
  have htop (u : Tˣ) (hu : u ∈ unitFiltration T (e*d)) : χ (normUnits F T u) = η u := by
    have hcube : η u^3 = 1 := by
      rw [← map_pow]
      exact hη.trivial _ (cube_mem T hcharT _ (Nat.mul_pos he hd) u hu)
    have hprod : η (ι (normUnits F T u)) = η u^n := by
      rw [norm_product, map_prod]
      simp only [fun g => hinv g u hu, Finset.prod_const, Finset.card_univ,
        ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, n]
    rw [hval, hprod]
    exact degree_square n ht _ hcube
  refine ⟨χ, IsMultiplicativeConductor.of_succ_boundary ?_ ?_, htop⟩
  · intro u hu
    have hm : ι u ∈ unitFiltration T (e*d+1) := unitFiltration_antitone T
      (show e*d+1 ≤ e*(d+1) by rw [Nat.mul_succ]; omega)
      ((scalar_mem F T _ (by omega) u).mpr hu)
    rw [hval, hη.trivial _ hm, one_pow]
  · intro h
    obtain ⟨u, hu, hne⟩ := hη.exists_ne_one_of_lt (Nat.lt_succ_self _)
    exact hne ((htop u hu).symm.trans (h _ (norm_mem F T d hd u hu)))

end GL3LLC.TameLoweringLayer
