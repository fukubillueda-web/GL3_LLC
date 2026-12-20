import GL3LLC.CyclicBreakDifferent
import GL3LLC.CyclicWildConductor

/-!
# Inertia and the residue degree of a cubic quotient

Inertia fixes all Teichmüller lifts and acts trivially modulo the maximal
ideal. Conversely, the valuation of the reciprocity map detects inertia.
When the residue degree is one, the norm realizes every valuation, so
inertia cannot be contained in the kernel of a nontrivial cubic quotient.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.LocalWeil

variable (T M : Type) [Field T] [Field M]
  [ValuativeRel T] [TopologicalSpace T] [IsNonarchimedeanLocalField T]
  [ValuativeRel M] [TopologicalSpace M] [IsNonarchimedeanLocalField M]
  [Algebra T M] [ValuativeExtension T M] [Module.Finite T M] [IsGalois T M]
  (hdeg : Module.finrank T M = 3)

omit [Module.Finite T M] in
/-- Inertia fixes each Teichmüller representative in a finite Galois extension. -/
theorem inertia_fixes_teichmuller (g : W T) (hg : g ∈ inertia T) (a : ResidueField M) :
    projection T M (galoisEmbedding T M) g (teichmuller M a : M) = (teichmuller M a : M) := by
  by_cases ha : a = 0
  · simp [ha]
  letI := residueFieldFintype M
  have hp : residueCharacteristic T ∣ residueCard M := by
    rw [← residueCharacteristic_extension_eq T M]
    letI : Fact (Nat.Prime (ringChar (ResidueField M))) :=
      ⟨CharP.prime_ringChar (ResidueField M)⟩
    exact (prime_dvd_char_iff_dvd_card (R := ResidueField M)
      (ringChar (ResidueField M))).mp (dvd_refl _)
  apply (galoisEmbedding T M).injective
  refine (projection_apply T M (galoisEmbedding T M) g (teichmuller M a : M)).trans ?_
  apply ((mem_inertia T g).mp hg).1
  refine ⟨residueCard M - 1, Nat.Coprime.of_dvd_right hp
    ((Nat.coprime_self_sub_left (one_lt_residueCard M).le).mpr (Nat.coprime_one_left _)), ?_⟩
  have he : a ^ (residueCard M - 1) = 1 := FiniteField.pow_card_sub_one_eq_one _ ha
  rw [← map_pow, ← Subring.coe_pow, ← map_pow, he, map_one, Subring.coe_one, map_one]

/-- The finite projection of an inertia element belongs to the zeroth lower group. -/
theorem projection_mem_lower_zero (g : W T) (hg : g ∈ inertia T) :
    projection T M (galoisEmbedding T M) g ∈ lowerSet T M 0 := by
  let σ := projection T M (galoisEmbedding T M) g
  intro x
  let a := teichmuller M (residueMap M x)
  have ha : (x : M) - (a : M) ∈ lattice M 1 :=
    (residueMap_eq_residueMap_iff M x a).mp (residueMap_teichmuller M _).symm
  have hb : σ ((x : M) - (a : M)) ∈ lattice M 1 := by
    rw [mem_lattice, ord_galoisConjugate T M]
    exact ha
  have hσ : σ (a : M) = (a : M) := inertia_fixes_teichmuller T M g hg _
  rw [map_sub, hσ] at hb
  have h := (lattice M 1).sub_mem hb ha
  rw [sub_sub_sub_cancel_right] at h
  exact h

include hdeg in
theorem cubic_ramified_of_inertia [CharP (ResidueField T) 3]
    (g : W T) (hg : g ∈ inertia T) (hne : g ∉ (inclusion T M).range) :
    residueDegree T M = 1 := by
  rw [inclusion_range_eq_ker, MonoidHom.mem_ker] at hne
  exact cubic_lower_residueDegree T M hdeg 0
    ⟨_, projection_mem_lower_zero T M g hg, hne⟩

private noncomputable def recVal : W T →* Multiplicative ℤ where
  toFun g := Multiplicative.ofAdd (unitOrder T (recMap T g))
  map_one' := by
    apply Multiplicative.toAdd.injective
    change unitOrder T (recMap T 1) = 0
    apply WithTop.coe_injective
    rw [← ord_coe_eq_unitOrder, map_one, Units.val_one, ord_one, WithTop.coe_zero]
  map_mul' g h := by
    apply Multiplicative.toAdd.injective
    change unitOrder T (recMap T (g*h)) = unitOrder T (recMap T g) + unitOrder T (recMap T h)
    apply WithTop.coe_injective
    rw [WithTop.coe_add, ← ord_coe_eq_unitOrder, ← ord_coe_eq_unitOrder,
      ← ord_coe_eq_unitOrder, map_mul, Units.val_mul, ord_mul]

private theorem recVal_one_iff (g : W T) :
    recVal T g = 1 ↔ recMap T g ∈ unitGroup T := by
  rw [mem_unitGroup_iff_ord_eq_zero, ord_coe_eq_unitOrder, WithTop.coe_eq_zero]
  exact Multiplicative.ofAdd.injective.eq_iff

private theorem recVal_surjective : Function.Surjective (recVal T) := by
  intro k
  obtain ⟨x, hx⟩ := exists_ord_eq T k.toAdd
  have hne : x ≠ 0 := (ord_ne_top_iff T).mp (by rw [hx]; exact WithTop.coe_ne_top)
  obtain ⟨g, hg⟩ := (reciprocity T).1 (Units.mk0 x hne)
  refine ⟨g, Multiplicative.toAdd.injective ?_⟩
  change unitOrder T (recMap T g) = k.toAdd
  apply WithTop.coe_injective
  rw [← ord_coe_eq_unitOrder, hg]
  exact hx

/-- The valuation of reciprocity detects inertia, without a choice of sign
for the image of Frobenius. -/
theorem mem_inertia_iff_recMap_mem_unitGroup (g : W T) :
    g ∈ inertia T ↔ recMap T g ∈ unitGroup T := by
  refine ⟨recMap_mem_unitGroup_of_mem_inertia T g, fun hg => ?_⟩
  obtain ⟨t, ht⟩ := (frobenius_degree T).1
  have hval (s : W T) : ∃ n : ℤ, ∃ h ∈ inertia T, s = t ^ n * h ∧
      recVal T s = recVal T t ^ n := by
    obtain ⟨n, h, hh, rfl⟩ := exists_zpow_mul_inertia T t ht s
    refine ⟨n, h, hh, rfl, ?_⟩
    rw [map_mul, map_zpow, (recVal_one_iff T h).mpr
      (recMap_mem_unitGroup_of_mem_inertia T h hh), mul_one]
  have ht' : (recVal T t).toAdd ≠ 0 := by
    intro hz
    obtain ⟨s, hs⟩ := recVal_surjective T (Multiplicative.ofAdd 1)
    obtain ⟨n, _, _, _, he⟩ := hval s
    have h1 : recVal T t = 1 := Multiplicative.toAdd.injective hz
    rw [hs, h1, one_zpow] at he
    exact one_ne_zero (congrArg Multiplicative.toAdd he : (1 : ℤ) = 0)
  obtain ⟨n, h, hh, he, hs⟩ := hval g
  rw [(recVal_one_iff T g).mpr hg] at hs
  have hz : n • (recVal T t).toAdd = (0 : ℤ) := congrArg Multiplicative.toAdd hs.symm
  rw [zsmul_eq_mul, Int.cast_id] at hz
  rw [he, (mul_eq_zero.mp hz).resolve_right ht', zpow_zero, one_mul]
  exact hh

include hdeg in
/-- A cubic quotient on which inertia acts trivially has residue degree three. -/
theorem cubic_unramified_of_inertia (h : inertia T ≤ (inclusion T M).range) :
    residueDegree T M = 3 := by
  have hdiv : residueDegree T M ∣ 3 := by
    rw [← hdeg, finrank_eq_ramificationIndex_mul_residueDegree T M]
    exact dvd_mul_left _ _
  rcases (Nat.dvd_prime Nat.prime_three).mp hdiv with hres | hres
  · have htop : (inclusion T M).range = ⊤ := by
      apply top_unique
      intro g _
      obtain ⟨s, hs⟩ := recVal_surjective M (recVal T g)
      have he : recVal T (inclusion T M s) = recVal T g := by
        rw [← hs]
        apply Multiplicative.toAdd.injective
        change unitOrder T (recMap T (inclusion T M s)) = unitOrder M (recMap M s)
        apply WithTop.coe_injective
        rw [← ord_coe_eq_unitOrder, ← ord_coe_eq_unitOrder, recMap_inclusion, coe_normUnits,
          ord_norm, hres, one_nsmul]
      have hgi : g * (inclusion T M s)⁻¹ ∈ inertia T := by
        rw [mem_inertia_iff_recMap_mem_unitGroup, ← recVal_one_iff, map_mul, map_inv, he,
          mul_inv_cancel]
      have hprod := (inclusion T M).range.mul_mem (h hgi) (show inclusion T M s ∈ _ from ⟨s, rfl⟩)
      rwa [inv_mul_cancel_right] at hprod
    have hind := (Subgroup.index_eq_one.mpr htop)
    rw [inclusion_range_index, hdeg] at hind
    contradiction
  · exact hres

end GL3LLC.LocalWeil
