import GL3LLC.WeilPermutationBound
import GL3LLC.CyclicCubicVariation

/-!
# The different of a cubic Galois extension from its lower break

A nontrivial lower ramification group is the full cubic group. The norm
therefore reduces to the cube map, forcing residue degree one by surjectivity
of Frobenius. Subtracting a base representative from each integer identifies
the last nontrivial lower index with the displacement of a uniformizer.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.LocalWeil

open scoped Classical

variable (T M : Type) [Field T] [Field M]
  [ValuativeRel T] [TopologicalSpace T] [IsNonarchimedeanLocalField T]
  [ValuativeRel M] [TopologicalSpace M] [IsNonarchimedeanLocalField M]
  [Algebra T M] [ValuativeExtension T M] [Module.Finite T M] [IsGalois T M]
  [CharP (ResidueField T) 3]
  (hdeg : Module.finrank T M = 3) (b : ℕ)
  (hnontriv : ∃ g ∈ lowerSet T M b, g ≠ 1)
  (htriv : ∀ g ∈ lowerSet T M (b + 1), g = 1)

omit [CharP (ResidueField T) 3] in
include hdeg hnontriv in
/-- A nonidentity element of a cubic Galois group generates the group, so
the whole group acts trivially modulo the specified power. -/
private theorem cubic_lower_all (σ : M ≃ₐ[T] M) : σ ∈ lowerSet T M b := by
  obtain ⟨g, hg, hne⟩ := hnontriv
  have hcard : Nat.card (M ≃ₐ[T] M) = 3 := (IsGalois.card_aut_eq_finrank T M).trans hdeg
  have hσ : σ ∈ Submonoid.powers g := mem_powers_of_prime_card hcard hne
  obtain ⟨n, rfl⟩ := (Submonoid.mem_powers_iff _ _).mp hσ
  clear hσ
  intro x
  induction n with
  | zero => simp
  | succ n ih =>
    have hs : (g ^ n) (g (x : M) - (x : M)) ∈ lattice M ((b : ℤ) + 1) := by
      rw [mem_lattice, ord_galoisConjugate T M]
      exact hg x
    rw [map_sub] at hs
    rw [pow_succ, AlgEquiv.mul_apply]
    simpa only [sub_add_sub_cancel] using add_mem_lattice M hs ih

omit [CharP (ResidueField T) 3] in
include hdeg hnontriv in
private theorem cubic_lower_norm (x : ringOfIntegers M) :
    extensionResidueMap T M (residueMap T (integralNorm T M x)) = residueMap M x ^ 3 := by
  let y (σ : M ≃ₐ[T] M) : ringOfIntegers M :=
    ⟨σ (x : M), (ord_nonneg_iff_mem_integer M _).mp (by
      rw [ord_galoisConjugate T M]
      exact (ord_nonneg_iff_mem_integer M _).mpr x.property)⟩
  have hy (σ : M ≃ₐ[T] M) : residueMap M (y σ) = residueMap M x :=
    (residueMap_eq_residueMap_iff M _ _).mpr (lattice_antitone M (by omega :
      (1 : ℤ) ≤ b + 1) (cubic_lower_all T M hdeg b hnontriv σ x))
  have hp : algebraMap (ringOfIntegers T) (ringOfIntegers M) (integralNorm T M x) =
      ∏ σ, y σ := by
    apply Subtype.ext
    change algebraMap T M (integralNorm T M x : T) = (ringOfIntegers M).subtype (∏ σ, y σ)
    rw [coe_integralNorm, norm_apply, Algebra.norm_eq_prod_automorphisms, map_prod]
    rfl
  have hc : Fintype.card (M ≃ₐ[T] M) = 3 := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, hdeg]
  refine (Valuation.HasExtension.algebraMap_residue_eq_residue_algebraMap
    (ValuativeRel.valuation T) (ValuativeRel.valuation M) (integralNorm T M x)).trans ?_
  change residueMap M (algebraMap (ringOfIntegers T) (ringOfIntegers M) (integralNorm T M x)) = _
  simp only [hp, map_prod, hy, Finset.prod_const, Finset.card_univ, hc]

include hdeg hnontriv in
/-- Frobenius on the upper residue field is surjective. Since it agrees
with reduction of the norm, all residues come from the base. -/
theorem cubic_lower_residueDegree : residueDegree T M = 1 := by
  letI : CharP (ResidueField M) 3 :=
    CharP.of_ringHom_of_ne_zero (extensionResidueMap T M) 3 (by decide)
  rw [residueDegree_eq_finrank_residueField]
  apply (finrank_eq_one_iff_of_nonzero' (1 : ResidueField M) one_ne_zero).mpr
  intro w
  obtain ⟨z, rfl⟩ := (frobeniusEquiv (ResidueField M) 3).surjective w
  obtain ⟨x, rfl⟩ := residueMap_surjective M z
  refine ⟨residueMap T (integralNorm T M x), ?_⟩
  rw [Algebra.smul_def, mul_one]
  exact cubic_lower_norm T M hdeg b hnontriv x

include hdeg hnontriv htriv in
/-- For every uniformizer the derivative has order twice the last nontrivial
lower ramification index plus two. -/
theorem cubic_break_derivative (π : ringOfIntegers M)
    (hπ : (ValuativeRel.valuation M).IsUniformizer (π : M)) :
    ord M (Polynomial.aeval (π : M) (Polynomial.derivative (minpoly T (π : M)))) =
      ((2 * (b : ℤ) + 2 : ℤ) : WithTop ℤ) := by
  have hres := cubic_lower_residueDegree T M hdeg b hnontriv
  obtain ⟨g, hg, hne⟩ := hnontriv
  obtain ⟨k, hk, ho, hd⟩ := CyclicCubicDerivative.exists_break T M hdeg hres π hπ g hne
  have hlo : g (π : M) / (π : M) - 1 ∈ lattice M (b : ℤ) := by
    rw [div_sub_one hπ.ne_zero, div_mem_lattice_iff M _ _ 1 _ (ord_uniformizer M hπ), add_comm]
    exact hg π
  rw [mem_lattice, ho, WithTop.coe_le_coe] at hlo
  have hhi : k ≤ b := by
    by_contra! hlt
    apply hne
    apply htriv g
    intro x
    obtain ⟨a, ha⟩ :=
      exists_ringOfIntegers_sub_mem_maximalIdeal_of_residueDegree_eq_one T M hres x
    have hx : (x : M) - algebraMap T M (a : T) ∈ lattice M 1 :=
      (residueMap_eq_zero_iff M _).mp ((IsLocalRing.residue_eq_zero_iff _).mpr ha)
    have h := CyclicCubicVariation.difference T M hdeg hres π hπ g k hk ho hx
    rw [map_sub, g.commutes, sub_sub_sub_cancel_right] at h
    exact lattice_antitone M (by omega) h
  have hkb : k = b := by omega
  rwa [hkb] at hd

include hdeg in
/-- A cubic Galois extension with a positive lower break is totally
ramified, and the different exponent is determined by that break. -/
theorem cubic_break_different (b : ℕ) (_hb : 0 < b)
    (hnontriv : ∃ g ∈ lowerSet T M b, g ≠ 1)
    (htriv : ∀ g ∈ lowerSet T M (b + 1), g = 1) :
    residueDegree T M = 1 ∧ ∃ π : ringOfIntegers M,
      (ValuativeRel.valuation M).IsUniformizer (π : M) ∧
      ord M (Polynomial.aeval (π : M) (Polynomial.derivative (minpoly T (π : M)))) =
        ((2 * (b : ℤ) + 2 : ℤ) : WithTop ℤ) := by
  have hres := cubic_lower_residueDegree T M hdeg b hnontriv
  obtain ⟨π, hπ, _⟩ :=
    exists_uniformizer_and_algebra_adjoin_eq_top_of_residueDegree_eq_one T M hres
  exact ⟨hres, π, hπ, cubic_break_derivative T M hdeg b hnontriv htriv π hπ⟩

end GL3LLC.LocalWeil
