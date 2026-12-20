import GL3LLC.TameNormCoefficient
import GL3LLC.IwahoriDeterminantPhase

/-!
# Norm pullback at half depth over a finite separable extension

Extend each embedding into the local normal closure to an automorphism.
The valuations of its conjugates give the elementary symmetric coefficient
bounds with the ramification index, even when the residue degree is not
one. At half depth every nonlinear term is trivial for the character.
The exact conductor over the extension then follows when the trace
character has conductor minus one.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.TameHighNorm

open TameNormCoefficient CubicEmbeddingRepresentation CubicNormalOverfield
open ArtinTraceCharacter IwahoriDeterminantPhase StationaryQuadraticConductor
open scoped CubicNormalOverfield

section Embeddings

open Polynomial

variable (F T L : Type) [Field F] [Field T] [Field L]
  [Algebra F T] [Algebra F L] [Algebra T L] [IsScalarTower F T L]
  [Module.Finite F T] [Algebra.IsSeparable F T] [Normal F L]

private theorem norm_product (x : T) :
    algebraMap F L (Algebra.norm F x) = ∏ σ : T →ₐ[F] L, σ x := by
  let ι := IsScalarTower.toAlgHom F L (AlgebraicClosure L)
  let f := fun σ : T →ₐ[F] L => ι.comp σ
  have hf : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card, card_embeddings_eq_finrank F T L,
      AlgHom.card F T (AlgebraicClosure L)]
    refine ⟨fun σ τ hστ => ?_, rfl⟩
    ext y
    exact ι.injective (DFunLike.congr_fun hστ y)
  apply (algebraMap L (AlgebraicClosure L)).injective
  rw [← IsScalarTower.algebraMap_apply, Algebra.norm_eq_prod_embeddings F (AlgebraicClosure L),
    map_prod]
  exact (Equiv.prod_comp (Equiv.ofBijective f hf)
    (fun σ : T →ₐ[F] AlgebraicClosure L => σ x)).symm

private theorem charpoly_product [Infinite F] (x : T) :
    (Algebra.lmul F T x).charpoly.map (algebraMap F L) =
      ∏ σ : T →ₐ[F] L, (X - C (σ x)) := by
  apply Polynomial.eq_of_infinite_eval_eq
  refine (Set.infinite_range_of_injective (algebraMap F L).injective).mono ?_
  rintro _ ⟨a, rfl⟩
  change eval (algebraMap F L a) ((Algebra.lmul F T x).charpoly.map (algebraMap F L)) =
    eval (algebraMap F L a) (∏ σ : T →ₐ[F] L, (X - C (σ x)))
  have hlin : algebraMap F (Module.End F T) a - Algebra.lmul F T x =
      Algebra.lmul F T (algebraMap F T a - x) := by
    ext y
    simp [Algebra.coe_lmul_eq_mul, Algebra.smul_def]
  rw [Polynomial.eval_map_apply, LinearMap.eval_charpoly, hlin, ← Algebra.norm_apply,
    norm_product F T L, Polynomial.eval_prod]
  simp

/-- The signed characteristic coefficient over the base maps to the
elementary symmetric function of all embeddings into a normal overfield. -/
theorem coefficient_eq_esymm [Infinite F] (i : ℕ) (x : T) :
    algebraMap F L (elementarySymmetric F T i x) =
      (Finset.univ.val.map (fun σ : T →ₐ[F] L => σ x)).esymm i := by
  let s := Finset.univ.val.map (fun σ : T →ₐ[F] L => σ x)
  have hcard : s.card = Module.finrank F T := by
    simp only [s, Multiset.card_map, Finset.card_val, Finset.card_univ,
      card_embeddings_eq_finrank F T L]
  change _ = s.esymm i
  by_cases hi : i ≤ Module.finrank F T
  · have he : (Algebra.lmul F T x).charpoly.map (algebraMap F L) =
        (s.map fun t => X - C t).prod := by
      rw [charpoly_product F T L]
      simp [s]
    have hc := congrArg (fun p : L[X] => p.coeff (Module.finrank F T - i)) he
    have hk : Module.finrank F T - i ≤ s.card := by omega
    rw [Polynomial.coeff_map, Multiset.prod_X_sub_C_coeff s hk, hcard, Nat.sub_sub_self hi] at hc
    rw [elementarySymmetric, if_pos hi, map_mul, map_pow, map_neg, map_one, hc,
      ← mul_assoc, ← pow_add, (Even.add_self i).neg_one_pow, one_mul]
  · rw [elementarySymmetric, if_neg hi, map_zero, Multiset.esymm,
      Multiset.powersetCard_eq_empty i (by omega)]
    rfl

end Embeddings

variable (F T : Type) [Field F] [Field T]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel T] [TopologicalSpace T] [IsNonarchimedeanLocalField T]
  [Algebra F T] [ValuativeExtension F T] [Module.Finite F T] [Algebra.IsSeparable F T]
  (e : ℕ) (he : ramificationIndex F T = e)

include he

/-- The coefficient estimate for arbitrary finite separable local extensions. -/
theorem coefficient_bound (x : T) (j : ℕ) (hx : x ∈ lattice T (j : ℤ))
    (i : ℕ) (hi : i ≤ Module.finrank F T) :
    elementarySymmetric F T i x ∈ lattice F (((i*j+e-1)/e : ℕ) : ℤ) := by
  letI : Infinite F := Infinite.of_injective (fun n : ℤ => (exists_ord_eq F n).choose) (by
    intro m n h
    exact WithTop.coe_injective ((exists_ord_eq F m).choose_spec.symm.trans
      ((congrArg (ord F) h).trans (exists_ord_eq F n).choose_spec)))
  let L := overfield F T
  let B : ClassicalTameConjugateInput F T L (T →ₐ[F] L) :=
    { degree := Module.finrank F T
      e := e
      ell := ramificationIndex T L
      e_pos := he ▸ ramificationIndex_pos F T
      ell_pos := ramificationIndex_pos T L
      coefficient := elementarySymmetric F T
      conjugate := fun y σ => σ y
      coefficient_eq_esymm := coefficient_eq_esymm F T L
      coefficient_scale := by
        intro a
        rw [IsScalarTower.algebraMap_apply F T L, ord_algebraMap, ord_algebraMap,
          he, mul_smul]
      conjugate_depth := by
        intro y r hy σ
        obtain ⟨g, rfl⟩ := exists_extension F T L σ
        change (((ramificationIndex T L : ℤ) * (r : ℤ) : ℤ) : WithTop ℤ) ≤
          ord L (g (algebraMap T L y))
        rw [ord_galoisConjugate F L, ord_algebraMap, ← nsmul_eq_mul, WithTop.coe_nsmul]
        exact nsmul_le_nsmul_right hy _ }
  exact classicalTame_coefficient_bound_nat B x j hx i hi

/-- At half depth the trace reaches the base half depth, while the
remaining terms of the norm reach the full conductor. -/
theorem norm_bounds (d : ℕ) (x : T) (hx : x ∈ lattice T ((e*d/2+1 : ℕ) : ℤ)) :
    Algebra.trace F T x ∈ lattice F ((d/2+1 : ℕ) : ℤ) ∧
    Algebra.norm F (1+x) - 1 - Algebra.trace F T x ∈ lattice F ((d+1 : ℕ) : ℤ) := by
  have hepos : 0 < e := he ▸ ramificationIndex_pos F T
  have hn : 1 ≤ Module.finrank F T := Module.finrank_pos
  have hc := coefficient_bound F T e he x _ hx
  constructor
  · have ht := hc 1 hn
    rw [elementarySymmetric_one, trace_apply] at ht
    apply lattice_antitone F _ ht
    apply Int.ofNat_le.mpr
    rw [Nat.le_div_iff_mul_le hepos, one_mul, add_mul, one_mul, mul_comm _ e]
    have h := Nat.mul_le_mul_left e (Nat.mul_div_le d 2)
    rw [← mul_assoc, mul_comm e 2, mul_assoc] at h
    omega
  · rw [← norm_apply, ← trace_apply, norm_one_add_eq_one_add_sum_elementarySymmetric,
      add_sub_cancel_left, show Module.finrank F T = Module.finrank F T - 1 + 1 by omega,
      Finset.sum_range_succ', elementarySymmetric_one, add_sub_cancel_right, mem_lattice]
    apply ord_sum F
    intro i hi
    rw [Finset.mem_range] at hi
    refine (WithTop.coe_le_coe.mpr (Int.ofNat_le.mpr ?_)).trans
      ((mem_lattice F).mp (hc (i+1+1) (by omega)))
    rw [Nat.le_div_iff_mul_le hepos, add_mul, one_mul, mul_comm d e]
    have hi' := Nat.mul_le_mul_right (e*d/2+1) (show 2 ≤ i+1+1 by omega)
    omega

variable [IsTopologicalRing F] [IsModuleTopology F T]
  (ψ : LocalAddCharData F) (hψT : (traceAddCharData F T ψ).conductor = -1)
  (ν : LocalQuasiCharData F) (d : ℕ) (hd : ν.conductor = d+1) (hdpos : 0 < d)
  (t : Fˣ) (hlin : TwistCoefficient F ψ ν (t : F))

include hd hlin

/-- At the half-depth layer, pullback by norm replaces the additive
character by its trace pullback without changing the coefficient. -/
theorem linearization (u : Tˣ) (hu : u ∈ unitFiltration T (e*d/2+1)) :
    ν.character.compNorm u = (traceAddCharData F T ψ).character
      (algebraMap F T (t : F) * ((u : T) - 1)) := by
  let x := (u : T) - 1
  have hx : x ∈ lattice T ((e*d/2+1 : ℕ) : ℤ) := unit_displacement_mem T (by omega) hu
  obtain ⟨htr, herr⟩ := norm_bounds F T e he d x hx
  let v := principalUnitOf F (d/2) (Algebra.trace F T x) htr
  have hv : v ∈ unitFiltration F (d/2+1) := principalUnitOf_mem F _ _ htr
  have hNu : (normUnits F T u : F) = Algebra.norm F (1+x) := by
    rw [coe_normUnits, norm_apply, show 1 + x = (u : T) by dsimp [x]; ring]
  have hNu0 : normUnits F T u ∈ unitGroup F := by
    rw [mem_unitGroup_iff_ord_eq_zero, coe_normUnits, norm_apply, ord_norm,
      (mem_unitGroup_iff_ord_eq_zero T u).mp (unitFiltration_le_unitGroup T _ hu), smul_zero]
  have hdiv : normUnits F T u / v ∈ unitFiltration F ν.conductor := by
    rw [hd, div_mem_unitFiltration_iff_congruentAtDepth F _ _ _ hNu0
      (unitFiltration_le_unitGroup F _ hv), congruentAtDepth_iff_sub_mem_lattice, hNu,
      show (v : F) = 1 + Algebra.trace F T x from rfl, ← sub_sub]
    exact herr
  have heq := ν.isConductor.trivial _ hdiv
  rw [map_div, div_eq_one] at heq
  change ν.character (normUnits F T u) = _
  rw [heq, hlin.2 v (by rw [hd, Nat.add_sub_cancel]; exact hv),
    traceAddCharData_apply, ← Algebra.smul_def, map_smul, smul_eq_mul]
  change ψ.character ((t : F) * (1 + Algebra.trace F T x - 1)) = _
  rw [add_sub_cancel_left]

include hψT hdpos in
/-- If the trace pullback is still normalized, the Swan conductor
scales by the ramification index and the original linearizer transfers. -/
theorem high_norm :
    IsMultiplicativeConductor T ν.character.compNorm (e*d+1) ∧
    ∀ νT : LocalQuasiCharData T, νT.character = ν.character.compNorm →
      TwistCoefficient T (traceAddCharData F T ψ) νT (algebraMap F T (t : F)) := by
  have hμ := linearization F T e he ψ ν d hd t hlin
  have hepos : 0 < e := he ▸ ramificationIndex_pos F T
  have hedpos := Nat.mul_pos hepos hdpos
  let ψT := traceAddCharData F T ψ
  change ψT.conductor = -1 at hψT
  let c := algebraMap F T (t : F)
  have ht : ord F (t : F) = ((-(d : ℤ)) : WithTop ℤ) := by
    rcases hlin.1 with ⟨hzero, _⟩ | ⟨_, ho⟩
    · omega
    · rwa [hd, Nat.add_sub_cancel] at ho
  have hco : ord T c = ((-((e*d : ℕ) : ℤ)) : WithTop ℤ) := by
    unfold c
    rw [ord_algebraMap, he, ht]
    change e • ((-(d : ℤ) : ℤ) : WithTop ℤ) = _
    rw [← WithTop.coe_nsmul]
    simp
  have hc : IsMultiplicativeConductor T ν.character.compNorm (e*d+1) := by
    apply IsMultiplicativeConductor.of_succ_boundary
    · intro u hu
      rw [hμ u (unitFiltration_antitone T (by omega) hu)]
      have hx := unit_displacement_mem T (by omega : 0 < e*d+1) hu
      have hcm : c ∈ lattice T (-((e*d : ℕ) : ℤ)) := (mem_lattice T).mpr hco.ge
      exact (ψT.trivialOnLattice_iff _).mpr (by omega) _ (mul_mem_lattice T hcm hx)
    intro hvan
    obtain ⟨y, hy, hy'⟩ := ψT.isConductor.exists_ne_one_of_lt (r := 0) (by omega)
    have hx : y / c ∈ lattice T ((e*d : ℕ) : ℤ) := by
      rw [div_mem_lattice_iff T _ _ (-((e*d : ℕ) : ℤ)) _ hco, neg_add_cancel]
      exact hy
    let u := positiveUnitOfLattice T hedpos ⟨_, hx⟩
    have hv := hvan u.val u.property
    rw [hμ u.val (unitFiltration_antitone T (by omega) u.property)] at hv
    have hc0 : c ≠ 0 := (ord_ne_top_iff T).mp (by rw [hco]; exact WithTop.coe_ne_top)
    change ψT.character (c * ((u.val : T) - 1)) = 1 at hv
    rw [show (u.val : T) = 1 + y / c from coe_positiveUnitOfLattice T _ _,
      add_sub_cancel_left, mul_div_cancel₀ _ hc0] at hv
    exact hy' hv
  refine ⟨hc, ?_⟩
  intro νT hνT
  have hcond : νT.conductor = e*d+1 := νT.isConductor.unique (hνT.symm ▸ hc)
  unfold TwistCoefficient
  rw [hcond, Nat.add_sub_cancel, hνT]
  exact ⟨Or.inr ⟨hedpos, hco⟩, hμ⟩

end GL3LLC.TameHighNorm
