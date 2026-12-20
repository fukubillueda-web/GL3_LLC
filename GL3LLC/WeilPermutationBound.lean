import GL3LLC.LocalWeilWild
import GL3LLC.CyclicCubicDerivative
import GL3LLC.WeilRestrictionTwist

/-!
# Wild inertia acting on the embeddings of a tame field

On a transitive set of cardinality prime to the residue characteristic,
the finite image of wild inertia fixes one point. Normality transports
this fixed point to every embedding.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.LocalWeil

open CubicNormalOverfield CubicEmbeddingRepresentation MonomialInduction
open scoped Classical CubicNormalOverfield

variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- Stacks Project, Lemma 58.13.5, Tag 0BUA (1)–(2), applied to a
finite Galois quotient. The wild kernel is normal in the decomposition
group and pro-p. For a complete local field the decomposition group
is the full group and the displayed projection is surjective.
https://stacks.math.columbia.edu/tag/0BUA -/
axiom wild_projection (L : Type) [Field L] [Algebra F L]
    [Module.Finite F L] [IsGalois F L] (j : L →ₐ[F] AlgebraicClosure F) :
    let H := (wildInertia F).map ((projection F L j).comp (inertia F).subtype)
    H.Normal ∧ IsPGroup (residueCharacteristic F) H

/-- The action of the permutation representation is tame. -/
theorem wild_fixes_points (T : Type) [Field T] [Algebra F T] [Module.Finite F T]
    [Algebra.IsSeparable F T] (hdeg : ¬ residueCharacteristic F ∣ Module.finrank F T)
    (g : inertia F) (hg : g ∈ wildInertia F) (y : Points F T) : g.val • y = y := by
  letI : Fact (Nat.Prime (residueCharacteristic F)) := ⟨residueCharacteristic_prime F⟩
  let H := (wildInertia F).map ((toClosureGroup F T).comp (inertia F).subtype)
  have hi : H.Normal ∧ IsPGroup (residueCharacteristic F) H :=
    wild_projection F (overfield F T) (closureMap F T)
  have hc : ¬ residueCharacteristic F ∣ Nat.card (Points F T) := by
    rw [Nat.card_eq_fintype_card, card_embeddings_eq_finrank]
    exact hdeg
  obtain ⟨x,hx⟩ := hi.2.nonempty_fixed_point_of_prime_not_dvd_card (Points F T) hc
  obtain ⟨s,hs⟩ := exists_transporter F T x
  obtain ⟨t,ht⟩ := exists_transporter F T y
  let u := t * s⁻¹
  have hu : u • x = y := by rw [show u = t * s⁻¹ from rfl, mul_smul, ← hs, inv_smul_smul, ht]
  have hmem : toClosureGroup F T g.val ∈ H := ⟨g,hg,rfl⟩
  have hm := hi.1.conj_mem' _ hmem (toClosureGroup F T u)
  have he : (u⁻¹ * g.val * u) • x = x := by
    change toClosureGroup F T (u⁻¹ * g.val * u) • x = x
    rw [map_mul, map_mul, map_inv]
    exact hx ⟨_,hm⟩
  rwa [mul_smul, mul_smul, hu, inv_smul_eq_iff, hu] at he

/-- A representation irreducible on wild inertia and of rank greater
than one has no wild inertia fixed vector. -/
theorem no_wild_fixed (V : FDRep ℂ (W F)) (hw : irreducibleOnWildInertia F V)
    (hdim : 1 < Module.finrank ℂ V) :
    ∀ v : V, (∀ g ∈ wildInertia F, V.ρ g.val v = v) → v = 0 := by
  intro v hv
  by_contra hn
  have hstable (g : inertia F) (hg : g ∈ wildInertia F) (w : V)
      (hw : w ∈ ℂ ∙ v) : V.ρ g.val w ∈ ℂ ∙ v := by
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hw
    rw [map_smul, hv g hg]
    exact Submodule.smul_mem _ a (Submodule.mem_span_singleton_self _)
  have h := finrank_span_singleton (K := ℂ) hn
  rcases hw.1 (ℂ ∙ v) hstable with he | he
  · rw [he, finrank_bot] at h
    omega
  · rw [he, finrank_top] at h
    omega

section Break

variable (T : Type) [Field T] [ValuativeRel T] [TopologicalSpace T]
  [IsNonarchimedeanLocalField T] [Algebra F T] [ValuativeExtension F T]
  [Module.Finite F T] [Algebra.IsSeparable F T]

/-- Lower ramification subgroup as a set, indexed starting at inertia. -/
def lowerSet (i : ℕ) : Set (T ≃ₐ[F] T) :=
  {g | ∀ x : ringOfIntegers T, g (x:T) - (x:T) ∈ lattice T ((i:ℤ)+1)}

/-- A break bound for the permutation representation. The first clause
is triviality on wild inertia. In the Galois case the second clause is
the upper numbering formula φ(n) = (∑_{i=1}^n |G_i|)/|G₀|, tested at
every positive integral lower level with nontrivial ramification group.
See Sharifi, Algebraic Number Theory, §6.5, Definitions 6.5.18–19,
Remark 6.5.20(a), Theorem 6.5.25.
https://www.math.ucla.edu/~sharifi/notes/algnum-ch06.html -/
def PermutationBound (b : ℕ) : Prop :=
  (∀ g ∈ wildInertia F, ∀ y : Points F T, g.val • y = y) ∨
    (IsGalois F T ∧ ∀ n : ℕ, (∃ g ∈ lowerSet F T n, g ≠ 1) →
      ∑ i ∈ Finset.range n, Nat.card (lowerSet F T (i+1)) ≤ b * Nat.card (lowerSet F T 0))

omit [ValuativeExtension F T] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Algebra.IsSeparable F T] in
theorem lower_card_le (i : ℕ) :
    Nat.card (lowerSet F T i) ≤ Nat.card (lowerSet F T 0) := by
  apply Nat.card_le_card_of_injective (Set.inclusion (show lowerSet F T i ⊆ lowerSet F T 0 from
    fun _ hg x => lattice_antitone T (by omega) (hg x)))
  exact Set.inclusion_injective _

end Break

section Cubic

theorem cubic_permutation_bound (T : Type) [Field T] [ValuativeRel T] [TopologicalSpace T]
    [IsNonarchimedeanLocalField T] [Algebra F T] [ValuativeExtension F T]
    [Module.Finite F T] [IsGalois F T] [CharP (ResidueField F) 3]
    (hdeg : Module.finrank F T = 3) (hres : residueDegree F T = 1)
    (b : ℕ) (π : ringOfIntegers T) (hπ : (ValuativeRel.valuation T).IsUniformizer (π:T))
    (hderiv : ord T (Polynomial.aeval (π:T) (Polynomial.derivative (minpoly F (π:T)))) =
      ((2*(b:ℤ)+2:ℤ):WithTop ℤ)) : PermutationBound F T b := by
  refine Or.inr ⟨inferInstance, ?_⟩
  rintro n ⟨g,hg,hne⟩
  obtain ⟨k,_,ho,hd⟩ := CyclicCubicDerivative.exists_break F T hdeg hres π hπ g hne
  have he : 2*(b:ℤ)+2 = 2*(k:ℤ)+2 := WithTop.coe_eq_coe.mp (hderiv.symm.trans hd)
  have hx : g (π:T)/(π:T)-1 ∈ lattice T (n:ℤ) := by
    rw [div_sub_one hπ.ne_zero, div_mem_lattice_iff T _ _ 1 _ (ord_uniformizer T hπ),
      add_comm]
    exact hg π
  rw [mem_lattice, ho, WithTop.coe_le_coe] at hx
  calc
    _ ≤ ∑ _i ∈ Finset.range n, Nat.card (lowerSet F T 0) :=
      Finset.sum_le_sum (fun i _ => lower_card_le F T (i+1))
    _ = n * Nat.card (lowerSet F T 0) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

end Cubic

end GL3LLC.LocalWeil
