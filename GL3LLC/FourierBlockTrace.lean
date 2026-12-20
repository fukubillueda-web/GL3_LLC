import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Determinants from power traces on finite families

Stationary phase compares sums of traces on different spaces. Collecting
the spectra with multiplicity recovers the product of the determinants
without choosing a common space or assuming semisimplicity.
-/

namespace GL3LLC.Fourier

noncomputable section

/-- A complex vector space with one specified endomorphism. -/
structure ActionBlock where
  V : Type
  [add : AddCommGroup V]
  [space : Module ℂ V]
  [fd : FiniteDimensional ℂ V]
  op : Module.End ℂ V

namespace ActionBlock

attribute [instance] add space fd

def ofEnd {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (op : Module.End ℂ V) : ActionBlock where
  V := V
  op := op

def det (A : ActionBlock) : ℂ := LinearMap.det A.op

def moment (A : ActionBlock) (n : ℕ) : ℂ := LinearMap.trace ℂ A.V (A.op ^ n)

-- The single-operator argument from FourierGermDeterminant, with only
-- linear algebra imports so it is independent of the geometric comparison.
section Multiplicities

open Module.Basis

private theorem trace_on_quotient {V : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (U : Submodule ℂ V) (f : Module.End ℂ V)
    (h : U ≤ U.comap f) :
    LinearMap.trace ℂ _ f = LinearMap.trace ℂ U (f.restrict h) +
      LinearMap.trace ℂ (V ⧸ U) (U.mapQ U f h) := by
  classical
  let b := Module.finBasis ℂ U
  let c := Module.finBasis ℂ (V ⧸ U)
  rw [LinearMap.trace_eq_matrix_trace ℂ (b.sumQuot c), LinearMap.trace_eq_matrix_trace ℂ b,
    LinearMap.trace_eq_matrix_trace ℂ c, Matrix.trace, Matrix.trace, Matrix.trace,
    Fintype.sum_sum_type]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, sumQuot_inl]
    exact sumQuot_repr_inl_of_mem b c _ (h (b i).property) _
  apply Finset.sum_congr rfl
  intro i _
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, sumQuot_repr_inr]
  rw [← sumQuot_inr b c i, U.mapQ_apply]
  simp

/-- One multiset works simultaneously for all powers. Passage to a
quotient by an eigenline avoids diagonalizability assumptions. -/
private theorem eigenvalue_data (V : Type) [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (f : Module.End ℂ V) :
    ∃ s : Multiset ℂ, s.prod = LinearMap.det f ∧
      ∀ m : ℕ, (s.map (· ^ m)).sum = LinearMap.trace ℂ V (f ^ m) := by
  classical
  generalize hd : Module.finrank ℂ V = d
  induction d using Nat.strong_induction_on generalizing V with
  | h d ih =>
    rcases subsingleton_or_nontrivial V with h0 | hpos
    · refine ⟨0, by rw [Multiset.prod_zero, LinearMap.det_eq_one_of_subsingleton], ?_⟩
      intro m
      rw [Multiset.map_zero, Multiset.sum_zero, Subsingleton.elim (f ^ m) 0, map_zero]
    obtain ⟨a, ha⟩ := f.exists_eigenvalue
    obtain ⟨v, hv⟩ := ha.exists_hasEigenvector
    let U : Submodule ℂ V := ℂ ∙ v
    have hu : Module.finrank ℂ U = 1 := finrank_span_singleton hv.2
    have hu' := U.finrank_quotient_add_finrank
    have hs : U ≤ U.comap f := by
      intro x hx
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
      rw [Submodule.mem_comap, map_smul, hv.apply_eq_smul]
      exact U.smul_mem _ (U.smul_mem _ (Submodule.mem_span_singleton_self _))
    have he : f.restrict hs = a • (1 : Module.End ℂ U) := by
      apply LinearMap.ext
      rintro ⟨x, hx⟩
      apply Subtype.ext
      change f x = a • x
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
      rw [map_smul, hv.apply_eq_smul, smul_comm]
    obtain ⟨s, hp, ht⟩ := ih (Module.finrank ℂ (V ⧸ U)) (by omega)
      (V ⧸ U) (U.mapQ U f hs) rfl
    refine ⟨a ::ₘ s, ?_, ?_⟩
    · rw [Multiset.prod_cons, hp, LinearMap.det_eq_det_mul_det U f hs, he,
        LinearMap.det_smul, hu, pow_one, map_one, mul_one]
    intro m
    rw [Multiset.map_cons, Multiset.sum_cons, ht,
      trace_on_quotient U (f ^ m) (U.le_comap_pow_of_le_comap hs m), U.mapQ_pow hs m,
      ← Module.End.pow_restrict m hs, he, smul_pow, one_pow, map_smul, LinearMap.trace_one,
      hu, Nat.cast_one, smul_eq_mul, mul_one]

/-- Traces of powers determine the multiplicities on the union of the
two finite spectra. The power zero also accounts for zero eigenvalues. -/
private theorem moments_injective (s t : Multiset ℂ)
    (h : ∀ m : ℕ, (s.map (· ^ m)).sum = (t.map (· ^ m)).sum) : s = t := by
  classical
  let u := s.toFinset ∪ t.toFinset
  let e := (Fintype.equivFin (↥u)).symm
  let x := fun j => (e j).val
  have hj : Function.Injective x := Subtype.val_injective.comp e.injective
  have he (w : Multiset ℂ) (hw : w.toFinset ⊆ u) (m : ℕ) :
      (w.map (· ^ m)).sum = ∑ j, (w.count (x j) : ℂ) * x j ^ m := by
    rw [Finset.sum_multiset_map_count]
    simp only [nsmul_eq_mul]
    rw [Finset.sum_subset hw (fun z _ hz => by
      rw [Multiset.mem_toFinset] at hz
      rw [Multiset.count_eq_zero_of_notMem hz, Nat.cast_zero, zero_mul]),
      Finset.sum_subtype u (fun _ => Iff.rfl)]
    exact (Fintype.sum_equiv e _ _ (fun _ => rfl)).symm
  have hz : (fun j => (s.count (x j) : ℂ) - t.count (x j)) = 0 := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hj
    intro i
    simp only [sub_mul, Finset.sum_sub_distrib]
    rw [← he s Finset.subset_union_left, ← he t Finset.subset_union_right, h, sub_self]
  apply Multiset.ext.mpr
  intro z
  by_cases hzu : z ∈ u
  · obtain ⟨i, hi⟩ := e.surjective ⟨z, hzu⟩
    have hx : x i = z := congrArg Subtype.val hi
    have hd : (s.count (x i) : ℂ) - t.count (x i) = 0 := congrFun hz i
    rw [hx, sub_eq_zero] at hd
    exact_mod_cast hd
  simp only [u, Finset.mem_union, Multiset.mem_toFinset, not_or] at hzu
  rw [Multiset.count_eq_zero_of_notMem hzu.1, Multiset.count_eq_zero_of_notMem hzu.2]

end Multiplicities

private theorem family_eigenvalue_data {ι : Type} (A : ActionBlock)
    (C : ι → ActionBlock) (u : Finset ι) :
    ∃ s : Multiset ℂ, s.prod = A.det * ∏ i ∈ u, (C i).det ∧
      ∀ n : ℕ, (s.map (· ^ n)).sum = A.moment n + ∑ i ∈ u, (C i).moment n := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa [det, moment] using eigenvalue_data A.V A.op
  | @insert i u hi ih =>
    obtain ⟨s, hs, hsm⟩ := ih
    obtain ⟨t, ht, htm⟩ := eigenvalue_data (C i).V (C i).op
    refine ⟨s + t, ?_, ?_⟩
    · rw [Multiset.prod_add, hs, ht, Finset.prod_insert hi, mul_assoc, mul_comm _ (LinearMap.det _)]
      rfl
    intro n
    rw [Multiset.map_add, Multiset.sum_add, hsm, htm, Finset.sum_insert hi, add_assoc,
      add_comm _ (LinearMap.trace _ _ _)]
    rfl

/-- Equality of power traces, including the zeroth power, determines the
product of determinants for the whole family. -/
theorem det_eq_of_moments (A B : ActionBlock) {ι : Type} [Fintype ι]
    (C D : ι → ActionBlock)
    (h : ∀ n, A.moment n + ∑ i, (C i).moment n = B.moment n + ∑ i, (D i).moment n) :
    A.det * ∏ i, (C i).det = B.det * ∏ i, (D i).det := by
  obtain ⟨s, hs, hsm⟩ := family_eigenvalue_data A C Finset.univ
  obtain ⟨t, ht, htm⟩ := family_eigenvalue_data B D Finset.univ
  have he := moments_injective s t fun n => (hsm n).trans ((h n).trans (htm n).symm)
  rw [← hs, he, ht]

end ActionBlock
end
end GL3LLC.Fourier
