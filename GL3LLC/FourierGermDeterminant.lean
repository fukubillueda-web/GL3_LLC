import GL3LLC.FourierRelativeCycles
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Topology.Instances.Matrix

/-!
# The determinant line of a Weil germ

A trace comparison on the Weil group also compares traces on all
powers. Splitting off eigenlines and solving the resulting Vandermonde
system recovers the multiplicities, including for nonsemisimple actions.
This gives the determinant at either puncture, keeping the constant
Frobenius scalar separate from the continuous character.
-/

open LanglandsFirstMainLemma
open scoped LaurentSeries Polynomial GL3LLC.CloseFields GL3LLC.Fourier

namespace GL3LLC.Fourier.Geometry

open AffineEtale LocalWeil CubicInductionConstant LaurentConstants

noncomputable section

variable {k K : Type} [Field k] [Field K] [Finite K] {ι : ℂ ≃+* PadicAlgCl 2}

/-- A continuous arithmetic line with an independent Frobenius scalar. -/
structure DetLine (ι : ℂ ≃+* PadicAlgCl 2) (k : Type) [Field k] where
  α : ℂˣ
  χ : Loop (genericPoint (Torus k)) →* ℂˣ
  continuous : Continuous fun g => ι (χ g : ℂ)
  rational : ∃ L : IntermediateField ℚ_[2] (PadicAlgCl 2),
    FiniteDimensional ℚ_[2] L ∧ ∀ g, ι (χ g : ℂ) ∈ L

def DetLine.value (L : DetLine ι k) (o : Source) (y : k[X] →+* K) (g : W K⸨X⸩) : ℂˣ :=
  (L.α ^ constDegree (y.comp Polynomial.C)) ^ unitOrder K⸨X⸩ (recMap K⸨X⸩ g) *
    L.χ (atGerm o y g)

/-- The determinant character has the original matrix field of definition. -/
def Sheaf.determinant (H : Sheaf ι k) : DetLine ι k where
  α := H.α ^ H.n
  χ := (Matrix.detMonoidHom.comp H.ρ).toHomUnits
  continuous := by
    change Continuous fun g => ι (H.ρ g).det
    simp only [RingEquiv.map_det]
    exact (continuous_matrix H.continuous).matrix_det
  rational := by
    obtain ⟨L, hL, h⟩ := H.rational
    refine ⟨L, hL, fun g => ?_⟩
    let M : Matrix (Fin H.n) (Fin H.n) L := Matrix.of fun i j => ⟨ι (H.ρ g i j), h g i j⟩
    change ι (H.ρ g).det ∈ L
    rw [RingEquiv.map_det, show ι.mapMatrix (H.ρ g) = L.val.mapMatrix M from rfl,
      ← AlgHom.map_det]
    exact M.det.property

@[simp] theorem Sheaf.determinant_apply (H : Sheaf ι k) (γ : Loop (genericPoint (Torus k))) :
    (H.determinant.χ γ : ℂ) = (H.ρ γ).det := rfl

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

private theorem germ_eigenvalue_data (L : Germ K) (g : W K⸨X⸩) :
    ∃ s : Multiset ℂ, s.prod = (Germ.det L g : ℂ) ∧
      ∀ m : ℕ, (s.map (· ^ m)).sum = Germ.tr L (g ^ m) := by
  induction L with
  | nil => exact ⟨0, by simp [Germ.det], fun _ => by simp [Germ.tr]⟩
  | cons v L ih =>
    obtain ⟨s, hsd, hst⟩ := eigenvalue_data v.V (v.V.ρ g)
    obtain ⟨t, htd, htt⟩ := ih
    refine ⟨s + t, ?_, ?_⟩
    · rw [Multiset.prod_add, hsd, htd, Germ.det, Germ.det, List.map_cons,
        List.prod_cons, Units.val_mul]
      rfl
    intro m
    rw [Multiset.map_add, Multiset.sum_add, hst, htt, Germ.tr, Germ.tr, List.map_cons,
      List.sum_cons, Piece.tr, map_pow v.V.ρ]

/-- Equality of traces at all nonnegative powers of a fixed element
recovers the determinant of the germ there. -/
theorem Germ.det_of_trace_powers (L : Germ K) (g : W K⸨X⸩)
    {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n ℂ)
    (h : ∀ m : ℕ, tr L (g ^ m) = Matrix.trace (M ^ m)) : (det L g : ℂ) = M.det := by
  obtain ⟨s, hsd, hst⟩ := germ_eigenvalue_data L g
  obtain ⟨t, htd, htt⟩ := eigenvalue_data (n → ℂ) M.toLin'
  have he : s = t := by
    apply moments_injective
    intro m
    rw [hst, h, htt, ← Matrix.toLin'_pow, LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ n),
      LinearMap.toMatrix_eq_toMatrix', LinearMap.toMatrix'_toLin']
  rw [← hsd, he, htd, LinearMap.det_toLin']

/-- Comparison of the same eigenvalues on two different Weil groups. -/
theorem Germ.det_eq_of_powers [Finite k] (L : Germ K) (M : Germ k)
    (g : W K⸨X⸩) (t : W k⸨X⸩) (h : ∀ n : ℕ, tr L (g ^ n) = tr M (t ^ n)) :
    det L g = det M t := by
  obtain ⟨s, hsd, hst⟩ := germ_eigenvalue_data L g
  obtain ⟨u, hud, hut⟩ := germ_eigenvalue_data M t
  have he := moments_injective s u (fun m => (hst m).trans ((h m).trans (hut m).symm))
  exact Units.ext (hsd.symm.trans ((congrArg Multiset.prod he).trans hud))

/-- Equal trace characters on the Weil group give equal determinants
independently of the chosen expansion into irreducibles. -/
theorem Germ.det_eq_of_tr_eq {L M : Germ K} (h : ∀ g, tr L g = tr M g) (g : W K⸨X⸩) :
    det L g = det M g :=
  det_eq_of_powers L M g g (fun _ => h _)

section Comparison

variable (H : Sheaf ι k) (o : Source) (y : k[X] →+* K) (g : W K⸨X⸩)

private theorem atGerm_pow (m : ℕ) : atGerm o y (g ^ m) = atGerm o y g ^ m := by
  rw [atGerm, atGerm, Subgroup.coe_pow, map_pow, map_pow]

private def constScalar (a : ℂˣ) : W K⸨X⸩ →* ℂˣ where
  toFun g := a ^ Full.degree K⸨X⸩ g
  map_one' := by rw [Full.degree_one, zpow_zero]
  map_mul' g h := by rw [Full.degree_mul, zpow_add]

private def localMatrix : Matrix (Fin H.n) (Fin H.n) ℂ :=
  (constScalar (H.α ^ constDegree (y.comp Polynomial.C)) g : ℂ) • H.ρ (atGerm o y g)

private theorem localMatrix_trace_pow (m : ℕ) :
    Matrix.trace (localMatrix H o y g ^ m) = H.trace o y (g ^ m) := by
  rw [localMatrix, smul_pow, Matrix.trace_smul, smul_eq_mul, ← map_pow, ← atGerm_pow,
    ← Units.val_pow_eq_pow_val, ← map_pow]
  rfl

private theorem localMatrix_det :
    (localMatrix H o y g).det = (H.determinant.value o y g : ℂ) := by
  let d := constDegree (y.comp Polynomial.C)
  let z := Full.degree K⸨X⸩ g
  have he : (((H.α ^ d) ^ z : ℂˣ) ^ H.n) = ((H.α ^ H.n) ^ d : ℂˣ) ^ z := by
    rw [pow_right_comm H.α H.n d, ← zpow_natCast ((H.α ^ d) ^ z) H.n,
      ← zpow_natCast (H.α ^ d) H.n, ← zpow_mul, ← zpow_mul, mul_comm z]
  rw [localMatrix, Matrix.det_smul, Fintype.card_fin, ← Units.val_pow_eq_pow_val,
    DetLine.value, Units.val_mul, Sheaf.determinant_apply]
  exact congrArg (fun u : ℂˣ => (u : ℂ) * (H.ρ (atGerm o y g)).det) he

/-- A trace expansion at a puncture determines the determinant line on
the entire local Weil group. -/
theorem Sheaf.expand_det [CharP K 3] {o : Source} {A : Family k} (h : H.expand o A)
    (y : k[X] →+* K) (g : W K⸨X⸩) :
    Germ.det (A K y) g = H.determinant.value o y g := by
  apply Units.ext
  rw [← localMatrix_det]
  apply Germ.det_of_trace_powers
  intro m
  rw [localMatrix_trace_pow]
  exact h K y (g ^ m)

end Comparison

end
end GL3LLC.Fourier.Geometry
