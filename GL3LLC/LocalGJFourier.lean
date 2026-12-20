import GL3LLC.LocalGJBoxes

/-!
# Conductor-zero Fourier transform on matrix residue classes

Orthogonality is proved by translating the matrix integral. Fourier
inversion applied to the unit ball fixes the measure normalization.
Counting the residue classes then determines the volume at every level.
-/

open LanglandsFirstMainLemma MeasureTheory

namespace GL3LLC.LocalUnram.GJ

open GodementJacquet RankThree
open scoped Classical

noncomputable section

variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- Integration of a function constant on disjoint sets of equal measure
and zero outside them. This works for either Haar measure. -/
theorem integrate_partition {A I : Type} [MeasurableSpace A] [Fintype I] (μ : Measure A)
    (S : I → Set A) (T : Set A) (f : A → ℂ) (v : I → ℂ)
    (hm : ∀ i, MeasurableSet (S i)) (hf : μ T ≠ ⊤) (he : ∀ i, μ (S i) = μ T)
    (hd : Pairwise fun i j => Disjoint (S i) (S j))
    (hv : ∀ i, ∀ a ∈ S i, f a = v i) (hc : ∀ a, f a ≠ 0 → ∃ i, a ∈ S i) :
    Integrable f μ ∧ (∫ a, f a ∂μ) = (μ.real T : ℂ) * ∑ i, v i := by
  let p (i : I) := (S i).indicator (fun _ => v i)
  have hp (i : I) : Integrable (p i) μ := by
    unfold p
    rw [integrable_indicator_iff (hm i)]
    exact integrableOn_const ((he i).trans_ne hf)
  have h : f = fun a => ∑ i, p i a := by
    funext a
    by_cases ha : ∃ i, a ∈ S i
    · obtain ⟨i,hi⟩ := ha
      rw [Finset.sum_eq_single i, hv i a hi]
      · exact (Set.indicator_of_mem hi (fun _ => v i)).symm
      · intro j _ hji
        exact Set.indicator_of_notMem (Set.disjoint_left.mp (hd hji.symm) hi) _
      · simp
    · have hz : f a = 0 := by_contra fun hn => ha (hc a hn)
      rw [hz]
      symm
      apply Finset.sum_eq_zero
      intro i _
      exact Set.indicator_of_notMem (fun hi => ha ⟨i,hi⟩) _
  rw [h]
  refine ⟨integrable_finsetSum _ (fun i _ => hp i),?_⟩
  rw [integral_finsetSum _ (fun i _ => hp i),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  unfold p
  rw [integral_indicator_const _ (hm i), Complex.real_smul,
    Measure.real, he]
  rfl

variable (ψ : LocalAddCharData F) (hψ : ψ.conductor = 0)

include hψ in
theorem trace_dual (r : ℤ) (Y : Mat F) :
    (∀ X ∈ box F r, ψ.character (X * Y).trace = 1) ↔ Y ∈ box F (-r) := by
  constructor
  · intro h i j
    have ht (x : F) (hx : x ∈ lattice F r) : ψ.character (x * Y i j) = 1 := by
      have hs : Matrix.single j i x ∈ box F r := by
        intro a b
        rw [Matrix.single_apply]
        split
        · exact hx
        · simp
      simpa only [Matrix.trace_single_mul,smul_eq_mul] using h _ hs
    by_cases hy : Y i j = 0
    · simp [hy]
    obtain ⟨v,hv⟩ := WithTop.ne_top_iff_exists.mp ((ord_ne_top_iff F).mpr hy)
    have htr : AddCharTrivialOnLattice F ψ.character (v + r) := by
      intro x hx
      simpa only [div_mul_cancel₀ _ hy] using
        ht (x / Y i j) ((div_mem_lattice_iff F _ x v r hv.symm).mpr hx)
    have := (ψ.trivialOnLattice_iff (v+r)).mp htr
    rw [mem_lattice,← hv,WithTop.coe_le_coe]
    omega
  · intro hy X hx
    apply (ψ.trivialOnLattice_iff 0).mpr (by omega)
    simpa only [add_neg_cancel] using box_trace F (box_mul F hx hy)

variable [MeasurableSpace (Mat F)] [BorelSpace (Mat F)]
  (μ : Measure (Mat F)) [μ.IsAddHaarMeasure]

include hψ in
theorem fourier_vanish {r : ℤ} (f : Mat F → ℂ) (hf : ∀ Z ∈ box F r, ∀ X, f (Z+X) = f X)
    (Y : Mat F) (hy : Y ∉ box F (-r)) : fourier F ψ μ f Y = 0 := by
  rw [← trace_dual F ψ hψ] at hy
  push Not at hy
  obtain ⟨Z,hZ,hne⟩ := hy
  let c : ℂ := ψ.character (Z * Y).trace
  let g := fun X : Mat F => f X * (ψ.character (X * Y).trace : ℂ)
  have hc : c ≠ 1 := fun h => hne (Units.ext h)
  have ht (X) : g (Z + X) = c * g X := by
    unfold c g
    rw [hf Z hZ,add_mul,Matrix.trace_add,ContinuousAddChar.map_add_eq_mul,Units.val_mul]
    ring
  have he := integral_add_left_eq_self (μ := μ) g Z
  simp_rw [ht] at he
  rw [integral_const_mul] at he
  by_contra hn
  exact hc ((mul_eq_right₀ hn).mp he)

include hψ in
theorem unit_volume (hd : SelfDual F ψ μ) : μ.real (box F 0) = 1 := by
  let f := (box F 0).indicator (fun _ => (1 : ℂ))
  have hshift (Z) (hZ : Z ∈ box F 0) (X) : f (Z+X) = f X := by
    simp only [f,Set.indicator_apply,box_add_iff F hZ]
  have hs : Schwartz F f :=
    ⟨box_local F hshift,box F 0,box_compact F 0,fun _ h => Set.indicator_of_notMem h _⟩
  have hm := (box_open F 0).measurableSet
  have he (Y) : fourier F ψ μ f Y =
      (box F 0).indicator (fun _ => (μ.real (box F 0) : ℂ)) Y := by
    by_cases hy : Y ∈ box F 0
    · rw [Set.indicator_of_mem hy, GodementJacquet.fourier]
      have h (X) : f X * (ψ.character (X * Y).trace : ℂ) = f X := by
        by_cases hx : X ∈ box F 0
        · rw [(trace_dual F ψ hψ 0 Y).mpr (by simpa using hy) X hx,Units.val_one,mul_one]
        · simp [f,Set.indicator_of_notMem hx]
      simp_rw [h]
      rw [integral_indicator_const _ hm,Complex.real_smul,mul_one]
    · rw [Set.indicator_of_notMem hy,fourier_vanish F ψ hψ μ f hshift Y (by simpa using hy)]
  have hi := hd f hs
  simp_rw [he] at hi
  rw [integral_indicator_const _ hm,Complex.real_smul,← Complex.ofReal_mul,
    show f 0 = 1 from Set.indicator_of_mem (box_zero F 0) _,← Complex.ofReal_one,
    Complex.ofReal_inj] at hi
  have hpos : 0 ≤ μ.real (box F 0) := measureReal_nonneg
  nlinarith

omit [MeasurableSpace (Mat F)] [BorelSpace (Mat F)] in
theorem matrix_card (M : ℕ) :
    Nat.card (Mat (R F M)) = residueCard F ^ (9*M) := by
  have h : Nat.card (R F M) = residueCard F ^ M := by
    let O := ringOfIntegers F
    let I := IsLocalRing.maximalIdeal O
    letI := residueFieldFintype F
    change Nat.card (O ⧸ I^M) = _
    rw [← Submodule.cardQuot_apply,
      cardQuot_pow_of_prime (IsDiscreteValuationRing.not_a_field O),Submodule.cardQuot_apply]
    change Nat.card (ResidueField F) ^ M = _
    rw [Nat.card_eq_fintype_card]
    rfl
  rw [Nat.card_congr Matrix.of.symm, Nat.card_fun, Nat.card_fun, Nat.card_fin, h,
    ← pow_mul,← pow_mul,show M*(3*3) = 9*M by omega]

include hψ in
theorem box_volume (hd : SelfDual F ψ μ) (M : ℕ) :
    (μ.real (box F M) : ℂ) = ((residueCard F : ℂ)^(9*M))⁻¹ := by
  letI : Finite (IsLocalRing.ResidueField (ringOfIntegers F)) := by
    letI := residueFieldFintype F
    exact inferInstanceAs (Finite (ResidueField F))
  letI : Finite (R F M) := IsLocalRing.finite_quotient_iff.mpr ⟨M,le_rfl⟩
  letI := Fintype.ofFinite (Mat (R F M))
  have hu : box F 0 = ⋃ x : Mat (R F M), cell F x := by
    ext X
    rw [Set.mem_iUnion]
    constructor
    · intro hx
      obtain ⟨A,rfl⟩ := box_lift F hx
      exact ⟨_,A,rfl,rfl⟩
    · rintro ⟨x,A,rfl,_⟩
      exact embed_mem F A
  have hv := unit_volume F ψ hψ μ hd
  rw [hu, measureReal_iUnion_fintype (fun _ _ h => cell_disjoint F h)
    (fun x => (cell_open F x).measurableSet) (fun x => (cell_compact F x).measure_ne_top)] at hv
  simp only [Measure.real,cell_measure,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    ← Nat.card_eq_fintype_card,matrix_card] at hv
  apply eq_inv_of_mul_eq_one_left
  rw [mul_comm, Measure.real]
  exact_mod_cast hv

end
end GL3LLC.LocalUnram.GJ
