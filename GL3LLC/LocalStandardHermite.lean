import GL3LLC.LocalStandardReduction

/-!
# Column Hermite representatives and Haar volume

The row immediately above the reduced block varies independently modulo
the pivot. This gives the exact recursive parameter space `Hermite q n k`.
Both existence and uniqueness are proved before taking Haar measures.
-/

open LanglandsFirstMainLemma MeasureTheory

namespace GL3LLC.Full.LocalStandard

open GeneralIwahori

noncomputable section

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n k : ℕ}

namespace Column

/-- A change of basis between two triangular forms is itself triangular.
The leading pivots have the same order, and the lower block is changed
by a basis transformation over the integers. -/
theorem compare_upper {j j' l : ℕ} {r s : Fin n → F} {B D : Mat F n}
    {U : Mat F (n+1)} (hB : Level B l) (hU : Good U)
    (he : upper (pivot F j) r B * U = upper (pivot F j') s D) :
    j = j' ∧ ∃ (V : Mat F n) (t : Fin n → F), Good V ∧ (∀ i, 0 ≤ ord F (t i)) ∧
      B * V = D ∧ ∀ i, pivot F j * t i + ∑ m, r m * V m i = s i := by
  have hv : B.mulVec (fun i => U i.succ 0) = 0 := by
    funext i
    have h := congrArg (fun A : Mat F (n+1) => A i.succ 0) he
    simp only [Matrix.mul_apply, Fin.sum_univ_succ, upper_succ_zero,
      upper_succ_succ, zero_mul, zero_add] at h
    exact h
  have hz := (Matrix.mulVec_injective_iff_isUnit.mpr hB.unit)
    (hv.trans B.mulVec_zero.symm)
  let V := U.submatrix Fin.succ Fin.succ
  have hu : U = upper (U 0 0) (fun i => U 0 i.succ) V :=
    upper_eq (fun i => congrFun hz i)
  have hlevel : Level (upper (U 0 0) (fun i => U 0 i.succ) V) 0 := by
    rw [← hu]
    exact ⟨hU.1,by simpa using hU.2⟩
  obtain ⟨a,ha,hV⟩ := split_level hlevel
  have ha' : ord F (U 0 0) = 0 := by simpa using ha
  rw [hu,mul_upper] at he
  have h00 := congrArg (fun A : Mat F (n+1) => ord F (A 0 0)) he
  simp only [upper_zero_zero, ord_mul, pivot_ord, ha', add_zero, WithTop.coe_eq_coe,
    Int.natCast_inj] at h00
  refine ⟨h00,V,fun i => U 0 i.succ,⟨hV.1,by simpa using hV.2⟩,fun i => hU.1 0 i.succ,?_,?_⟩
  · ext i m
    exact congrArg (fun A : Mat F (n+1) => A i.succ m.succ) he
  · intro i
    exact congrArg (fun A : Mat F (n+1) => A 0 i.succ) he

/-- Reduce the lower block, then add multiples of the first column to
put the remaining entries of the first row in the chosen residue system. -/
theorem reduce_row {j : ℕ} {B D V : Mat F n} {r : Fin n → F}
    (hV : Good V) (he : B * V = D) (hr : ∀ i, 0 ≤ ord F (r i))
    (d : Fin (residueCard F ^ j) → F)
    (hd : ∀ x : F, 0 ≤ ord F x → ∃ i t, 0 ≤ ord F t ∧ pivot F j * t + x = d i) :
    ∃ (w : Fin n → Fin (residueCard F ^ j)) (U : Mat F (n+1)), Good U ∧
      upper (pivot F j) r B * U = upper (pivot F j) (fun i => d (w i)) D := by
  have h (i : Fin n) : 0 ≤ ord F (∑ m, r m * V m i) := by
    apply ord_sum
    intro m _
    rw [ord_mul]
    exact add_nonneg (hr m) (hV.1 m i)
  choose w t ht ht' using fun i => hd _ (h i)
  refine ⟨w, upper 1 t V, good_upper (ord_one F) ht hV, ?_⟩
  rw [mul_upper, he, mul_one, funext ht']

/-- The complete list of representatives for integral matrices of level
`k`, modulo right multiplication by integral invertible matrices. -/
theorem hermite_forms (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (n k : ℕ) :
    ∃ R : Hermite (residueCard F) n k → Mat F n,
      (∀ x, Level (R x) k) ∧
      (∀ A : Mat F n, Level A k → ∃ x U, Good U ∧ A * U = R x) ∧
      (∀ x y U, Good U → R x * U = R y → x = y) := by
  induction n generalizing k with
  | zero =>
    rw [Hermite]
    by_cases hk : k = 0
    · subst k
      rw [if_pos rfl]
      refine ⟨fun _ => 1, fun _ => ⟨Integral.one, by simp⟩, ?_, ?_⟩
      · exact fun A _ => ⟨0,1,Good.one,Subsingleton.elim _ _⟩
      · exact fun x y _ _ _ => Subsingleton.elim _ _
    · rw [if_neg hk]
      refine ⟨fun _ => 1, fun i => Fin.elim0 i, ?_, fun i => Fin.elim0 i⟩
      intro A hA
      exact (hk (by simpa [Matrix.det_fin_zero, eq_comm] using hA.2)).elim
  | succ n ih =>
    rw [Hermite]
    choose R hR hcover huniq using ih
    choose d hd hchoose hsep using residue_system F
    refine ⟨fun ⟨j,w,x⟩ => upper (pivot F j.val) (fun i => d j.val (w i)) (R (k-j.val) x),
      ?_, ?_, ?_⟩
    · rintro ⟨j,w,x⟩
      refine ⟨integral_upper (pivot_nonneg j.val) (fun i => hd _ _) (hR _ x).1,?_⟩
      dsimp only
      rw [det_upper, ord_mul, pivot_ord, (hR _ x).2, ← WithTop.coe_add, WithTop.coe_eq_coe]
      omega
    · intro A hA
      obtain ⟨j,r,B,U,hr,hB,hU,hu⟩ := reduce_first hA
      obtain ⟨x,V,hV,hv⟩ := hcover _ _ hB
      obtain ⟨w,W,hW,hw⟩ := reduce_row hV hv hr (d j.val) (hchoose _)
      refine ⟨⟨j,w,x⟩,U * W,hU.mul hW,?_⟩
      rw [← mul_assoc,hu]
      exact hw
    · rintro ⟨j,w,x⟩ ⟨j',w',x'⟩ U hU he
      obtain ⟨hj,V,t,hV,ht,hv,hrow⟩ := compare_upper (hR _ x) hU he
      have hj' : j = j' := Fin.ext hj
      subst j'
      have hx := huniq _ x x' V hV hv
      subst x'
      have hv' : V = 1 := (hR _ x).unit.mul_left_cancel (hv.trans (mul_one _).symm)
      subst V
      have hw : w = w' := by
        funext i
        apply hsep j.val _ _ (t i) (ht i)
        simpa [Matrix.one_apply] using hrow i
      subst w'
      rfl

/-- The standard compact subgroup of integral invertible matrices. -/
def K (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (n : ℕ) : Set (GroupN F n) := {g | Good g.val}

theorem good_eq :
    {A : Mat F n | Good A} =
      {A : Mat F n | ∀ i j, A i j ∈ lattice F 0} ∩
        Matrix.det ⁻¹' ((lattice F 0 : Set F) \ (lattice F 1 : Set F)) := by
  ext A
  change (Integral A ∧ ord F A.det = 0) ↔
    (∀ i j, A i j ∈ lattice F 0) ∧ A.det ∈ lattice F 0 ∧ A.det ∉ lattice F 1
  rw [show (1 : ℤ) = 0 + 1 by decide, mem_lattice_and_not_mem_succ_iff]
  simp only [Integral, mem_lattice, WithTop.coe_zero]

theorem closed_lattice (j : ℤ) : IsClosed (lattice F j : Set F) :=
  AddSubgroup.isClosed_of_isOpen (lattice F j).toAddSubgroup (lattice_isOpen F j)

theorem open_K : IsOpen (K F n) := by
  apply IsOpen.preimage (Units.continuous_val (M := Mat F n))
    (t := {A : Mat F n | Good A})
  rw [good_eq]
  refine IsOpen.inter ?_ (((lattice_isOpen F 0).sdiff (closed_lattice 1)).preimage
    continuous_id.matrix_det)
  simp only [Set.setOf_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    (lattice_isOpen F 0).preimage (continuous_id.matrix_elem i j)

theorem compact_K : IsCompact (K F n) := by
  have hc : IsCompact {A : Mat F n | Good A} := by
    rw [good_eq]
    refine IsCompact.inter_right ?_ (((closed_lattice (F := F) 0).sdiff
      (lattice_isOpen F 1)).preimage continuous_id.matrix_det)
    exact isCompact_pi_infinite fun _ => isCompact_pi_infinite fun _ => isCompact_lattice F 0
  letI : CompactSpace {A : Mat F n // Good A} := isCompact_iff_compactSpace.mp hc
  have hne (x : {A : Mat F n // Good A}) : x.val.det ≠ 0 :=
    (ord_ne_top_iff F).mp (by rw [x.property.2]; simp)
  let f := fun x => Matrix.GeneralLinearGroup.mkOfDetNeZero _ (hne x)
  have hf : Continuous f := by
    have h : Continuous (fun x : {A : Mat F n // Good A} => x.val) := continuous_subtype_val
    refine Units.continuous_iff.mpr ⟨h,?_⟩
    simp only [Matrix.GeneralLinearGroup.coe_inv,Matrix.inv_def,Ring.inverse_eq_inv]
    exact (h.matrix_det.inv₀ hne).smul h.matrix_adjugate
  have he : K F n = Set.range f := by
    ext g
    constructor
    · exact fun hg => ⟨⟨g.val,hg⟩,Units.ext rfl⟩
    · rintro ⟨x,rfl⟩
      exact x.property
  rw [he]
  exact isCompact_range hf

theorem good_inv {g : GroupN F n} (hg : g ∈ K F n) : Good (g⁻¹).val := by
  rw [Matrix.GeneralLinearGroup.coe_inv]
  exact Good.inv hg

end Column

def shell (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (b k : ℕ) : Set (GroupN F b) :=
  {g | (∀ i j, 0 ≤ ord F (g.val i j)) ∧ ord F g.val.det = ↑(k : ℤ)}

open Column in
/-- Every determinant shell is a finite disjoint union of left translates
of the integral subgroup. The columns of each representative span the
same lattice as the columns of each matrix in its translate. -/
theorem shell_decomposition (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (n k : ℕ) :
    ∃ r : Hermite (residueCard F) n k → GroupN F n,
      shell F n k = ⋃ i, (fun g => (r i)⁻¹ * g) ⁻¹' K F n ∧
      Pairwise fun i j => Disjoint ((fun g => (r i)⁻¹ * g) ⁻¹' K F n)
        ((fun g => (r j)⁻¹ * g) ⁻¹' K F n) := by
  obtain ⟨R,hR,hcover,huniq⟩ := hermite_forms F n k
  let r := fun i => Matrix.GeneralLinearGroup.mkOfDetNeZero _ (hR i).det_ne
  refine ⟨r,?_,?_⟩
  · ext g
    rw [Set.mem_iUnion]
    constructor
    · intro hg
      obtain ⟨i,U,hU,hu⟩ := hcover g.val hg
      have he : ((g⁻¹ * r i).val) = U :=
        (Level.unit (show Level g.val k from hg)).mul_left_cancel
          (show (g * (g⁻¹ * r i)).val = g.val * U by rw [mul_inv_cancel_left]; exact hu.symm)
      refine ⟨i, ?_⟩
      change Good ((r i)⁻¹ * g).val
      rw [← show (g⁻¹ * r i)⁻¹ = (r i)⁻¹ * g by simp,
        Matrix.GeneralLinearGroup.coe_inv, he]
      exact hU.inv
    · rintro ⟨i,hi⟩
      have hl : Level (r i * ((r i)⁻¹ * g)).val k := (hR i).mul hi
      rw [mul_inv_cancel_left] at hl
      exact hl
  · intro i j hij
    refine Set.disjoint_left.mpr fun g hi hj => hij ?_
    have hu : Good (((r i)⁻¹ * g) * ((r j)⁻¹ * g)⁻¹).val :=
      Good.mul hi (good_inv (g := (r j)⁻¹ * g) hj)
    apply huniq i j _ hu
    change (r i * (((r i)⁻¹ * g) * ((r j)⁻¹ * g)⁻¹)).val = (r j).val
    rw [← mul_assoc,mul_inv_cancel_left,mul_inv_rev,inv_inv,mul_inv_cancel_left]

variable {b : ℕ} [MeasurableSpace (GroupN F b)]

open Column in
/-- The Haar volume is the number of column Hermite forms times the
volume of the integral subgroup, with arbitrary Haar normalization. -/
theorem cartan_volume (μ : Measure (GroupN F b)) [BorelSpace (GroupN F b)] [μ.IsHaarMeasure]
    (h : 0 < b) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, MeasurableSet (shell F b k) ∧ μ (shell F b k) ≠ ⊤ ∧
      μ.real (shell F b k) = C * Fintype.card (Hermite (residueCard F) b k) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
  have hm : MeasurableSet (K F (m+1)) := open_K.measurableSet
  have hf : μ (K F (m+1)) < ⊤ := compact_K.measure_lt_top
  refine ⟨μ.real (K F (m+1)), ENNReal.toReal_pos (open_K.measure_pos μ ⟨1,Good.one⟩).ne' hf.ne,
    fun k => ?_⟩
  obtain ⟨r,he,hd⟩ := shell_decomposition F (m+1) k
  let S := fun i => (fun g => (r i)⁻¹ * g) ⁻¹' K F (m+1)
  have hm' (i) : MeasurableSet (S i) :=
    hm.preimage (continuous_const.mul continuous_id).measurable
  have he' (i) : μ (S i) = μ (K F (m+1)) := measure_preimage_mul _ _ _
  have hf' (i) : μ (S i) < ⊤ := (he' i).trans_lt hf
  rw [he]
  refine ⟨MeasurableSet.iUnion hm', ?_, ?_⟩
  · simpa using (measure_biUnion_lt_top (μ := μ) (f := S) (Set.finite_univ)
      (fun i _ => hf' i)).ne
  · rw [measureReal_iUnion_fintype (f := S) hd hm' (fun i => (hf' i).ne)]
    simp [Measure.real, he', mul_comm]

end

end GL3LLC.Full.LocalStandard
