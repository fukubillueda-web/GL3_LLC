import GL3LLC.LocalGJData

/-!
# Matrix lattices and their finite residue classes

The additive balls are defined entry by entry. A residue class of
invertible matrices lifts to integral invertible matrices at every
positive level. This identifies the same classes on the additive
and multiplicative sides of the integral.
-/

open LanglandsFirstMainLemma MeasureTheory

namespace GL3LLC.LocalUnram.GJ

open GodementJacquet RankThree
open scoped Classical

noncomputable section

variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- Matrices all of whose entries are in the specified fractional ideal. -/
def box (r : ℤ) : Set (Mat F) := {X | ∀ i j, X i j ∈ lattice F r}

theorem box_open (r : ℤ) : IsOpen (box F r) := by
  simp only [box, Set.setOf_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    (lattice_isOpen F r).preimage (continuous_id.matrix_elem i j)

theorem box_compact (r : ℤ) : IsCompact (box F r) :=
  isCompact_pi_infinite fun _ => isCompact_pi_infinite fun _ =>
    IwahoriTopology.isCompact_lattice F r

theorem box_zero (r : ℤ) : (0 : Mat F) ∈ box F r := by
  intro i j
  simp

theorem box_add {r : ℤ} {X Y : Mat F} (h : X ∈ box F r) (h' : Y ∈ box F r) :
    X + Y ∈ box F r :=
  fun i j => add_mem_lattice F (h i j) (h' i j)

theorem box_sub {r : ℤ} {X Y : Mat F} (h : X ∈ box F r) (h' : Y ∈ box F r) :
    X - Y ∈ box F r :=
  fun i j => sub_mem_lattice F (h i j) (h' i j)

theorem box_mul {r s : ℤ} {X Y : Mat F} (h : X ∈ box F r) (h' : Y ∈ box F s) :
    X * Y ∈ box F (r+s) := by
  intro i j
  rw [Matrix.mul_apply]
  exact sum_mem_lattice F fun k _ => mul_mem_lattice F (h i k) (h' k j)

theorem box_trace {r : ℤ} {X : Mat F} (h : X ∈ box F r) : X.trace ∈ lattice F r :=
  sum_mem_lattice F fun i _ => h i i

theorem box_add_iff {r : ℤ} {Z : Mat F} (hZ : Z ∈ box F r) (X : Mat F) :
    Z + X ∈ box F r ↔ X ∈ box F r :=
  ⟨fun h => by simpa using box_sub F h hZ, box_add F hZ⟩

theorem box_local {f : Mat F → ℂ} {r : ℤ}
    (h : ∀ Z ∈ box F r, ∀ X, f (Z+X) = f X) : IsLocallyConstant f := by
  rw [IsLocallyConstant.iff_exists_open]
  intro X
  refine ⟨(fun Y => Y-X) ⁻¹' box F r, (box_open F r).preimage
    (continuous_id.sub continuous_const), by simpa using box_zero F r, ?_⟩
  intro Y hY
  simpa using h (Y-X) hY X

abbrev intMat := Mat (ringOfIntegers F)

abbrev embed : intMat F →+* Mat F := (ringOfIntegers F).subtype.mapMatrix

abbrev red (M : ℕ) : intMat F →+* Mat (R F M) := (CloseFields.reduce F M).mapMatrix

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem embed_injective : Function.Injective (embed F) := by
  intro A B he
  ext i j
  exact congrArg (fun X : Mat F => X i j) he

theorem embed_mem (A : intMat F) : embed F A ∈ box F 0 :=
  fun i j => (mem_lattice_zero_iff F).mpr (A i j).property

theorem box_lift {X : Mat F} (hx : X ∈ box F 0) : ∃ A, embed F A = X :=
  ⟨Matrix.of fun i j => ⟨X i j,(mem_lattice_zero_iff F).mp (hx i j)⟩,rfl⟩

theorem red_eq (M : ℕ) (A B : intMat F) :
    red F M A = red F M B ↔ embed F A - embed F B ∈ box F M := by
  constructor
  · intro he i j
    exact (CloseFields.reduce_eq_iff F M _ _).mp
      (congrArg (fun X : Mat (R F M) => X i j) he)
  · intro h
    ext i j
    exact (CloseFields.reduce_eq_iff F M _ _).mpr (h i j)

theorem red_surjective (M : ℕ) : Function.Surjective (red F M) := by
  intro X
  refine ⟨X.map (Function.surjInv (CloseFields.reduce_surjective F M)),?_⟩
  ext i j
  exact Function.surjInv_eq (CloseFields.reduce_surjective F M) _

theorem red_unit {M : ℕ} (hm : 0 < M) {A : intMat F} (h : IsUnit (red F M A)) :
    IsUnit A.det := by
  let f : R F M →+* ResidueField F := Ideal.Quotient.factor (Ideal.pow_le_self hm.ne')
  have hf : Function.Surjective f := Ideal.Quotient.factor_surjective _
  letI : Nontrivial (R F M) := hf.nontrivial
  letI : IsLocalHom (CloseFields.reduce F M) :=
    IsLocalHom.of_surjective _ (CloseFields.reduce_surjective F M)
  apply IsUnit.of_map (CloseFields.reduce F M)
  rw [RingHom.map_det]
  exact (Matrix.isUnit_iff_isUnit_det _).mp h

/-- A single additive matrix residue class. -/
def cell {M : ℕ} (x : Mat (R F M)) : Set (Mat F) :=
  {X | ∃ A, embed F A = X ∧ red F M A = x}

theorem cell_eq {M : ℕ} (A : intMat F) :
    cell F (red F M A) = (fun X => X - embed F A) ⁻¹' box F M := by
  ext X
  constructor
  · rintro ⟨B,rfl,hB⟩
    exact (red_eq F M B A).mp hB
  · intro h
    have hx : X ∈ box F 0 := by
      have h' : X - embed F A ∈ box F 0 :=
        fun i j => lattice_antitone F (Int.natCast_nonneg M) (h i j)
      simpa using box_add F h' (embed_mem F A)
    obtain ⟨B,rfl⟩ := box_lift F hx
    exact ⟨B,rfl,(red_eq F M B A).mpr h⟩

theorem cell_open {M : ℕ} (x : Mat (R F M)) : IsOpen (cell F x) := by
  obtain ⟨A,rfl⟩ := red_surjective F M x
  rw [cell_eq]
  exact (box_open F M).preimage (continuous_id.sub continuous_const)

theorem cell_compact {M : ℕ} (x : Mat (R F M)) : IsCompact (cell F x) := by
  obtain ⟨A,rfl⟩ := red_surjective F M x
  have he : cell F (red F M A) = (fun X => X + embed F A) '' box F M := by
    rw [cell_eq]
    ext X
    constructor
    · exact fun h => ⟨X-embed F A,h,sub_add_cancel _ _⟩
    · rintro ⟨Z,hZ,rfl⟩
      simpa using hZ
  rw [he]
  exact (box_compact F M).image (continuous_id.add continuous_const)

theorem cell_disjoint {M : ℕ} {x y : Mat (R F M)} (h : x ≠ y) :
    Disjoint (cell F x) (cell F y) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨A,rfl,rfl⟩ ⟨B,hB,rfl⟩
  exact h (congrArg _ (embed_injective F hB).symm)

theorem cell_shift {M : ℕ} (x : Mat (R F M)) {Z : Mat F} (hZ : Z ∈ box F M) (X : Mat F) :
    Z + X ∈ cell F x ↔ X ∈ cell F x := by
  obtain ⟨A,rfl⟩ := red_surjective F M x
  rw [cell_eq,Set.mem_preimage,Set.mem_preimage,add_sub_assoc,box_add_iff F hZ]

theorem cell_measure [MeasurableSpace (Mat F)] [BorelSpace (Mat F)]
    (μ : Measure (Mat F)) [μ.IsAddHaarMeasure] {M : ℕ} (x : Mat (R F M)) :
    μ (cell F x) = μ (box F M) := by
  obtain ⟨A,rfl⟩ := red_surjective F M x
  rw [cell_eq,show (fun X => X - embed F A) = (fun X => -embed F A + X) from
    funext (fun X => by abel), measure_preimage_add]

/-- Every matrix in a unit class lifts to an element of K. -/
theorem unit_cell {M : ℕ} (hm : 0 < M) (x : GM F M) (X : Mat F) :
    X ∈ cell F x.val ↔ ∃ k : K F, (includeK F k).val = X ∧ reduce F M k = x := by
  constructor
  · rintro ⟨A,rfl,hA⟩
    have hu : IsUnit (red F M A) := hA.symm ▸ x.isUnit
    exact ⟨Matrix.GeneralLinearGroup.mk'' A (red_unit F hm hu),rfl,Units.ext hA⟩
  · rintro ⟨k,rfl,rfl⟩
    exact ⟨k.val,rfl,rfl⟩

theorem reduce_onto {M : ℕ} (hm : 0 < M) : Function.Surjective (reduce F M) := by
  intro x
  obtain ⟨A,hA⟩ := red_surjective F M x.val
  obtain ⟨k,_,h⟩ := (unit_cell F hm x (embed F A)).mp ⟨A,rfl,hA⟩
  exact ⟨k,h⟩

end
end GL3LLC.LocalUnram.GJ
