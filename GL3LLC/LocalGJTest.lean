import GL3LLC.LocalGJFourier

/-!
# Lifting a finite test and computing its dual

The Fourier transform is supported on the inverse lattice. At the
scaled integral matrices in this lattice, the trace pairing descends
to the finite pairing defined using a lift of the trace.
-/

open LanglandsFirstMainLemma MeasureTheory

namespace GL3LLC.LocalUnram.GJ

open GodementJacquet RankThree
open scoped Classical

noncomputable section

variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

variable {M : ℕ}

/-- Extend a finite test function by zero off the unit residue classes. -/
def liftTest (Φ : GM F M → ℂ) (X : Mat F) : ℂ :=
  ∑ x, if X ∈ cell F x.val then Φ x else 0

theorem lift_value (Φ : GM F M → ℂ) {x : GM F M} {X : Mat F} (h : X ∈ cell F x.val) :
    liftTest F Φ X = Φ x := by
  unfold liftTest
  rw [Finset.sum_eq_single x,if_pos h]
  · intro y _ hy
    exact if_neg (Set.disjoint_left.mp (cell_disjoint F (show x.val ≠ y.val from
      fun he => hy (Units.ext he.symm))) h)
  · simp

theorem lift_support (Φ : GM F M → ℂ) (X : Mat F) (hx : liftTest F Φ X ≠ 0) :
    ∃ x : GM F M, X ∈ cell F x.val := by
  by_contra! h
  exact hx (Finset.sum_eq_zero fun i _ => if_neg (h i))

theorem lift_shift (Φ : GM F M → ℂ) (Z : Mat F) (hZ : Z ∈ box F M) (X : Mat F) :
    liftTest F Φ (Z+X) = liftTest F Φ X := by
  simp only [liftTest,cell_shift F _ hZ X]

theorem lift_schwartz (Φ : GM F M → ℂ) : Schwartz F (liftTest F Φ) := by
  refine ⟨box_local F (lift_shift F Φ),box F 0,box_compact F 0,?_⟩
  intro X h
  by_contra hx
  obtain ⟨_,A,rfl,_⟩ := lift_support F Φ X hx
  exact h (embed_mem F A)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem scalar_mul (u : Fˣ) (g : Group3 F) :
    (scalar F u * g).val = (u:F) • g.val := by
  change algebraMap F (Mat F) (u:F) * g.val = _
  rw [Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem scalar_commute (u : Fˣ) (g : Group3 F) :
    scalar F u * g = g * scalar F u :=
  Units.ext (Algebra.commutes (u:F) g.val)

/-- The scalar parameter of the nth dual shell. -/
def scale (π : Fˣ) (M n : ℕ) : Fˣ := π ^ ((n:ℤ)-M)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem scale_val (π : Fˣ) (M n : ℕ) :
    (scale F π M n : F) = (π:F)^n / (π:F)^M := by
  rw [scale,Units.val_zpow_eq_zpow_val,zpow_sub₀ π.ne_zero,zpow_natCast,zpow_natCast]

variable (π : Fˣ) (hπ : ord F (π:F) = 1)
  (ψ : LocalAddCharData F) (hψ : ψ.conductor = 0)

include hπ in
theorem scale_ord (M n : ℕ) :
    ord F (scale F π M n : F) = ↑((n:ℤ)-M) := by
  rw [scale_val,ord_div,ord_pow,ord_pow,hπ,WithTop.LinearOrderedAddCommGroup.coe_sub]
  simp

include hπ in
theorem scaled_mem (M n : ℕ) (k : K F) :
    (scalar F (scale F π M n) * includeK F k).val ∈ box F (-(M:ℤ)) := by
  rw [scalar_mul]
  have h : (scale F π M n : F) ∈ lattice F ((n:ℤ)-M) :=
    (mem_lattice F).mpr (scale_ord F π hπ M n).ge
  intro i j
  exact lattice_antitone F (by omega : -(M:ℤ) ≤ ((n:ℤ)-M)+0)
    (mul_mem_lattice F h (embed_mem F k.val i j))

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem trace_embed (A : intMat F) : (embed F A).trace = (A.trace : F) :=
  (map_sum (ringOfIntegers F).subtype _ _).symm

theorem trace_red (M : ℕ) (A : intMat F) :
    (red F M A).trace = CloseFields.reduce F M A.trace :=
  (map_sum (CloseFields.reduce F M) _ _).symm

include hπ hψ in
theorem phase_lift (n : ℕ) (k : K F) {x : GM F M} {X : Mat F} (hx : X ∈ cell F x.val) :
    (ψ.character (X * (scalar F (scale F π M n) * includeK F k).val).trace : ℂ) =
      matrixPhase F M π ψ n (x * reduce F M k) := by
  obtain ⟨A,rfl,hA⟩ := hx
  let B := A * k.val
  let y := x * reduce F M k
  let t : ringOfIntegers F := (Ideal.Quotient.mk_surjective y.val.trace).choose
  have ht : CloseFields.reduce F M t = y.val.trace :=
    (Ideal.Quotient.mk_surjective y.val.trace).choose_spec
  have he : CloseFields.reduce F M B.trace = CloseFields.reduce F M t := by
    rw [← trace_red,ht,show B = A * k.val from rfl,map_mul,hA]
    rfl
  have he' := (CloseFields.reduce_eq_iff F M _ _).mp he
  have hp : (π:F)^n ∈ lattice F (n:ℤ) := by rw [mem_lattice,ord_pow,hπ]; simp
  have hp' : ord F ((π:F)^M) = ↑(M:ℤ) := by rw [ord_pow,hπ]; simp
  have hv : ψ.character (((π:F)^n * ((B.trace:F) - t)) / (π:F)^M) = 1 := by
    apply (ψ.trivialOnLattice_iff 0).mpr (by omega)
    rw [div_mem_lattice_iff F _ _ _ _ hp']
    exact lattice_antitone F (by omega) (mul_mem_lattice F hp he')
  rw [mul_sub,sub_div] at hv
  change ψ.character.toAddChar _ = _ at hv
  rw [ψ.character.toAddChar.map_sub_eq_div] at hv
  rw [scalar_mul,mul_smul_comm,Matrix.trace_smul,smul_eq_mul,scale_val]
  have hB : embed F A * (includeK F k).val = embed F B := (map_mul (embed F) A k.val).symm
  rw [hB,trace_embed,div_mul_eq_mul_div]
  exact congrArg Units.val (div_eq_one.mp hv)

variable [MeasurableSpace (Mat F)] [BorelSpace (Mat F)]
  (μ : Measure (Mat F)) [μ.IsAddHaarMeasure]

include hπ hψ in
theorem fourier_scaled (hd : SelfDual F ψ μ) (Φ : GM F M → ℂ) (n : ℕ) (k : K F) :
    fourier F ψ μ (liftTest F Φ) (scalar F (scale F π M n) * includeK F k).val =
      ((residueCard F : ℂ)^(9*M))⁻¹ *
        ∑ x, Φ x * matrixPhase F M π ψ n (x * reduce F M k) := by
  rw [← box_volume F ψ hψ μ hd, GodementJacquet.fourier]
  let Y := (scalar F (scale F π M n) * includeK F k).val
  refine (integrate_partition μ (fun x : GM F M => cell F x.val) (box F M)
    (fun X => liftTest F Φ X * (ψ.character (X*Y).trace : ℂ))
    (fun x => Φ x * matrixPhase F M π ψ n (x*reduce F M k))
    (fun x => (cell_open F x.val).measurableSet) (box_compact F M).measure_ne_top
    (fun x => cell_measure F μ x.val)
    (fun _ _ h => cell_disjoint F (fun he => h (Units.ext he))) ?_ ?_).2
  · intro x X hx
    rw [lift_value F Φ hx,phase_lift F π hπ ψ hψ n k hx]
  · intro X hx
    exact lift_support F Φ _ (left_ne_zero_of_mul hx)

end
end GL3LLC.LocalUnram.GJ
