import GL3LLC.BoundaryIntegralBasis
import GL3LLC.Section17IwahoriTrace

open LanglandsFirstMainLemma

namespace GL3LLC.Section17ScalarApproximation

/-! Actual scalar selection for conductor lowering in a totally ramified
cubic field. The scalar is obtained by lifting the residue of the normalized
parameter, and its exact order is proved from the depth-one error. -/

variable (F E : Type*) [Field F] [Field E]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [ValuativeExtension F E] [Module.Finite F E]

/-- A cubic parameter of order `-3*a` has a base-field scalar approximation
of exact order `-a`, with normalized error in the first extension lattice. -/
theorem exists_scalar_approximation
    (hram : ramificationIndex F E = 3) (hres : residueDegree F E = 1)
    (a : ℕ) (pi : F) (hpi : ord F pi = (1 : WithTop ℤ))
    (beta : E) (hbeta : ord E beta = ((-(3 * (a : ℤ)) : ℤ) : WithTop ℤ)) :
    ∃ b : F, ord F b = ((-(a : ℤ) : ℤ) : WithTop ℤ) ∧
      algebraMap F E (pi ^ a) * (beta - algebraMap F E b) ∈ lattice E 1 := by
  have hpi0 : pi ≠ 0 := (ord_ne_top_iff F).mp (by simp [hpi])
  have hscale : ord E (algebraMap F E (pi ^ a)) =
      ((3 * (a : ℤ) : ℤ) : WithTop ℤ) := by
    rw [ord_algebraMap, hram, ord_pow, hpi]
    simp only [nsmul_one]
    change (3 : ℕ) • ((a : ℤ) : WithTop ℤ) =
      ((3 * (a : ℤ) : ℤ) : WithTop ℤ)
    rw [← WithTop.coe_nsmul]
    norm_num
  let x : E := algebraMap F E (pi ^ a) * beta
  have hxord : ord E x = 0 := by
    dsimp [x]
    rw [ord_mul, hscale, hbeta]
    rw [← WithTop.coe_add]
    norm_num
  have hx : x ∈ lattice E 0 := (mem_lattice E).2 (le_of_eq hxord.symm)
  obtain ⟨u, hu⟩ := BoundaryIntegralBasis.lift_digit_mul_sub_mem_lattice_succ
    F E hres 0 x 1 hx (by simp)
  have herr : x - algebraMap F E (u : F) ∈ lattice E 1 := by
    simpa only [mul_one, zero_add] using hu
  have herrpos : (0 : WithTop ℤ) < ord E (x - algebraMap F E (u : F)) :=
    lt_of_lt_of_le (by norm_num) herr
  have hne : ord E x ≠ ord E (-(x - algebraMap F E (u : F))) := by
    rw [hxord, ord_neg]
    exact ne_of_lt herrpos
  have huE : ord E (algebraMap F E (u : F)) = 0 := by
    rw [show algebraMap F E (u : F) = x + -(x - algebraMap F E (u : F)) by ring,
      ord_add_eq_min E hne, hxord, ord_neg, min_eq_left herrpos.le]
  have huF : ord F (u : F) = 0 := by
    apply le_antisymm
    · have h := (ord_algebraMap_le_iff F E (u : F) 1).mp
        (by simp [huE])
      simpa only [ord_one] using h
    · have h := (ord_algebraMap_le_iff F E 1 (u : F)).mp
        (by simp [huE])
      simpa only [ord_one] using h
  let b : F := (u : F) / pi ^ a
  have hb : ord F b = ((-(a : ℤ) : ℤ) : WithTop ℤ) := by
    dsimp [b]
    rw [ord_div, huF, ord_pow, hpi]
    simp
  have hscale0 : algebraMap F E (pi ^ a) ≠ 0 :=
    (map_ne_zero (algebraMap F E)).2 (pow_ne_zero a hpi0)
  have hid : algebraMap F E (pi ^ a) * (beta - algebraMap F E b) =
      x - algebraMap F E (u : F) := by
    dsimp [b, x]
    rw [map_div₀]
    field_simp [hscale0]
  exact ⟨b, hb, by rw [hid]; exact herr⟩

/-- Under an actual algebra embedding which carries the first field lattice
to the Iwahori radical, the selected scalar supplies the matrix radical
approximation required by the conductor-lowering trace calculation. -/
theorem exists_iwahori_scalar_approximation
    (hram : ramificationIndex F E = 3) (hres : residueDegree F E = 1)
    (a : ℕ) (pi : F) (hpi : ord F pi = (1 : WithTop ℤ))
    (beta : E) (hbeta : ord E beta = ((-(3 * (a : ℤ)) : ℤ) : WithTop ℤ))
    (emb : E →ₐ[F] Matrix (Fin 3) (Fin 3) F)
    (hrad : ∀ x : E, x ∈ lattice E 1 →
      Section17IwahoriTrace.IsIwahoriRadical F (emb x)) :
    ∃ b : F, ord F b = ((-(a : ℤ) : ℤ) : WithTop ℤ) ∧
      Section17IwahoriTrace.IsIwahoriRadical F
        (pi ^ a • (emb beta - b • 1)) := by
  obtain ⟨b, hb, herr⟩ := exists_scalar_approximation
    F E hram hres a pi hpi beta hbeta
  have hmatrix := hrad _ herr
  have hid : emb (algebraMap F E (pi ^ a) * (beta - algebraMap F E b)) =
      pi ^ a • (emb beta - b • 1) := by
    rw [← Algebra.smul_def, map_smul, map_sub, emb.commutes]
    rw [Algebra.algebraMap_eq_smul_one]
  rw [hid] at hmatrix
  exact ⟨b, hb, hmatrix⟩

end GL3LLC.Section17ScalarApproximation
