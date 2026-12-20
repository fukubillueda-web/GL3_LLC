import GL3LLC.BoundaryCharacterExtension
import GL3LLC.CubicResidueData
import GL3LLC.TorusProduct

/-!
# Lifting the initial character in the boundary construction

For a totally ramified cubic extension, the product of the base scalars
and the principal units consists of exactly those elements of order
divisible by three. A parameter of order prime to three represents a
generator of the quotient. The prescribed value on that parameter
extends continuously once its cube is compatible.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.BoundaryCharacterExtension

open CubicResidueData LocalCorrectionCharacter

noncomputable section

variable (F E : Type) [Field F] [Field E]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [ValuativeExtension F E] [Module.Finite F E]
  (hdeg : Module.finrank F E = 3) (hres : residueDegree F E = 1)

local notation "ι₃" => Units.map (RingHom.toMonoidHom (algebraMap F E))

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeExtension F E] [Module.Finite F E] in
private theorem normalizes (t : Fˣ) (k : Eˣ) (hk : k ∈ unitFiltration E 1) :
    ι₃ t * k * (ι₃ t)⁻¹ ∈ unitFiltration E 1 := by
  rwa [mul_comm (ι₃ t), mul_inv_cancel_right]

private def scalarProduct : Subgroup Eˣ :=
  TorusProduct.prod ι₃ (unitFiltration E 1) (normalizes F E)

include hdeg hres in
private theorem principal_of_scalar (t : Fˣ) (ht : ι₃ t ∈ unitFiltration E 1) :
    t ∈ unitFiltration F 1 := by
  have h : algebraMap F E ((t : F) - 1) ∈ lattice E 1 := by
    rw [map_sub, map_one]
    exact (mem_unitFiltration_succ_iff_sub_mem_lattice E 0 _).mp ht
  apply (mem_unitFiltration_succ_iff_sub_mem_lattice F 0 _).mpr
  change (t : F) - 1 ∈ lattice F 1
  by_cases he : (t : F) - 1 = 0
  · rw [he]
    exact (lattice F 1).zero_mem
  obtain ⟨d, hd⟩ := WithTop.ne_top_iff_exists.mp ((ord_ne_top_iff F).mpr he)
  rw [mem_lattice, ord_algebraMap, ramification_three F E hdeg hres, ← hd,
    ← WithTop.coe_nsmul, WithTop.coe_le_coe, nsmul_eq_mul] at h
  rw [mem_lattice, ← hd, WithTop.coe_le_coe]
  omega

include hdeg hres in
private theorem scalar_order (t : Fˣ) :
    unitGroupOrderOfUnit E (ι₃ t) = 3 * unitGroupOrderOfUnit F t := by
  apply WithTop.coe_eq_coe.mp
  rw [← unitGroupOrderOfUnit_spec]
  change ord E (algebraMap F E (t : F)) = _
  rw [ord_algebraMap, ramification_three F E hdeg hres, unitGroupOrderOfUnit_spec,
    ← WithTop.coe_nsmul, nsmul_eq_mul]
  norm_num

include hdeg hres in
private theorem unit_mem_scalarProduct (u : Eˣ) (hu : u ∈ unitGroup E) :
    u ∈ scalarProduct F E := by
  have hu0 := (mem_unitGroup_iff_ord_eq_zero E u).mp hu
  let a : ringOfIntegers E :=
    ⟨(u : E), (mem_lattice_zero_iff E).mp (by rw [mem_lattice, hu0]; simp)⟩
  let z := (commonResidue F E hdeg hres).symm (residueMap E a)
  have hz : z ≠ 0 := by
    intro h
    have hz' : residueMap E a = 0 := by
      simpa [z] using h
    have ho : (u : E) ∈ lattice E 1 := (residueMap_eq_zero_iff E a).mp hz'
    rw [mem_lattice, hu0, ← WithTop.coe_zero, WithTop.coe_le_coe] at ho
    omega
  let t := teichmullerUnit F z hz
  have ht : ι₃ t ∈ unitGroup E := by
    have ht0 := (mem_unitGroup_iff_ord_eq_zero F t).mp (teichmullerUnit_mem_unitGroup F z hz)
    apply (mem_unitGroup_iff_ord_eq_zero E _).mpr
    change ord E (algebraMap F E (t : F)) = _
    rw [ord_algebraMap, ht0, smul_zero]
  refine ⟨t, u / ι₃ t, ?_, (mul_div_cancel _ _).symm⟩
  apply (div_mem_unitFiltration_iff_congruentAtDepth E 1 u (ι₃ t) hu ht).mpr
  let b := teichmuller F z
  have he : residueMap E a = extensionResidueMap F E (residueMap F b) := by
    rw [residueMap_teichmuller, ← commonResidue_apply F E hdeg hres]
    exact ((commonResidue F E hdeg hres).apply_symm_apply _).symm
  apply (residueMap_eq_residueMap_iff E a
    (algebraMap (ringOfIntegers F) (ringOfIntegers E) b)).mp
  exact he.trans (Valuation.HasExtension.algebraMap_residue_eq_residue_algebraMap
    (ValuativeRel.valuation F) (ValuativeRel.valuation E) b)

private theorem order_div (x y : Eˣ) :
    unitGroupOrderOfUnit E (x / y) = unitGroupOrderOfUnit E x - unitGroupOrderOfUnit E y := by
  rw [eq_sub_iff_add_eq, ← unitGroupOrderOfUnit_mul, div_mul_cancel]

include hdeg hres in
private theorem mem_scalarProduct (x : Eˣ) :
    x ∈ scalarProduct F E ↔ (3 : ℤ) ∣ unitGroupOrderOfUnit E x := by
  constructor
  · rintro ⟨t, u, hu, rfl⟩
    have hu0 : unitGroupOrderOfUnit E u = 0 := by
      apply WithTop.coe_eq_coe.mp
      rw [← unitGroupOrderOfUnit_spec, WithTop.coe_zero]
      exact (mem_unitGroup_iff_ord_eq_zero E u).mp (unitFiltration_le_unitGroup E 1 hu)
    rw [unitGroupOrderOfUnit_mul, hu0, add_zero, scalar_order F E hdeg hres]
    exact dvd_mul_right _ _
  · rintro ⟨n, hn⟩
    obtain ⟨a, ha⟩ := exists_ord_eq F n
    let t := Units.mk0 a ((ord_ne_top_iff F).mp (by rw [ha]; simp))
    have ht : unitGroupOrderOfUnit F t = n :=
      WithTop.coe_eq_coe.mp ((unitGroupOrderOfUnit_spec F t).symm.trans ha)
    have hu : x / ι₃ t ∈ unitGroup E := by
      rw [mem_unitGroup_iff_ord_eq_zero, unitGroupOrderOfUnit_spec, order_div,
        scalar_order F E hdeg hres, ht, hn, sub_self, WithTop.coe_zero]
    have hx := (scalarProduct F E).mul_mem (unit_mem_scalarProduct F E hdeg hres _ hu)
      (TorusProduct.mem_prod ι₃ _ (normalizes F E) t)
    rwa [div_mul_cancel] at hx

variable (m : ℕ) (hp : ¬ 3 ∣ m) (γ : Eˣ) (hγ : ord E (γ : E) = ((-(m : ℤ)) : WithTop ℤ))

include hγ in
private theorem order_gamma (n : ℕ) :
    unitGroupOrderOfUnit E (γ ^ n) = -(n : ℤ) * m := by
  apply WithTop.coe_eq_coe.mp
  rw [← unitGroupOrderOfUnit_spec, Units.val_pow_eq_pow_val, ord_pow, hγ,
    show -((m : ℤ) : WithTop ℤ) = ((-(m : ℤ) : ℤ) : WithTop ℤ) by rfl,
    ← WithTop.coe_nsmul, nsmul_eq_mul, mul_neg, neg_mul]

include hdeg hres hp hγ in
private theorem factor (x : Eˣ) :
    ∃ y : scalarProduct F E × Fin 3, x = y.1.val * γ ^ y.2.val := by
  have h : (3 : ℤ) ∣ unitGroupOrderOfUnit E x ∨
      (3 : ℤ) ∣ unitGroupOrderOfUnit E x + m ∨
      (3 : ℤ) ∣ unitGroupOrderOfUnit E x + 2 * m := by
    have hm : (m : ℤ) % 3 = 1 ∨ (m : ℤ) % 3 = 2 := by omega
    have hx : unitGroupOrderOfUnit E x % 3 = 0 ∨ unitGroupOrderOfUnit E x % 3 = 1 ∨
        unitGroupOrderOfUnit E x % 3 = 2 := by omega
    rcases hm with hm | hm <;> rcases hx with hx | hx | hx <;> omega
  have hi : ∃ i : Fin 3, (3 : ℤ) ∣ unitGroupOrderOfUnit E x - -(i.val : ℤ) * m := by
    rcases h with h | h | h
    · exact ⟨0, by simpa using h⟩
    · exact ⟨1, by simpa using h⟩
    · exact ⟨2, by norm_num; exact h⟩
  obtain ⟨i, hi⟩ := hi
  have hy : x / γ ^ i.val ∈ scalarProduct F E := by
    rwa [mem_scalarProduct F E hdeg hres, order_div, order_gamma E m γ hγ]
  exact ⟨(⟨_, hy⟩, i), (div_mul_cancel _ _).symm⟩

/-- The three valuation classes realized by the chosen parameter. -/
private def decomposition : CubicDecomposition Eˣ where
  H := scalarProduct F E
  gamma := γ
  cube_mem := by
    rw [mem_scalarProduct F E hdeg hres, order_gamma E m γ hγ]
    norm_num
  repr x := (factor F E hdeg hres m hp γ hγ x).choose
  repr_spec x := (factor F E hdeg hres m hp γ hγ x).choose_spec
  unique := by
    intro u v i j he
    have hu := (mem_scalarProduct F E hdeg hres _).mp u.property
    have hv := (mem_scalarProduct F E hdeg hres _).mp v.property
    have h := congrArg (unitGroupOrderOfUnit E) he
    rw [unitGroupOrderOfUnit_mul, unitGroupOrderOfUnit_mul, order_gamma E m γ hγ,
      order_gamma E m γ hγ] at h
    have hij : i = j := by
      fin_cases i <;> fin_cases j <;> norm_num at h ⊢ <;> omega
    subst j
    exact ⟨Subtype.ext (mul_right_cancel he), rfl⟩

include hdeg hres hp hγ in
/-- The principal-unit and scalar restrictions together with the value on
the parameter determine a unique continuous quasi-character. -/
theorem exists_unique (ω : ContinuousQuasiChar F) (μ : unitFiltration E 1 →* ℂˣ)
    (h : ℕ) (htriv : ∀ u : unitFiltration E 1, u.val ∈ unitFiltration E (h+1) → μ u = 1)
    (hagree : ∀ t ∈ unitFiltration F 1, ∀ ht : ι₃ t ∈ unitFiltration E 1, μ ⟨ι₃ t, ht⟩ = ω t)
    (A : Fˣ) (hA : γ ^ 3 / ι₃ A ∈ unitFiltration E 1)
    (z : ℂˣ) (hz : z ^ 3 = ω A * μ ⟨_, hA⟩) :
    ∃! χ : ContinuousQuasiChar E, (∀ u : unitFiltration E 1, χ u.val = μ u) ∧
      (∀ t : Fˣ, χ (ι₃ t) = ω t) ∧ χ γ = z := by
  let D := decomposition F E hdeg hres m hp γ hγ
  have hbase : ∀ t : Fˣ, ι₃ t ∈ D.H := TorusProduct.mem_prod ι₃ _ (normalizes F E)
  have hU : unitFiltration E 1 ≤ D.H := TorusProduct.le_prod ι₃ _ (normalizes F E)
  obtain ⟨φ, ⟨hφF, hφU⟩, hφuniq⟩ :=
    TorusProduct.exists_unique ι₃ _ (normalizes F E) μ ω.toMonoidHom
      (fun t k => congrArg μ (Subtype.ext (by
        change ι₃ t * k.val * (ι₃ t)⁻¹ = k.val
        rw [mul_comm (ι₃ t), mul_inv_cancel_right])))
      (fun t ht => (hagree t (principal_of_scalar F E hdeg hres t ht) ht).symm)
  have hz' : z ^ 3 = ω A * φ ⟨_, hU hA⟩ :=
    hz.trans (congrArg (ω A * ·) (hφU ⟨_, hA⟩).symm)
  obtain ⟨χ, ⟨hχ, hχF, hχγ⟩, hχuniq⟩ :=
    existsUnique_boundary_character D ι₃ ω.toMonoidHom φ hbase hφF A _
      (hU hA) (mul_div_cancel _ _).symm z hz'
  have hχU (u : unitFiltration E 1) : χ u.val = μ u :=
    (hχ ⟨_, hU u.property⟩).trans (hφU u)
  have hcont : Continuous χ := by
    apply continuous_of_continuousAt_one χ
    apply (continuousAt_const (y := (1 : ℂˣ))).congr
    apply (unitFiltration_hasBasis_nhds_one E).mem_iff.mpr
    refine ⟨h, trivial, ?_⟩
    intro u hu
    exact ((hχU ⟨u, unitFiltration_antitone E (by omega) hu⟩).trans (htriv _ hu)).symm
  refine ⟨⟨χ, hcont⟩, ⟨hχU, fun t => DFunLike.congr_fun hχF t, hχγ⟩, ?_⟩
  rintro χ' ⟨hU', hF', hγ'⟩
  have hφ' : χ'.toMonoidHom.comp D.H.subtype = φ :=
    hφuniq _ ⟨hF', hU'⟩
  have he : χ'.toMonoidHom = χ :=
    hχuniq _ ⟨fun u => DFunLike.congr_fun hφ' u, MonoidHom.ext hF', hγ'⟩
  exact ContinuousMonoidHom.ext (fun u => DFunLike.congr_fun he u)

end

end GL3LLC.BoundaryCharacterExtension
