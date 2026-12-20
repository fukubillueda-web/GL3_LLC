import GL3LLC.CloseFieldData

/-!
# Multiplicative transport for close fields

The marked uniformizers identify the valuation factors. Divisibility by
their powers identifies every unit layer through the truncation depth.
A character trivial there descends along the resulting relation, with
its exact conductor preserved.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.CloseFields.Proximity

variable {F K : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {n : ℕ} (C : Proximity F K n) (hn : 0 < n)

private theorem lattice_of_reduce {u : ringOfIntegers F} {v : ringOfIntegers K}
    (h : C.iso (reduce F n u) = reduce K n v) {d : ℕ} (hd : d ≤ n)
    (hu : (u : F) ∈ lattice F d) : (v : K) ∈ lattice K d := by
  have hl := (ord_eq_one_iff_isUniformizer F _).mp C.ord_left
  have hr := (ord_eq_one_iff_isUniformizer K _).mp C.ord_right
  rw [lattice_eq_uniformizer_zpow_smul F hl, Submodule.mem_smul_pointwise_iff_exists] at hu
  obtain ⟨a, ha, ha'⟩ := hu
  let w : ringOfIntegers F := ⟨a, (mem_lattice_zero_iff F).mp ha⟩
  have hw : C.left ^ d * w = u := by
    apply Subtype.ext
    change (C.left : F) ^ d * a = (u : F)
    simpa only [zpow_natCast, smul_eq_mul] using ha'
  obtain ⟨b, hb⟩ := reduce_surjective K n (C.iso (reduce F n w))
  have he : reduce K n (C.right ^ d * b) = reduce K n v := by
    rw [← h, ← hw, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, C.uniformizer, hb]
  have hdiff := (reduce_eq_iff K n _ _).mp he
  have hmem : ((C.right ^ d * b : ringOfIntegers K) : K) ∈ lattice K d := by
    rw [lattice_eq_uniformizer_zpow_smul K hr, Submodule.mem_smul_pointwise_iff_exists]
    exact ⟨b, (mem_lattice_zero_iff K).mpr b.property, by rw [smul_eq_mul, zpow_natCast]; rfl⟩
  simpa only [sub_sub_cancel] using
    sub_mem_lattice K hmem (lattice_antitone K (by exact_mod_cast hd) hdiff)

theorem lattice_iff {u : ringOfIntegers F} {v : ringOfIntegers K}
    (h : C.iso (reduce F n u) = reduce K n v) {d : ℕ} (hd : d ≤ n) :
    (u : F) ∈ lattice F d ↔ (v : K) ∈ lattice K d :=
  ⟨C.lattice_of_reduce h hd, C.symm.lattice_of_reduce (C.iso.symm_apply_eq.mpr h.symm) hd⟩

private theorem isUnit_iff_not_mem (u : ringOfIntegers F) :
    IsUnit u ↔ (u : F) ∉ lattice F 1 := by
  rw [← IsLocalRing.residue_ne_zero_iff_isUnit, ← residueMap_eq_zero_iff]

include hn in
theorem unit_iff {u : ringOfIntegers F} {v : ringOfIntegers K}
    (h : C.iso (reduce F n u) = reduce K n v) : IsUnit u ↔ IsUnit v := by
  rw [isUnit_iff_not_mem, isUnit_iff_not_mem]
  exact not_congr (C.lattice_iff h (d := 1) hn)

private theorem unit_iff_ord (u : ringOfIntegers F) : IsUnit u ↔ ord F (u : F) = 0 := by
  rw [isUnit_iff_not_mem, mem_lattice, not_le]
  refine ⟨fun h => ?_, fun h => by simp [h]⟩
  have hu := (ord_nonneg_iff_mem_integer F _).mpr u.property
  obtain ⟨i, hi⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt (h.trans_le le_top))
  rw [← hi] at hu h ⊢
  simp only [WithTop.coe_nonneg, WithTop.coe_lt_coe] at hu h
  rw [show i = 0 by omega, WithTop.coe_zero]

private theorem ord_zpow_one (π : ringOfIntegers F) (hπ : ord F (π : F) = 1)
    (i : ℤ) : ord F ((π : F) ^ i) = (i : WithTop ℤ) := by
  rw [ord_zpow, hπ]
  cases i with
  | ofNat n => simp
  | negSucc n => rw [negSucc_zsmul]; simp [Int.negSucc_eq]

private theorem ord_pow_unit (π : ringOfIntegers F) (hπ : ord F (π : F) = 1)
    (i : ℤ) (u : ringOfIntegers F) (hu : IsUnit u) :
    ord F ((π : F) ^ i * (u : F)) = (i : WithTop ℤ) := by
  rw [ord_mul, ord_zpow_one π hπ, (unit_iff_ord u).mp hu, add_zero]

include hn in
theorem exists_rel (x : Fˣ) : ∃ y : Kˣ, C.Rel x y := by
  obtain ⟨i, hi⟩ := WithTop.ne_top_iff_exists.mp ((ord_ne_top_iff F).mpr x.ne_zero)
  have hπ : ord F ((C.left : F) ^ i) = (i : WithTop ℤ) := ord_zpow_one C.left C.ord_left i
  have h0 : ord F ((x : F) / (C.left : F) ^ i) = 0 := by
    rw [ord_div, ← hi, hπ]
    simp
  let u : ringOfIntegers F := ⟨(x : F) / (C.left : F) ^ i,
    (ord_nonneg_iff_mem_integer F _).mp h0.ge⟩
  have hu := (unit_iff_ord u).mpr h0
  obtain ⟨v, hv⟩ := reduce_surjective K n (C.iso (reduce F n u))
  have hv' := (C.unit_iff hn hv.symm).mp hu
  have hy : (C.right : K) ^ i * (v : K) ≠ 0 :=
    (ord_ne_top_iff K).mp (by rw [ord_pow_unit C.right C.ord_right i v hv']; simp)
  refine ⟨Units.mk0 _ hy, i, u, v, hu, hv', ?_, rfl, hv.symm⟩
  exact (mul_div_cancel₀ _ ((ord_ne_top_iff F).mp (by rw [hπ]; simp))).symm

theorem rel_one : C.Rel 1 1 :=
  ⟨0, 1, 1, isUnit_one, isUnit_one, by simp, by simp, by simp⟩

theorem rel_mul {x x' : Fˣ} {y y' : Kˣ} (h : C.Rel x y) (h' : C.Rel x' y') :
    C.Rel (x * x') (y * y') := by
  obtain ⟨i, u, v, hu, hv, hx, hy, h⟩ := h
  obtain ⟨j, u', v', hu', hv', hx', hy', h'⟩ := h'
  refine ⟨i + j, u * u', v * v', hu.mul hu', hv.mul hv', ?_, ?_, ?_⟩
  · have hne : (C.left : F) ≠ 0 := C.leftUnit.ne_zero
    rw [Units.val_mul, hx, hx', zpow_add₀ hne, mul_mul_mul_comm]
    rfl
  · have hne : (C.right : K) ≠ 0 := C.rightUnit.ne_zero
    rw [Units.val_mul, hy, hy', zpow_add₀ hne, mul_mul_mul_comm]
    rfl
  · rw [map_mul, map_mul, map_mul, h, h']

theorem rel_ord {x : Fˣ} {y : Kˣ} (h : C.Rel x y) :
    ord F (x : F) = ord K (y : K) := by
  obtain ⟨i, u, v, hu, hv, hx, hy, _⟩ := h
  rw [hx, hy, ord_pow_unit C.left C.ord_left i u hu, ord_pow_unit C.right C.ord_right i v hv]

theorem rel_mem_iff {x : Fˣ} {y : Kˣ} (h : C.Rel x y) {d : ℕ} (hd : d ≤ n) :
    x ∈ unitFiltration F d ↔ y ∈ unitFiltration K d := by
  have hxy := C.rel_ord h
  cases d with
  | zero => rw [mem_unitFiltration_zero, mem_unitFiltration_zero, hxy]
  | succ d =>
    by_cases hx0 : ord F (x : F) = 0
    · obtain ⟨i, u, v, hu, hv, hx, hy, huv⟩ := h
      rw [hx, ord_pow_unit C.left C.ord_left i u hu] at hx0
      have hi : i = 0 := by exact_mod_cast hx0
      subst i
      rw [mem_unitFiltration_succ_iff_sub_mem_lattice,
        mem_unitFiltration_succ_iff_sub_mem_lattice, hx, hy,
        zpow_zero, zpow_zero, one_mul, one_mul]
      exact C.lattice_iff (u := u - 1) (v := v - 1)
        (by rw [map_sub, map_sub, map_sub, map_one, map_one, map_one, huv]) hd
    · constructor
      · intro hx
        exact (hx0 ((mem_unitGroup_iff_ord_eq_zero F x).mp
          (unitFiltration_le_unitGroup F _ hx))).elim
      · intro hy
        exact (hx0 (hxy.trans ((mem_unitGroup_iff_ord_eq_zero K y).mp
          (unitFiltration_le_unitGroup K _ hy)))).elim

include hn in
private theorem same_value {ν : ContinuousQuasiChar F}
    (hν : QuasiCharTrivialOnUnitFiltration F ν n)
    {x x' : Fˣ} {y : Kˣ} (hx : C.Rel x y) (hx' : C.Rel x' y) : ν x = ν x' := by
  obtain ⟨z, hz⟩ := C.symm.exists_rel hn y⁻¹
  have hz' := (C.rel_symm_iff z y⁻¹).mp hz
  have h1 (w : Fˣ) (hw : C.Rel w y) : ν w * ν z = 1 := by
    rw [← map_mul]
    apply hν
    apply (C.rel_mem_iff (C.rel_mul hw hz') le_rfl).mpr
    rw [mul_inv_cancel]
    exact Subgroup.one_mem _
  exact mul_right_cancel ((h1 x hx).trans (h1 x' hx').symm)

include hn in
/-- A compatible character has the same conductor through the comparison depth. -/
theorem compatible_conductor {ν : ContinuousQuasiChar F} {η : ContinuousQuasiChar K}
    (hν : (canonicalLocalQuasiCharData F ν).conductor ≤ n) (h : C.Compatible ν η) :
    (canonicalLocalQuasiCharData K η).conductor = (canonicalLocalQuasiCharData F ν).conductor := by
  have hf := (canonicalLocalQuasiCharData F ν).isConductor
  have hk := (canonicalLocalQuasiCharData K η).isConductor
  rw [canonicalLocalQuasiCharData_character] at hf hk
  apply IsMultiplicativeConductor.unique hk
  constructor
  · intro y hy
    obtain ⟨x, hx⟩ := C.symm.exists_rel hn y
    have hxy := (C.rel_symm_iff x y).mp hx
    rw [← h x y hxy]
    exact hf.trivial x ((C.rel_mem_iff hxy hν).mpr hy)
  · intro d hd
    by_cases hdn : d ≤ n
    · apply hf.minimal
      intro x hx
      obtain ⟨y, hxy⟩ := C.exists_rel hn x
      rw [h x y hxy]
      exact hd y ((C.rel_mem_iff hxy hdn).mp hx)
    · omega

include hn in
/-- Transport a character of conductor at most the truncation depth. -/
theorem exists_compatible (ν : ContinuousQuasiChar F)
    (hν : (canonicalLocalQuasiCharData F ν).conductor ≤ n) :
    ∃ η : ContinuousQuasiChar K,
      (canonicalLocalQuasiCharData K η).conductor = (canonicalLocalQuasiCharData F ν).conductor ∧
      C.Compatible ν η := by
  have ht : QuasiCharTrivialOnUnitFiltration F ν n :=
    quasiCharTrivialOnUnitFiltration_mono F hν (canonicalLocalQuasiCharData F ν).isConductor.trivial
  choose f hf using C.symm.exists_rel hn
  have hrel (y : Kˣ) := (C.rel_symm_iff (f y) y).mp (hf y)
  let χ : Kˣ →* ℂˣ :=
    { toFun := fun y => ν (f y)
      map_one' := (C.same_value hn ht (hrel 1) C.rel_one).trans (map_one ν)
      map_mul' := fun y y' =>
        (C.same_value hn ht (hrel (y * y')) (C.rel_mul (hrel y) (hrel y'))).trans
          (map_mul ν (f y) (f y')) }
  have hcont : Continuous χ := by
    apply continuous_of_continuousAt_one χ
    rw [ContinuousAt, Filter.tendsto_def]
    intro s hs
    apply (unitFiltration_hasBasis_nhds_one K).mem_iff.mpr
    refine ⟨n, trivial, ?_⟩
    intro y hy
    change χ y ∈ s
    have he : χ y = 1 := ht _ ((C.rel_mem_iff (hrel y) le_rfl).mpr
      (unitFiltration_antitone K (Nat.le_succ n) hy))
    rw [he, ← map_one χ]
    exact mem_of_mem_nhds hs
  let η : ContinuousQuasiChar K := ⟨χ, hcont⟩
  have hcomp : C.Compatible ν η := fun _ y h => C.same_value hn ht h (hrel y)
  exact ⟨η, C.compatible_conductor hn hν hcomp, hcomp⟩

include hn in
theorem compatible_unique {ν : ContinuousQuasiChar F} {η η' : ContinuousQuasiChar K}
    (h : C.Compatible ν η) (h' : C.Compatible ν η') : η = η' := by
  apply DFunLike.ext
  intro y
  obtain ⟨x, hx⟩ := C.symm.exists_rel hn y
  have hxy := (C.rel_symm_iff x y).mp hx
  exact (h x y hxy).symm.trans (h' x y hxy)

end GL3LLC.CloseFields.Proximity
