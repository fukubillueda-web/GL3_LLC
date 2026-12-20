import GL3LLC.CloseFieldData

/-!
# Matching additive characters at finite precision

The prescribed character on a truncated ring extends to the second field.
The matching uniformizers identify its last nonzero layer, which determines
the conductor of the extension.
-/

open LanglandsFirstMainLemma Filter Topology

namespace GL3LLC.CloseFields.Proximity

variable {F K : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {n : ℕ} (C : Proximity F K n)

private theorem shift {P : F → ℂˣ} {Q : K → ℂˣ}
    (h : ∀ (u : ringOfIntegers F) (v : ringOfIntegers K),
      C.iso (reduce F n u) = reduce K n v →
      P ((C.left : F) ^ (1 - (n : ℤ)) * (u : F)) =
      Q ((C.right : K) ^ (1 - (n : ℤ)) * (v : K)))
    (r : ℤ) (hr : 1 - (n : ℤ) ≤ r) (u : ringOfIntegers F) (v : ringOfIntegers K)
    (huv : C.iso (reduce F n u) = reduce K n v) :
    P ((C.left : F) ^ r * (u : F)) = Q ((C.right : K) ^ r * (v : K)) := by
  let j := (r - (1 - (n : ℤ))).toNat
  have hj : 1 - (n : ℤ) + j = r := by unfold j; omega
  have he := h (C.left ^ j * u) (C.right ^ j * v) (by
    rw [map_mul, map_pow, map_mul, map_pow, C.uniformizer, huv, map_mul, map_pow])
  rw [Subring.coe_mul, Subring.coe_mul, Subring.coe_pow, Subring.coe_pow,
    ← mul_assoc, ← mul_assoc, ← zpow_natCast, ← zpow_natCast,
    ← zpow_add₀ (show (C.left : F) ≠ 0 from C.leftUnit.ne_zero),
    ← zpow_add₀ (show (C.right : K) ≠ 0 from C.rightUnit.ne_zero), hj] at he
  exact he

/-- Equality at every integral shift contained in the comparison window. -/
theorem CompatibleAdd.shift {C : Proximity F K n} {ψ : LocalAddCharData F} {φ : LocalAddCharData K}
    (h : C.CompatibleAdd ψ φ) (r : ℤ) (hr : 1 - (n : ℤ) ≤ r)
    (u : ringOfIntegers F) (v : ringOfIntegers K)
    (huv : C.iso (reduce F n u) = reduce K n v) :
    ψ.character ((C.left : F) ^ r * (u : F)) = φ.character ((C.right : K) ^ r * (v : K)) :=
  C.shift h r hr u v huv

private theorem exists_window (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1) :
    ∃ χ : Trunc F n →+ Additive ℂˣ, ∀ u : ringOfIntegers F,
      Additive.toMul (χ (reduce F n u)) =
        ψ.character ((C.left : F) ^ (1 - (n : ℤ)) * (u : F)) := by
  let f := (reduce F n).toAddMonoidHom
  let g := (ψ.character.toAddChar.mulShift ((C.left : F) ^ (1 - (n : ℤ)))).toAddMonoidHom.comp
    (ringOfIntegers F).subtype.toAddMonoidHom
  have hk : f.ker ≤ g.ker := by
    intro u hu
    have hr : reduce F n u = reduce F n 0 := by
      rw [map_zero]
      exact AddMonoidHom.mem_ker.mp hu
    have hu' : (u : F) ∈ lattice F (n : ℤ) := by
      simpa using (reduce_eq_iff F n u 0).mp hr
    apply AddMonoidHom.mem_ker.mpr
    change ψ.character ((C.left : F) ^ (1 - (n : ℤ)) * (u : F)) = 1
    apply (ψ.trivialOnLattice_iff 1).mpr (by omega)
    have hp : (C.left : F) ^ (1 - (n : ℤ)) ∈ lattice F (1 - (n : ℤ)) :=
      (mem_lattice F).mpr (ord_uniformizer_zpow F
        ((ord_eq_one_iff_isUniformizer F _).mp C.ord_left) _).ge
    simpa only [sub_add_cancel] using mul_mem_lattice F hp hu'
  refine ⟨f.liftOfSurjective (reduce_surjective F n) ⟨g, hk⟩, fun u => ?_⟩
  exact congrArg Additive.toMul (f.liftOfRightInverse_comp_apply _ _ ⟨g, hk⟩ u)

private theorem exists_extension (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1) :
    ∃ Φ : AddChar K ℂˣ, ∀ (u : ringOfIntegers F) (v : ringOfIntegers K),
      C.iso (reduce F n u) = reduce K n v →
      ψ.character ((C.left : F) ^ (1 - (n : ℤ)) * (u : F)) =
      Φ ((C.right : K) ^ (1 - (n : ℤ)) * (v : K)) := by
  obtain ⟨χ, hχ⟩ := C.exists_window ψ hψ
  let f := (χ.comp C.iso.symm.toAddMonoidHom).comp (reduce K n).toAddMonoidHom
  let i := (AddMonoidHom.mulLeft ((C.right : K) ^ (1 - (n : ℤ)))).comp
    (ringOfIntegers K).subtype.toAddMonoidHom
  have hi : Function.Injective i := by
    intro x y h
    apply Subtype.ext
    exact mul_left_cancel₀ (zpow_ne_zero (1 - (n : ℤ))
      (show (C.right : K) ≠ 0 from C.rightUnit.ne_zero)) h
  letI := CubicResidueData.complexUnitsDivisible
  obtain ⟨g, hg⟩ :=
    (Module.Baer.of_divisible (Additive ℂˣ)).extension_property_addMonoidHom i hi f
  refine ⟨AddChar.toAddMonoidHomEquiv.symm g, fun u v huv => ?_⟩
  rw [← hχ]
  have he : g (i v) = χ (C.iso.symm (reduce K n v)) := DFunLike.congr_fun hg v
  rw [← huv, RingEquiv.symm_apply_apply] at he
  exact congrArg Additive.toMul he.symm

/-- A conductor-minus-one character admits a matching character of the
same conductor over every field close at positive precision. -/
theorem exists_compatibleAdd (hn : 0 < n) (ψ : LocalAddCharData F)
    (hψ : ψ.conductor = -1) :
    ∃ φ : LocalAddCharData K, φ.conductor = -1 ∧ C.CompatibleAdd ψ φ := by
  obtain ⟨Φ, hΦ⟩ := C.exists_extension ψ hψ
  have ht (x : K) (hx : x ∈ lattice K 1) : Φ x = 1 := by
    have hr : ord K (C.right : K) = ((1 : ℤ) : WithTop ℤ) := C.ord_right
    let v : ringOfIntegers K := ⟨x / (C.right : K), (mem_lattice_zero_iff K).mp (by
      rwa [div_mem_lattice_iff K _ _ 1 0 hr, add_zero])⟩
    obtain ⟨u, hu⟩ := reduce_surjective F n (C.iso.symm (reduce K n v))
    have he := C.shift hΦ 1 (by omega) u v (C.iso.apply_eq_iff_eq_symm_apply.mpr hu)
    have hv : (C.right : K) * (v : K) = x := mul_div_cancel₀ x C.rightUnit.ne_zero
    rw [zpow_one, zpow_one, hv] at he
    rw [← he]
    apply (ψ.trivialOnLattice_iff 1).mpr (by omega)
    have hl : (C.left : F) ∈ lattice F 1 := (mem_lattice F).mpr (by simp [C.ord_left])
    simpa only [add_zero] using mul_mem_lattice F hl ((mem_lattice_zero_iff F).mpr u.property)
  have hc : Continuous Φ := by
    rw [continuous_iff_continuousAt]
    intro x
    have h : Tendsto (fun y => y - x) (𝓝 x) (𝓝 0) := by
      have hsub : Continuous (fun y => y - x) := continuous_id.sub continuous_const
      simpa using hsub.tendsto x
    apply tendsto_const_nhds.congr'
    filter_upwards [h ((lattice_isOpen K 1).mem_nhds (zero_mem (lattice K 1)))] with y hy
    have he := ht (y - x) hy
    rw [AddChar.map_sub_eq_div, div_eq_one] at he
    exact he.symm
  let φ : ContinuousAddChar K := ⟨Φ, hc⟩
  have hcond : IsAdditiveConductor K φ (-1) := by
    apply IsAdditiveConductor.of_boundary
    · rw [neg_neg]
      exact ht
    · rw [neg_neg, sub_self]
      intro hvan
      obtain ⟨x, hx, hne⟩ := ψ.isConductor.exists_ne_one_of_lt (r := 0) (by omega)
      let u : ringOfIntegers F := ⟨x, (mem_lattice_zero_iff F).mp hx⟩
      obtain ⟨v, hv⟩ := reduce_surjective K n (C.iso (reduce F n u))
      have he := C.shift hΦ 0 (by omega) u v hv.symm
      rw [zpow_zero, zpow_zero, one_mul, one_mul] at he
      exact hne (he.trans (hvan _ ((mem_lattice_zero_iff K).mpr v.property)))
  exact ⟨⟨φ, -1, hcond⟩, rfl, hΦ⟩

end GL3LLC.CloseFields.Proximity
