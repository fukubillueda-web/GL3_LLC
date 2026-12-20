import GL3LLC.TameHighCoefficient

/-!
# Pullback of a boundary character along the norm

At the rounded-up half of the scaled depth, the trace reaches the initial
half depth and the nonlinear norm terms lie in the conductor. For Swan
scaling, a trace-one integral element lifts a test at the last nontrivial
principal layer.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.BoundaryFieldPullback

open ArtinTraceCharacter StationaryQuadraticConductor

variable (E K : Type) [Field E] [Field K]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Algebra E K] [ValuativeExtension E K] [Module.Finite E K] [Algebra.IsSeparable E K]
  (e : ℕ) (he : ramificationIndex E K = e)

include he

/-- The strict half-depth bound for `m-1` reaches the closed half-depth
layer for `m`, for either parity and every positive ramification index. -/
theorem norm_half_bounds (m : ℕ) (hm : 0 < m) (x : K)
    (hx : x ∈ lattice K (((e*m+1)/2 : ℕ) : ℤ)) :
    Algebra.trace E K x ∈ lattice E (((m+1)/2 : ℕ) : ℤ) ∧
    Algebra.norm E (1+x) - 1 - Algebra.trace E K x ∈ lattice E (m : ℤ) := by
  have hepos : 0 < e := he ▸ ramificationIndex_pos E K
  have hmp := Nat.mul_pos hepos hm
  have hle : e*(m-1)/2+1 ≤ (e*m+1)/2 := by
    rw [Nat.mul_sub, mul_one]
    omega
  have hb := TameHighNorm.norm_bounds E K e he (m-1) x
    (lattice_antitone K (Int.ofNat_le.mpr hle) hx)
  rwa [show (m-1)/2+1 = (m+1)/2 by omega, Nat.sub_add_cancel hm] at hb

/-- Norm maps the open half-depth layer into the corresponding base layer. -/
theorem norm_mem (m : ℕ) (u : Kˣ) (hu : u ∈ unitFiltration K (e*m/2+1)) :
    normUnits E K u ∈ unitFiltration E (m/2+1) := by
  have hx := unit_displacement_mem K (by omega : 0 < e*m/2+1) hu
  obtain ⟨htr, herr⟩ := TameHighNorm.norm_bounds E K e he m _ hx
  have h := add_mem_lattice E (lattice_antitone E (by omega :
    ((m/2+1 : ℕ) : ℤ) ≤ ((m+1 : ℕ) : ℤ)) herr) htr
  rw [sub_add_cancel, add_sub_cancel] at h
  rwa [mem_unitFiltration_succ_iff_sub_mem_lattice, coe_normUnits, norm_apply]

variable [IsTopologicalRing E] [IsModuleTopology E K]

theorem triviality (m : ℕ) (ξ : ContinuousQuasiChar E)
    (htriv : ∀ v : Eˣ, v ∈ unitFiltration E (m/2+1) → ξ v = 1)
    (u : Kˣ) (hu : u ∈ unitFiltration K (e*m/2+1)) :
    ξ.compNorm u = 1 :=
  htriv _ (norm_mem E K e he m u hu)

private theorem norm_value (m : ℕ) (hm : 0 < m) (ξ : ContinuousQuasiChar E)
    (htriv : ∀ v : Eˣ, v ∈ unitFiltration E (m/2+1) → ξ v = 1)
    (u : Kˣ) (hu : u ∈ unitFiltration K ((e*m+1)/2))
    (v : Eˣ) (hv : v ∈ unitGroup E)
    (hv' : (v : E) = 1 + Algebra.trace E K ((u : K) - 1)) :
    ξ.compNorm u = ξ v := by
  have hep : 0 < e := he ▸ ramificationIndex_pos E K
  have hmp := Nat.mul_pos hep hm
  have hx := unit_displacement_mem K (by omega : 0 < (e*m+1)/2) hu
  have herr := (norm_half_bounds E K e he m hm _ hx).2
  have hn : normUnits E K u ∈ unitGroup E := by
    rw [mem_unitGroup_iff_ord_eq_zero, coe_normUnits, norm_apply, ord_norm,
      (mem_unitGroup_iff_ord_eq_zero K u).mp (unitFiltration_le_unitGroup K _ hu), smul_zero]
  have hdiv : normUnits E K u / v ∈ unitFiltration E (m/2+1) := by
    rw [div_mem_unitFiltration_iff_congruentAtDepth E _ _ _ hn hv,
      congruentAtDepth_iff_sub_mem_lattice, hv', ← sub_sub, coe_normUnits, norm_apply]
    rw [add_sub_cancel] at herr
    exact lattice_antitone E (by omega) herr
  have h := htriv _ hdiv
  rw [map_div, div_eq_one] at h
  exact h

/-- The norm pullback has the trace phase on the entire required layer. -/
theorem linearization (m : ℕ) (hm : 0 < m) (ξ : ContinuousQuasiChar E)
    (φ : LocalAddCharData E) (β : E)
    (hlin : ∀ v : Eˣ, v ∈ unitFiltration E ((m+1)/2) →
      ξ v = φ.character (β * ((v : E) - 1)))
    (htriv : ∀ v : Eˣ, v ∈ unitFiltration E (m/2+1) → ξ v = 1)
    (u : Kˣ) (hu : u ∈ unitFiltration K ((e*m+1)/2)) :
    ξ.compNorm u = φ.character (β * Algebra.trace E K ((u : K) - 1)) := by
  have hep : 0 < e := he ▸ ramificationIndex_pos E K
  have hmp := Nat.mul_pos hep hm
  have hx := unit_displacement_mem K (by omega : 0 < (e*m+1)/2) hu
  have htr := (norm_half_bounds E K e he m hm _ hx).1
  let v := positiveUnitOfLattice E (by omega : 0 < (m+1)/2) ⟨_, htr⟩
  have hv : (v.val : E) = 1 + Algebra.trace E K ((u : K) - 1) :=
    coe_positiveUnitOfLattice E _ _
  rw [norm_value E K e he m hm ξ htriv u hu v.val
    (unitFiltration_le_unitGroup E _ v.property) hv, hlin _ v.property, hv,
    add_sub_cancel_left]

theorem linearization_trace (m : ℕ) (hm : 0 < m) (ξ : ContinuousQuasiChar E)
    (φ : LocalAddCharData E) (β : E)
    (hlin : ∀ v : Eˣ, v ∈ unitFiltration E ((m+1)/2) →
      ξ v = φ.character (β * ((v : E) - 1)))
    (htriv : ∀ v : Eˣ, v ∈ unitFiltration E (m/2+1) → ξ v = 1)
    (u : Kˣ) (hu : u ∈ unitFiltration K ((e*m+1)/2)) :
    ξ.compNorm u = (traceAddCharData E K φ).character
      (algebraMap E K β * ((u : K) - 1)) := by
  rw [linearization E K e he m hm ξ φ β hlin htriv u hu,
    traceAddCharData_apply, ← Algebra.smul_def, map_smul, smul_eq_mul]

/-- An integral trace-one element suffices to detect the last nontrivial
principal layer. -/
theorem wild_conductor (htrace : ∃ y : K, y ∈ lattice K 0 ∧ Algebra.trace E K y = 1)
    (ξ : ContinuousQuasiChar E) (d : ℕ) (hd : 0 < d)
    (hξ : IsMultiplicativeConductor E ξ (d+1)) :
    IsMultiplicativeConductor K ξ.compNorm (e*d+1) := by
  have hep : 0 < e := he ▸ ramificationIndex_pos E K
  have hed := Nat.mul_pos hep hd
  have htriv : ∀ v : Eˣ, v ∈ unitFiltration E (2*d/2+1) → ξ v = 1 := by
    rw [show 2*d/2 = d by omega]
    exact hξ.trivial
  apply IsMultiplicativeConductor.of_succ_boundary
  · have ht := triviality E K e he (2*d) ξ htriv
    rwa [show e*(2*d) = 2*(e*d) by ring, show 2*(e*d)/2 = e*d by omega] at ht
  intro hvan
  obtain ⟨v, hv, hv'⟩ := hξ.exists_ne_one_of_lt (Nat.lt_succ_self d)
  obtain ⟨y, hy, hty⟩ := htrace
  let x := algebraMap E K ((v : E) - 1) * y
  have hx : x ∈ lattice K ((e*d : ℕ) : ℤ) := by
    have hmem : algebraMap E K ((v : E) - 1) ∈ lattice K ((e*d : ℕ) : ℤ) := by
      rw [mem_lattice, ord_algebraMap, he, Nat.cast_mul, ← nsmul_eq_mul, WithTop.coe_nsmul]
      exact nsmul_le_nsmul_right ((mem_lattice E).mp (unit_displacement_mem E hd hv)) e
    simpa only [add_zero] using mul_mem_lattice K hmem hy
  let u := positiveUnitOfLattice K hed ⟨x, hx⟩
  have hu : u.val ∈ unitFiltration K ((e*(2*d)+1)/2) := by
    rw [show e*(2*d) = 2*(e*d) by ring, show (2*(e*d)+1)/2 = e*d by omega]
    exact u.property
  have ht : (v : E) = 1 + Algebra.trace E K ((u.val : K) - 1) := by
    rw [show (u.val : K) = 1 + x from coe_positiveUnitOfLattice K _ _,
      add_sub_cancel_left]
    unfold x
    rw [← Algebra.smul_def, map_smul, smul_eq_mul, hty, mul_one, add_sub_cancel]
  have hval := norm_value E K e he (2*d) (by omega) ξ htriv u.val hu v
    (unitFiltration_le_unitGroup E _ hv) ht
  exact hv' (hval.symm.trans (hvan u.val u.property))

/-- Exact Swan conductor scaling, including unramified and tame characters. -/
theorem swan (hchar : residueCharacteristic E = 3) (hdeg : ¬ 3 ∣ Module.finrank E K)
    (ν : LocalQuasiCharData E) (νK : LocalQuasiCharData K)
    (hνK : νK.character = ν.character.compNorm) :
    νK.conductor - 1 = e * (ν.conductor - 1) := by
  by_cases ht : ν.conductor ≤ 1
  · have ht' : νK.conductor ≤ 1 := by
      rw [← νK.trivialOnUnitFiltration_iff, hνK]
      have h := triviality E K e he 0 ν.character
        ((ν.trivialOnUnitFiltration_iff 1).mpr ht)
      rw [mul_zero] at h
      exact h
    rw [Nat.sub_eq_zero_of_le ht, Nat.sub_eq_zero_of_le ht', mul_zero]
  have htrace : (1 : E) ∈ Algebra.trace E K '' (lattice K 0 : Set K) := by
    rw [TameHighCoefficient.trace_image_zero E K hchar hdeg]
    change (1 : E) ∈ lattice E 0
    simp
  have hξ : IsMultiplicativeConductor E ν.character (ν.conductor - 1 + 1) := by
    rw [Nat.sub_add_cancel (by omega)]
    exact ν.isConductor
  have hk := wild_conductor E K e he htrace ν.character (ν.conductor - 1) (by omega) hξ
  rw [← hνK] at hk
  rw [νK.isConductor.unique hk, Nat.add_sub_cancel]

end GL3LLC.BoundaryFieldPullback
