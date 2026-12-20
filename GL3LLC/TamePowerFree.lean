import GL3LLC.TameNormObstruction

/-!
# Freeness on unit characters of exact positive Swan conductor

An automorphism scaling a uniformizer acts on the last nontrivial
principal-unit layer by the corresponding power of its residue scalar.
If that power is nontrivial, every element of this layer is a quotient
of a conjugate by the original unit. This precludes invariance of a
character with the stated conductor.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.TamePowerFree

open StationaryQuadraticConductor

variable (F E : Type) [Field F] [Field E]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [Algebra F E] [ValuativeExtension F E] [Module.Finite F E]

private theorem residue_solution (hres : residueDegree F E = 1)
    (z : (ResidueField F)ˣ) (m : ℕ) (hz : z^m ≠ 1) (x : ringOfIntegers E) :
    ∃ y : ringOfIntegers F, ((algebraMap F E (teichmuller F z : F))^m - 1) *
      algebraMap F E (y : F) - (x : E) ∈ lattice E 1 := by
  have hfin : Module.finrank (ResidueField F) (ResidueField E) = 1 := by
    rw [← residueDegree_eq_finrank_residueField]
    exact hres
  letI : Module.Free (ResidueField F) (ResidueField E) :=
    Module.Free.of_divisionRing (ResidueField F) (ResidueField E)
  have hs : Function.Surjective (extensionResidueMap F E) :=
    (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp hfin).2
  obtain ⟨r, hr⟩ := hs (residueMap E x)
  have hn : (z : ResidueField F)^m - 1 ≠ 0 := by
    intro h
    apply hz
    apply Units.ext
    rw [Units.val_pow_eq_pow_val]
    exact sub_eq_zero.mp h
  let y := teichmuller F (r / ((z : ResidueField F)^m - 1))
  let i := algebraMap (ringOfIntegers F) (ringOfIntegers E)
  have hi (w : ringOfIntegers F) :
      residueMap E (i w) = extensionResidueMap F E (residueMap F w) :=
    (Valuation.HasExtension.algebraMap_residue_eq_residue_algebraMap
      (ValuativeRel.valuation F) (ValuativeRel.valuation E) w).symm
  refine ⟨y, ?_⟩
  apply (residueMap_eq_residueMap_iff E ((i (teichmuller F z)^m - 1) * i y) x).mp
  rw [map_mul, map_sub, map_pow, map_one, hi, hi, residueMap_teichmuller,
    residueMap_teichmuller, ← map_pow, ← map_one (extensionResidueMap F E),
    ← map_sub, ← map_mul, mul_div_cancel₀ _ hn, hr]

/-- If the eigenvalue on the layer differs from one, any prescribed
element is obtained modulo the next layer as φ(w)/w. -/
theorem layer_quotient (hres : residueDegree F E = 1)
    (u : Eˣ) (hu : ord E (u : E) = 1) (φ : E ≃ₐ[F] E) (z : (ResidueField F)ˣ)
    (hscale : φ (u : E) = algebraMap F E (teichmuller F z : F) * (u : E))
    (m : ℕ) (hm : 0 < m) (hz : z^m ≠ 1)
    (v : Eˣ) (hv : v ∈ unitFiltration E m) :
    ∃ w : Eˣ, w ∈ unitFiltration E m ∧
      Units.map φ.toRingEquiv.toMonoidHom w / (w * v) ∈ unitFiltration E (m+1) := by
  have ho : ord E ((u : E)^m) = ↑(m : ℤ) := by rw [ord_pow, hu]; simp
  have hd := unit_displacement_mem E hm hv
  have hx : ((v : E) - 1) / (u : E)^m ∈ lattice E 0 := by
    rw [div_mem_lattice_iff E _ _ (m : ℤ) 0 ho, add_zero]
    exact hd
  let x : ringOfIntegers E := ⟨_, (mem_lattice_zero_iff E).mp hx⟩
  obtain ⟨y, hy⟩ := residue_solution F E hres z m hz x
  let d := algebraMap F E (y : F) * (u : E)^m
  have hd' : d ∈ lattice E (m : ℤ) := by
    have hi : algebraMap F E (y : F) ∈ lattice E 0 :=
      (mem_lattice_zero_iff E).mpr
        (algebraMap (ringOfIntegers F) (ringOfIntegers E) y).property
    simpa only [zero_add] using mul_mem_lattice E hi ((mem_lattice E).mpr ho.ge)
  let w := positiveUnitOfLattice E hm ⟨d, hd'⟩
  have hw : (w.val : E) = 1 + d := coe_positiveUnitOfLattice E hm _
  have ht : ord E ((w.val * v : Eˣ) : E) = ↑(0 : ℤ) :=
    (mem_unitGroup_iff_ord_eq_zero E _).mp
      (unitFiltration_le_unitGroup E m ((unitFiltration E m).mul_mem w.property hv))
  refine ⟨w.val, w.property, ?_⟩
  rw [mem_unitFiltration_succ_iff_sub_mem_lattice, Units.val_div_eq_div_val,
    div_sub_one (w.val * v).ne_zero, div_mem_lattice_iff E _ _ _ _ ht, zero_add,
    Nat.cast_add, Nat.cast_one]
  change φ (w.val : E) - (w.val : E) * (v : E) ∈ _
  have he : φ (w.val : E) - (w.val : E) * (v : E) =
      ((algebraMap F E (teichmuller F z : F)^m - 1) * algebraMap F E (y : F) -
        (x : E)) * (u : E)^m - ((v : E) - 1) * d := by
    have he' : (x : E) * (u : E)^m = (v : E) - 1 :=
      div_mul_cancel₀ _ (pow_ne_zero m u.ne_zero)
    rw [hw, sub_mul _ (x : E), he']
    unfold d
    rw [map_add, map_one, map_mul, AlgEquiv.commutes, map_pow, hscale, mul_pow]
    ring
  rw [he]
  apply sub_mem_lattice
  · rw [add_comm]
    exact mul_mem_lattice E hy ((mem_lattice E).mpr ho.ge)
  · exact lattice_antitone E (by omega) (mul_mem_lattice E hd hd')

/-- Already invariance on the last nontrivial layer forces the
residue scalar raised to the Swan conductor to be one. -/
theorem leading_fixed (hres : residueDegree F E = 1)
    (u : Eˣ) (hu : ord E (u : E) = 1) (φ : E ≃ₐ[F] E) (z : (ResidueField F)ˣ)
    (hscale : φ (u : E) = algebraMap F E (teichmuller F z : F) * (u : E))
    (m : ℕ) (hm : 0 < m) (χ : ContinuousQuasiChar E)
    (hχ : IsMultiplicativeConductor E χ (m+1))
    (hinv : ∀ v ∈ unitFiltration E m, χ (Units.map φ.toRingEquiv.toMonoidHom v) = χ v) :
    z^m = 1 := by
  by_contra hz
  apply hχ.not_trivialOnPredecessor
  intro v hv
  obtain ⟨w, hw, he⟩ := layer_quotient F E hres u hu φ z hscale m hm hz v hv
  have ht := hχ.trivial _ he
  rw [map_div, hinv w hw, map_mul, div_eq_one] at ht
  exact (mul_left_cancel (ht.symm.trans (mul_one _).symm))

/-- A root of unity of order dividing n cannot stabilize the unit
character when n is coprime to the Swan conductor, unless it is one. -/
theorem free (hres : residueDegree F E = 1) (n : ℕ)
    (u : Eˣ) (hu : ord E (u : E) = 1) (φ : E ≃ₐ[F] E) (z : (ResidueField F)ˣ)
    (hz : z^n = 1)
    (hscale : φ (u : E) = algebraMap F E (teichmuller F z : F) * (u : E))
    (m : ℕ) (hm : 0 < m) (hcop : n.Coprime m) (χ : ContinuousQuasiChar E)
    (hχ : IsMultiplicativeConductor E χ (m+1))
    (hinv : ∀ v ∈ unitFiltration E 0, χ (Units.map φ.toRingEquiv.toMonoidHom v) = χ v) :
    z = 1 := by
  have he := leading_fixed F E hres u hu φ z hscale m hm χ hχ
    (fun v hv => hinv v (unitFiltration_antitone E (Nat.zero_le m) hv))
  have hd := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hz) (orderOf_dvd_of_pow_eq_one he)
  rw [hcop.gcd_eq_one] at hd
  exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one hd)

end GL3LLC.TamePowerFree
