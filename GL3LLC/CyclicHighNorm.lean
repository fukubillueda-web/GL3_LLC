import GL3LLC.IwahoriDeterminantPhase

/-!
# A highly ramified character pulled back through the cubic norm

When the different exponent is `2*b+2` and the base character has Swan
conductor `d > 2*b`, the trace linearizes the norm already at depth
`3*d-4*b`. Testing that linearization on two adjacent layers gives
the exact conductor on the extension.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.CyclicHighNorm

open ArtinTraceCharacter StationaryQuadraticConductor IwahoriDeterminantPhase

variable (F E : Type) [Field F] [Field E]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [ValuativeExtension F E] [Module.Finite F E] [Algebra.IsSeparable F E]
  (hdeg : Module.finrank F E = 3) (hres : residueDegree F E = 1)
  (hchar : residueCharacteristic F = 3) (b : ℕ) (hb : 0 < b)
  (π : ringOfIntegers E) (hπ : (ValuativeRel.valuation E).IsUniformizer (π : E))
  (hderiv : ord E (Polynomial.aeval (π : E)
    (Polynomial.derivative (minpoly F (π : E)))) = ((2 * (b : ℤ) + 2 : ℤ) : WithTop ℤ))
  (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1)
  (ν : LocalQuasiCharData F) (d : ℕ) (hd : ν.conductor = d+1) (hhigh : 2*b < d)
  (t : Fˣ) (hlin : TwistCoefficient F ψ ν (t : F))

include hdeg hres hπ hderiv

private theorem trace_mem {j : ℤ} {x : E} (hx : x ∈ lattice E j) :
    Algebra.trace F E x ∈ lattice F ((j + (2 * (b : ℤ) + 2)) / 3) := by
  change Algebra.trace F E x ∈ (lattice F _ : Set F)
  rw [← CubicTraceImage.trace_lattice_eq F E hdeg hres π hπ (2 * (b : ℤ) + 2) hderiv]
  exact ⟨x, hx, rfl⟩

include hb hhigh

/-- The three bounds at the comparison depth in `lem:cyclic-equality-high`. -/
theorem trace_norm_bounds (x : E) (hx : x ∈ lattice E ((3*d-4*b : ℕ) : ℤ)) :
    Algebra.trace F E x ∈ lattice F ((d-b+1 : ℕ) : ℤ) ∧
    Algebra.trace F E (x ^ 2) ∈ lattice F ((2*d-2*b : ℕ) : ℤ) ∧
    Algebra.norm F x ∈ lattice F ((3*d-4*b : ℕ) : ℤ) := by
  refine ⟨lattice_antitone F (by omega) (trace_mem F E hdeg hres b π hπ hderiv hx), ?_, ?_⟩
  · rw [pow_two]
    exact lattice_antitone F (by omega)
      (trace_mem F E hdeg hres b π hπ hderiv (mul_mem_lattice E hx hx))
  · rw [mem_lattice, ord_norm, hres, one_nsmul]
    exact hx

include hchar

/-- The complete error in replacing the norm by one plus the trace
lies in the layer on which the base character is trivial. -/
theorem norm_error (x : E) (hx : x ∈ lattice E ((3*d-4*b : ℕ) : ℤ)) :
    Algebra.norm F (1+x) - (1 + Algebra.trace F E x) ∈ lattice F ((d+1 : ℕ) : ℤ) := by
  have h2 : ord F (2 : F) = 0 :=
    ord_natCast_eq_zero_of_lt_residueCharacteristic F (by norm_num)
      (by rw [hchar]; norm_num)
  have h2ne : (2 : F) ≠ 0 := (ord_ne_top_iff F).mp (by simp [h2])
  obtain ⟨hT, hT₂, hN⟩ := trace_norm_bounds F E hdeg hres b hb π hπ hderiv d hhigh x hx
  rw [StationaryCubicNormExpansion.norm_one_add_cubic F E hdeg h2ne,
    add_assoc (1 + _), add_sub_cancel_left]
  apply add_mem_lattice F
  · rw [div_mem_lattice_iff F 2 _ 0 _ h2, pow_two]
    exact sub_mem_lattice F (lattice_antitone F (by omega) (mul_mem_lattice F hT hT))
      (lattice_antitone F (by omega) hT₂)
  · exact lattice_antitone F (by omega) hN

variable [IsTopologicalRing F] [IsModuleTopology F E]

include hd hlin

/-- The base coefficient itself linearizes the pullback to the cubic field. -/
theorem linearization (u : Eˣ) (hu : u ∈ unitFiltration E (3*d-4*b)) :
    ν.character.compNorm u = (traceAddCharData F E ψ).character
      (algebraMap F E (t : F) * ((u : E) - 1)) := by
  let x := (u : E) - 1
  have hx : x ∈ lattice E ((3*d-4*b : ℕ) : ℤ) := unit_displacement_mem E (by omega) hu
  have hT := (trace_norm_bounds F E hdeg hres b hb π hπ hderiv d hhigh x hx).1
  have hT' := lattice_antitone F (show ((d/2+1 : ℕ) : ℤ) ≤ _ by omega) hT
  let v := principalUnitOf F (d/2) (Algebra.trace F E x) hT'
  have hv : v ∈ unitFiltration F (d/2+1) := principalUnitOf_mem F _ _ hT'
  have hNu : (normUnits F E u : F) = Algebra.norm F (1+x) := by
    rw [coe_normUnits, norm_apply, show 1 + x = (u : E) by dsimp [x]; ring]
  have herr : (normUnits F E u : F) - (v : F) ∈ lattice F ((d+1 : ℕ) : ℤ) := by
    rw [hNu]
    exact norm_error F E hdeg hres hchar b hb π hπ hderiv d hhigh x hx
  have hNu0 : normUnits F E u ∈ unitGroup F := by
    rw [mem_unitGroup_iff_ord_eq_zero, coe_normUnits, norm_apply, ord_norm, hres, one_nsmul]
    exact (mem_unitGroup_iff_ord_eq_zero E u).mp (unitFiltration_le_unitGroup E _ hu)
  have hdiv : normUnits F E u / v ∈ unitFiltration F ν.conductor := by
    rw [hd, div_mem_unitFiltration_iff_congruentAtDepth F _ _ _ hNu0
      (unitFiltration_le_unitGroup F _ hv), congruentAtDepth_iff_sub_mem_lattice]
    exact herr
  have he := ν.isConductor.trivial _ hdiv
  rw [map_div, div_eq_one] at he
  change ν.character (normUnits F E u) = _
  rw [he, hlin.2 v (by rw [hd, Nat.add_sub_cancel]; exact hv),
    traceAddCharData_apply, ← Algebra.smul_def, map_smul, smul_eq_mul]
  change ψ.character ((t : F) * (1 + Algebra.trace F E x - 1)) = _
  rw [add_sub_cancel_left]

include hψ in
/-- The actual pullback has Swan conductor `3*d-2*b`, with the same
coefficient as the base character at depth `3*d-4*b`. -/
theorem high_norm :
    IsMultiplicativeConductor E ν.character.compNorm (3*d-2*b+1) ∧
    ∀ u : Eˣ, u ∈ unitFiltration E (3*d-4*b) →
      ν.character.compNorm u = (traceAddCharData F E ψ).character
        (algebraMap F E (t : F) * ((u : E) - 1)) := by
  have hμ := linearization F E hdeg hres hchar b hb π hπ hderiv ψ ν d hd hhigh t hlin
  refine ⟨?_, hμ⟩
  let ψE := traceAddCharData F E ψ
  have hc : ψE.conductor = ((2*b : ℕ) : ℤ) - 1 :=
    CubicTraceImage.traceAddCharData_conductor F E hdeg hres (2*b) π hπ
      (by simpa using hderiv) ψ hψ
  have ht : ord F (t : F) = ((-(d : ℤ)) : WithTop ℤ) := by
    rcases hlin.1 with ⟨hzero, _⟩ | ⟨_, ho⟩
    · omega
    · rwa [hd, Nat.add_sub_cancel] at ho
  let c := algebraMap F E (t : F)
  have hco : ord E c = ((-((3*d : ℕ) : ℤ)) : WithTop ℤ) :=
    CubicTwistResidue.scalar_order F E (CubicResidueData.ramification_three F E hdeg hres) d _ ht
  apply IsMultiplicativeConductor.of_succ_boundary
  · intro u hu
    rw [hμ u (unitFiltration_antitone E (by omega) hu)]
    have hx := unit_displacement_mem E (by omega : 0 < 3*d-2*b+1) hu
    have hcm : c ∈ lattice E (-((3*d : ℕ) : ℤ)) := (mem_lattice E).mpr hco.ge
    exact (ψE.trivialOnLattice_iff _).mpr (by omega) _ (mul_mem_lattice E hcm hx)
  intro hvan
  obtain ⟨y, hy, hy'⟩ := ψE.isConductor.exists_ne_one_of_lt
    (r := -((2*b : ℕ) : ℤ)) (by omega)
  have hx : y / c ∈ lattice E ((3*d-2*b : ℕ) : ℤ) := by
    rw [div_mem_lattice_iff E _ _ (-((3*d : ℕ) : ℤ)) _ hco,
      show -((3*d : ℕ) : ℤ) + ((3*d-2*b : ℕ) : ℤ) = -((2*b : ℕ) : ℤ) by omega]
    exact hy
  let u := positiveUnitOfLattice E (by omega : 0 < 3*d-2*b) ⟨_, hx⟩
  have hv := hvan u.val u.property
  rw [hμ u.val (unitFiltration_antitone E (by omega) u.property)] at hv
  have hc0 : c ≠ 0 := (ord_ne_top_iff E).mp (by rw [hco]; exact WithTop.coe_ne_top)
  change ψE.character (c * ((u.val : E) - 1)) = 1 at hv
  rw [show (u.val : E) = 1 + y / c from coe_positiveUnitOfLattice E _ _,
    add_sub_cancel_left, mul_div_cancel₀ _ hc0] at hv
  exact hy' hv

end GL3LLC.CyclicHighNorm
