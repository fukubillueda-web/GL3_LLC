import GL3LLC.IwahoriGradedTrace
import GL3LLC.IwahoriFourier
import GL3LLC.CorrectionJets

/-!
# Trace duality for one principal field layer

The leading residue of `u - 1` in the layer of depth `j` is additive
under multiplication. A character trivial at the next depth therefore
comes from one residue coefficient. A matrix supported on one diagonal
entry reads out that coefficient after division by the uniformizer power.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.FieldLayerDual

open CubicIwahoriBasis CubicResidueData GodementJacquet IwahoriDigits Section17IwahoriPowers

noncomputable section

variable (F E : Type) [Field F] [Field E]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [ValuativeExtension F E] [Module.Finite F E]
  (hdeg : Module.finrank F E = 3) (hres : residueDegree F E = 1)
  (pi : ringOfIntegers E) (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
  (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1)
  (j : ℕ) (hj : 0 < j)

include hpi in
private theorem ord_power : ord E ((pi : E)^j) = ((j : ℤ) : WithTop ℤ) := by
  rw [ord_pow, ord_uniformizer E hpi]
  simp

include hj in
private theorem unit_sub_mem (u : unitFiltration E j) :
    (u.val : E) - 1 ∈ lattice E (j : ℤ) := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  exact (mem_unitFiltration_succ_iff_sub_mem_lattice E i u.val).mp u.property

private def leading (u : unitFiltration E j) : ringOfIntegers E :=
  ⟨((u.val : E) - 1) / (pi : E)^j, (mem_lattice_zero_iff E).mp (by
    rw [div_mem_lattice_iff E _ _ (j : ℤ) 0 (ord_power E pi hpi j), add_zero]
    exact unit_sub_mem E j hj u)⟩

local notation "L₃" => leading E pi hpi j hj
local notation "r₃" => commonResidue F E hdeg hres

/-- The coordinate of the first possible nonzero residue, in the base field. -/
def digit (u : unitFiltration E j) : ResidueField F :=
  (r₃).symm (residueMap E (L₃ u))

local notation "d₃" => digit F E hdeg hres pi hpi j hj

theorem digit_mul (u v : unitFiltration E j) : d₃ (u*v) = d₃ u + d₃ v := by
  rw [digit, digit, digit, ← map_add, ← map_add, EmbeddingLike.apply_eq_iff_eq,
    residueMap_eq_residueMap_iff]
  have hcross := mul_mem_lattice E ((mem_lattice_zero_iff E).mpr (L₃ u).property)
    (unit_sub_mem E j hj v)
  have he : (L₃ (u*v) : E) - ((L₃ u + L₃ v : ringOfIntegers E) : E) =
      (L₃ u : E) * ((v.val : E) - 1) := by
    simp only [leading, Subring.coe_add, Subgroup.coe_mul, Units.val_mul]
    ring
  rw [he]
  exact lattice_antitone E (by omega) hcross

theorem digit_surjective : Function.Surjective d₃ := by
  intro z
  let b := teichmuller E (r₃ z)
  have hpow : (pi : E)^j ∈ lattice E (j : ℤ) := (mem_lattice E).mpr (ord_power E pi hpi j).ge
  have hx : (pi : E)^j * (b : E) ∈ lattice E (j : ℤ) := by
    simpa only [add_zero] using mul_mem_lattice E hpow ((mem_lattice_zero_iff E).mpr b.property)
  let u := positiveUnitOfLattice E hj ⟨_, hx⟩
  have hp : (pi : E)^j ≠ 0 := (ord_ne_top_iff E).mp (by rw [ord_power E pi hpi j]; simp)
  have hu : L₃ u = b := by
    apply Subtype.ext
    change ((u.val : E) - 1) / (pi : E)^j = (b : E)
    rw [show (u.val : E) = 1 + (pi : E)^j * (b : E) from coe_positiveUnitOfLattice E hj _,
      add_sub_cancel_left, mul_div_cancel_left₀ _ hp]
  exact ⟨u, by rw [digit, hu, residueMap_teichmuller, RingEquiv.symm_apply_apply]⟩

variable (c : unitFiltration E j →* ℂˣ)
  (hc : ∀ u : unitFiltration E j, u.val ∈ unitFiltration E (j+1) → c u = 1)

include hc in
private theorem same_digit (u v : unitFiltration E j) (he : d₃ u = d₃ v) : c u = c v := by
  have hs := (residueMap_eq_residueMap_iff E (L₃ u) (L₃ v)).mp ((r₃).symm.injective he)
  change ((u.val : E) - 1) / (pi : E)^j - ((v.val : E) - 1) / (pi : E)^j ∈ _ at hs
  rw [← sub_div, sub_sub_sub_cancel_right,
    div_mem_lattice_iff E _ _ (j : ℤ) 1 (ord_power E pi hpi j)] at hs
  rw [← div_eq_one, ← map_div]
  apply hc
  apply (div_mem_unitFiltration_iff_congruentAtDepth E (j+1) u.val v.val
    (unitFiltration_le_unitGroup E _ u.property) (unitFiltration_le_unitGroup E _ v.property)).mpr
  change (u.val : E) - (v.val : E) ∈ lattice E ((j+1 : ℕ) : ℤ)
  simpa only [Nat.cast_add, Nat.cast_one] using hs

include hc hψ in
theorem exists_coefficient : ∃ a : ResidueField F, ∀ u : unitFiltration E j,
    (c u : ℂ) = basePsi F ψ hψ (a * d₃ u) := by
  letI := residueFieldFintype F
  choose s hs using digit_surjective F E hdeg hres pi hpi j hj
  have hz : d₃ 1 = 0 := by
    have he := digit_mul F E hdeg hres pi hpi j hj 1 1
    simpa using he
  have hd := same_digit F E hdeg hres pi hpi j hj c hc
  let χ : FiniteAddChar (ResidueField F) :=
    { toFun := fun z => (c (s z) : ℂ)
      map_zero_eq_one' := by rw [hd _ 1 ((hs _).trans hz.symm), map_one, Units.val_one]
      map_add_eq_mul' := by
        intro x y
        rw [hd _ (s x * s y) (by rw [hs, digit_mul, hs, hs]), map_mul, Units.val_mul] }
  refine ⟨finiteAddCharCoefficient _ (basePsi_ne_one F ψ hψ) χ, fun u => ?_⟩
  rw [finiteAddCharCoefficient_apply]
  exact congrArg (fun z : ℂˣ => (z : ℂ)) (hd u _ (hs _).symm)

/-- One diagonal entry detects the residue even in residue characteristic three. -/
private theorem read_residue (a : ResidueField F) (u : ringOfIntegers E) :
    (ψ.character (diag F ![a, 0, 0] * emb F E hdeg hres pi hpi (u : E)).trace : ℂ) =
      basePsi F ψ hψ (a * (r₃).symm (residueMap E u)) := by
  let z := (r₃).symm (residueMap E u)
  let D := diag F ![a, 0, 0]
  have he : (D * algebraMap F (Mat F) (teichmuller F z : F)).trace =
      (teichmuller F (a*z) : F) := by
    rw [Matrix.algebraMap_eq_diagonal, map_mul, Subring.coe_mul]
    simp [D, diag, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Fin.sum_univ_three]
  have hm := IwahoriTraceDual.mul_mem F (diag_mem F ![a, 0, 0])
    (IwahoriGradedTrace.emb_sub_scalar F E hdeg hres pi hpi u)
  rw [zero_add, mul_sub] at hm
  have ht := IwahoriTraceDual.trace_mem F hm
  rw [Matrix.trace_sub, he] at ht
  have htriv := (ψ.trivialOnLattice_iff 1).mpr (by omega) _ ht
  have hp := ContinuousAddChar.map_add_eq_mul ψ.character
    ((D * emb F E hdeg hres pi hpi (u : E)).trace - (teichmuller F (a*z) : F))
    (teichmuller F (a*z) : F)
  rw [sub_add_cancel, htriv, one_mul] at hp
  rw [hp]
  exact basePsi_normalization F ψ hψ _

include hc hψ hdeg hres hj hpi in
/-- Every character on one principal unit layer is a matrix trace phase
of the opposite depth, without a separability hypothesis. -/
theorem exists_matrix :
    ∃ Z : Mat F, InIwahoriPower F (-(j : ℤ)) Z ∧ ∀ u : unitFiltration E j,
      c u = ψ.character (Z * emb F E hdeg hres pi hpi ((u.val : E) - 1)).trace := by
  obtain ⟨a, ha⟩ := exists_coefficient F E hdeg hres pi hpi ψ hψ j hj c hc
  let D := diag F ![a, 0, 0]
  refine ⟨D * emb F E hdeg hres pi hpi ((pi : E)^j)⁻¹, ?_, ?_⟩
  · have hB : InIwahoriPower F (-(j : ℤ)) (emb F E hdeg hres pi hpi ((pi : E)^j)⁻¹) := by
      rw [emb_mem_iff, mem_lattice, ord_inv, ord_power E pi hpi j]
      exact le_rfl
    simpa only [zero_add] using IwahoriTraceDual.mul_mem F (diag_mem F ![a, 0, 0]) hB
  · intro u
    apply Units.ext
    rw [ha u, mul_assoc, ← map_mul, ← div_eq_inv_mul]
    exact (read_residue F E hdeg hres pi hpi ψ hψ a (L₃ u)).symm

end
end GL3LLC.FieldLayerDual
