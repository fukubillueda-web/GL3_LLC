import GL3LLC.AutomorphicCoreSum

/-!
# Removing field digits from the even plane

In residue characteristic three, every plane digit is a scalar triple
plus a triple (z, −z, 0). The scalar representative belongs to the field
unit filtration. The remaining q representatives suffice modulo the
field units and the next Iwahori layer.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.AutomorphicCubic

open GodementJacquet CubicIwahoriBasis Section17IwahoriPowers IwahoriUnits IwahoriPlane
open IwahoriCosets IwahoriDigits AutomorphicGaussian

variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

private theorem inv_digit {r : ℤ} {hr : 0 < r} {A : Mat F} {hA : InIwahoriPower F r A}
    {x : Fin 3 → ResidueField F} {g : Group3 F}
    (hg : (rep F r hr A hA x)⁻¹ * g ∈ U F (r + 1) (by omega)) :
    (rep F r hr A hA (-x))⁻¹ * g⁻¹ ∈ U F (r + 1) (by omega) := by
  let k := rep F r hr A hA (-x)
  have hk : (rep F r hr A hA (-x))⁻¹ * k ∈ U F (r + 1) (by omega) := by simp [k]
  have he := mul_digit F r hr A hA hg hk
  rw [rep_inv_mul_mem_iff, add_neg_cancel, diag_zero, mul_zero, sub_zero] at he
  have hprod : g * k ∈ U F (r + 1) (by omega) := he
  simpa only [mul_inv_rev] using (U F (r + 1) (by omega)).inv_mem hprod

/-- A complementary line to the scalar line in the plane. -/
noncomputable def lineDigit (z : ResidueField F) : Plane (ResidueField F) :=
  ⟨![z, -z, 0], by rw [Fin.sum_univ_three]; exact (add_zero _).trans (add_neg_cancel z)⟩

theorem plane_digit_split (hchar : residueCharacteristic F = 3) (x : Plane (ResidueField F)) :
    x.val = (scalarDigit F hchar (x.val 2)).val + (lineDigit F (x.val 0 - x.val 2)).val := by
  have hx := x.property
  have hs := (scalarDigit F hchar (x.val 2)).property
  rw [Fin.sum_univ_three] at hx hs
  change x.val 2 + x.val 2 + x.val 2 = 0 at hs
  funext i
  fin_cases i
  · exact (add_sub_cancel _ _).symm
  · change x.val 1 = x.val 2 + -(x.val 0 - x.val 2)
    linear_combination hx - hs
  · exact (add_zero _).symm

variable (E : Type) [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] [Algebra F E] [ValuativeExtension F E] [Module.Finite F E]
  (hdeg : Module.finrank F E = 3) (hres : residueDegree F E = 1)
  (pi : ringOfIntegers E) (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
  (h : ℕ) (hh : 0 < h)

noncomputable def krep (z : ResidueField F) : Group3 F :=
  coreRep F E hdeg hres pi hpi h hh (lineDigit F z)

theorem krep_mem (z : ResidueField F) :
    krep F E hdeg hres pi hpi h hh z ∈ planeGroup F E hdeg hres pi hpi h hh :=
  coreRep_mem_plane F E hdeg hres pi hpi h hh _

theorem scalar_coreRep (hchar : residueCharacteristic F = 3) (z : ResidueField F) :
    ∃ t : Eˣ, t ∈ unitFiltration E h ∧
      embUnit F E hdeg hres pi hpi t =
        coreRep F E hdeg hres pi hpi h hh (scalarDigit F hchar z) := by
  let v : E := (pi : E) ^ h * algebraMap F E (teichmuller F z : F)
  have hv : emb F E hdeg hres pi hpi v =
      emb F E hdeg hres pi hpi ((pi : E) ^ h) * diag F (scalarDigit F hchar z).val := by
    unfold v
    rw [map_mul, AlgHom.commutes, Matrix.algebraMap_eq_diagonal]
    rfl
  have hmem : v ∈ lattice E (h : ℤ) := by
    rw [← emb_mem_iff F E hdeg hres pi hpi, hv]
    exact scaled_digit_mem F (pow_mem F E hdeg hres pi hpi h) _
  let t := positiveUnitOfLattice E hh ⟨v, hmem⟩
  refine ⟨t.val, t.property, Units.ext ?_⟩
  rw [embUnit_val, coreRep_val, show (t.val : E) = 1 + v from coe_positiveUnitOfLattice E hh _,
    map_add, map_one, hv]

/-- Every plane element has one of the indicated q right representatives. -/
theorem krep_cover (hchar : residueCharacteristic F = 3) (g : Group3 F)
    (hg : g ∈ planeGroup F E hdeg hres pi hpi h hh) :
    ∃ (z : ResidueField F) (t : Eˣ) (u : Group3 F), t ∈ unitFiltration E h ∧
      u ∈ U F ((h : ℤ) + 1) (by omega) ∧
      g = embUnit F E hdeg hres pi hpi t * u * krep F E hdeg hres pi hpi h hh z := by
  obtain ⟨x, hx⟩ := (mem_K F _ _ _ _ g).mp hg
  let z := x.val 0 - x.val 2
  obtain ⟨t, ht, he⟩ := scalar_coreRep F E hdeg hres pi hpi h hh hchar (x.val 2)
  let T := embUnit F E hdeg hres pi hpi t
  let k := krep F E hdeg hres pi hpi h hh z
  have hT : (coreRep F E hdeg hres pi hpi h hh (scalarDigit F hchar (x.val 2)))⁻¹ * T ∈
      U F ((h : ℤ) + 1) (by omega) := by simp [T, he]
  have hk : (coreRep F E hdeg hres pi hpi h hh (lineDigit F z))⁻¹ * k ∈
      U F ((h : ℤ) + 1) (by omega) := by simp [k, krep]
  refine ⟨z, t, T⁻¹ * g * k⁻¹, ht, ?_, ?_⟩
  · unfold coreRep at hT hk
    have hu := mul_digit F _ _ _ _ (mul_digit F _ _ _ _ (inv_digit F hT) hx) (inv_digit F hk)
    have hz : -(scalarDigit F hchar (x.val 2)).val + x.val + -(lineDigit F z).val = 0 := by
      have hsplit : x.val = (scalarDigit F hchar (x.val 2)).val + (lineDigit F z).val :=
        plane_digit_split F hchar x
      exact (congrArg (fun d => -(scalarDigit F hchar (x.val 2)).val + d +
        -(lineDigit F z).val) hsplit).trans (by abel)
    rw [rep_inv_mul_mem_iff, hz, diag_zero, mul_zero, sub_zero] at hu
    exact hu
  · change g = T * (T⁻¹ * g * k⁻¹) * k
    group

/-- Commutators of the positive layer with the plane disappear in the next layer. -/
theorem U_plane_commutator (g : Group3 F) (hg : g ∈ U F (h : ℤ) (by omega))
    (k : Group3 F) (hk : k ∈ planeGroup F E hdeg hres pi hpi h hh) :
    g * k * g⁻¹ * k⁻¹ ∈ U F ((h : ℤ) + 1) (by omega) := by
  obtain ⟨y, hy⟩ := (mem_K F _ _ _ _ k).mp hk
  have hp : ord E ((pi : E) ^ h) = ((h : ℤ) : WithTop ℤ) := by
    rw [ord_pow, ord_uniformizer E hpi]
    simp
  obtain ⟨x, hx, _⟩ := exists_unique_emb_digit F E hdeg hres pi hpi _ hp (g.val - 1) hg
  have hx' := (rep_inv_mul_mem_iff F (h : ℤ) (by omega) _ (pow_mem F E hdeg hres pi hpi h)
    x g).mpr hx
  have hprod := mul_digit F _ _ _ _
    (mul_digit F _ _ _ _ (mul_digit F _ _ _ _ hx' hy) (inv_digit F hx')) (inv_digit F hy)
  rw [rep_inv_mul_mem_iff, show x + y.val + -x + -y.val = 0 by abel,
    diag_zero, mul_zero, sub_zero] at hprod
  exact hprod

end GL3LLC.AutomorphicCubic
