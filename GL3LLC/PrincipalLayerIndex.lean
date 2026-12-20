import GL3LLC.CubicSimpleCharacter
import GL3LLC.IwahoriPlaneDiagonal
import GL3LLC.IwahoriPlaneQuotient

/-!
# Relative index of consecutive principal products

Modulo the next Iwahori layer, the field units account for the constant
triples. Each coset of the smaller principal product therefore has a
unique representative with digit `(a,b,0)`.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.AutomorphicCubic

open GodementJacquet CubicIwahoriBasis Section17IwahoriPowers IwahoriUnits IwahoriPlane
open IwahoriCosets IwahoriDigits CubicResidueData

noncomputable section

variable (F E : Type) [Field F] [Field E]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [ValuativeExtension F E] [Module.Finite F E]
  (hdeg : Module.finrank F E = 3) (hres : residueDegree F E = 1)
  (pi : ringOfIntegers E) (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
  (h : ℕ) (hh : 0 < h)

local notation "e₃" => embUnit F E hdeg hres pi hpi
local notation "J₃" => principalProduct F E hdeg hres pi hpi h hh
local notation "H₃" => principalProduct F E hdeg hres pi hpi (h+1) (Nat.succ_pos h)
local notation "U₃" => U F (h : ℤ) (Int.natCast_pos.mpr hh)
local notation "D₃" => U F ((h : ℤ) + 1) (by omega)
local notation "R₃" => rep F (h : ℤ) (Int.natCast_pos.mpr hh)
  (emb F E hdeg hres pi hpi ((pi : E) ^ h)) (pow_mem F E hdeg hres pi hpi h)
local notation "k₃" => ResidueField F

theorem principalProduct_succ_le : H₃ ≤ J₃ := by
  rintro _ ⟨t, u, hu, rfl⟩
  exact ⟨t, u, U_antitone F _ _ (by omega) hu, rfl⟩

private theorem principal_digit (g : Group3 F) (hg : g ∈ U₃) :
    ∃! x, (R₃ x)⁻¹ * g ∈ D₃ := by
  have hp : ord E ((pi : E) ^ h) = ((h : ℤ) : WithTop ℤ) := by
    rw [ord_pow, ord_uniformizer E hpi]
    simp
  simp only [rep_inv_mul_mem_iff]
  exact exists_unique_emb_digit F E hdeg hres pi hpi _ hp (g.val - 1) hg

/-- An embedded field unit in the layer has the same digit on all three lines. -/
private theorem principal_field_digit (t : Eˣ) (ht : e₃ t ∈ U₃) :
    ∃ a : k₃, (R₃ (fun _ => a))⁻¹ * e₃ t ∈ D₃ := by
  have hd : (t : E) - 1 ∈ lattice E (h : ℤ) := by
    rw [← emb_mem_iff F E hdeg hres pi hpi, map_sub, map_one, ← embUnit_val]
    exact ht
  have hp : ord E ((pi : E) ^ h) = ((h : ℤ) : WithTop ℤ) := by
    rw [ord_pow, ord_uniformizer E hpi]
    simp
  have hu : ((t : E) - 1) / (pi : E) ^ h ∈ lattice E 0 := by
    rw [div_mem_lattice_iff E _ _ (h : ℤ) 0 hp, add_zero]
    exact hd
  let u : ringOfIntegers E := ⟨_, (mem_lattice_zero_iff E).mp hu⟩
  let a := (commonResidue F E hdeg hres).symm (residueMap E u)
  have he := IwahoriGradedTrace.emb_sub_scalar F E hdeg hres pi hpi u
  dsimp only at he
  rw [Matrix.algebraMap_eq_diagonal] at he
  have hm := IwahoriTraceDual.mul_mem F (pow_mem F E hdeg hres pi hpi h) he
  have hne : (pi : E) ^ h ≠ 0 := (ord_ne_top_iff E).mp (by rw [hp]; simp)
  have hu' : (pi : E) ^ h * (u : E) = (t : E) - 1 := mul_div_cancel₀ _ hne
  rw [mul_sub, ← map_mul, hu', map_sub, map_one, ← embUnit_val] at hm
  exact ⟨a, (rep_inv_mul_mem_iff F _ _ _ _ _ _).mpr hm⟩

/-- Representatives for principal products have zero last digit. -/
def principalTransversal (z : k₃ × k₃) : Group3 F := R₃ ![z.1, z.2, 0]

local notation "T₃" => principalTransversal F E hdeg hres pi hpi h hh

theorem principalTransversal_mem (z : k₃ × k₃) : T₃ z ∈ J₃ :=
  (show U₃ ≤ J₃ from TorusProduct.le_prod _ _ _) (rep_mem F _ _ _ _ _)

theorem principalTransversal_sep (z w : k₃ × k₃) (hzw : (T₃ z)⁻¹ * T₃ w ∈ H₃) :
    z = w := by
  obtain ⟨t, u, hu, he⟩ := hzw
  change (T₃ z)⁻¹ * T₃ w = e₃ t.val * u at he
  have hu' : u ∈ D₃ := by simpa only [Nat.cast_add, Nat.cast_one] using hu
  have hu₀ := U_antitone F (Int.natCast_pos.mpr hh) _ (by omega) hu'
  have ht : e₃ t.val ∈ U₃ := by
    apply ((U₃).mul_mem_cancel_right hu₀).mp
    rw [← he]
    exact (U₃).mul_mem ((U₃).inv_mem (rep_mem F _ _ _ _ _)) (rep_mem F _ _ _ _ _)
  obtain ⟨a, ha⟩ := principal_field_digit F E hdeg hres pi hpi h hh t.val ht
  have hz : (R₃ ![z.1, z.2, 0])⁻¹ * T₃ z ∈ D₃ := by simp [principalTransversal]
  have hprod := (D₃).mul_mem (mul_digit F _ _ _ _ hz ha) hu'
  rw [mul_assoc, mul_assoc (T₃ z), ← he, mul_inv_cancel_left] at hprod
  have huniq := principal_digit F E hdeg hres pi hpi h hh (T₃ w) (rep_mem F _ _ _ _ _)
  have heq : ![z.1, z.2, 0] + (fun _ => a) = ![w.1, w.2, 0] :=
    huniq.unique hprod (by simp [principalTransversal])
  have ha0 : a = 0 := by simpa using congrFun heq 2
  exact Prod.ext (by simpa [ha0] using congrFun heq 0) (by simpa [ha0] using congrFun heq 1)

theorem principalTransversal_cover (hchar : residueCharacteristic F = 3)
    (g : Group3 F) (hg : g ∈ J₃) : ∃ z, (T₃ z)⁻¹ * g ∈ H₃ := by
  obtain ⟨s, u, hu, he⟩ := (J₃).inv_mem hg
  change g⁻¹ = e₃ s.val * u at he
  have hg' : g = u⁻¹ * (e₃ s.val)⁻¹ := by rw [← mul_inv_rev, ← he, inv_inv]
  obtain ⟨x, hx⟩ := (principal_digit F E hdeg hres pi hpi h hh u⁻¹ ((U₃).inv_mem hu)).exists
  let z := (x 0 - x 2, x 1 - x 2)
  obtain ⟨t, ht, ht'⟩ := scalar_coreRep F E hdeg hres pi hpi h hh hchar (x 2)
  have ha : (R₃ (fun _ => x 2))⁻¹ * e₃ t ∈ D₃ := by
    rw [ht']
    simp [coreRep, scalarDigit]
  have hz : (R₃ ![z.1, z.2, 0])⁻¹ * T₃ z ∈ D₃ := by simp [principalTransversal]
  have hprod := mul_digit F _ _ _ _ hz ha
  have hd : ![z.1, z.2, 0] + (fun _ => x 2) = x := by
    funext i
    fin_cases i <;> simp [z]
  rw [hd] at hprod
  have hrem : (e₃ t)⁻¹ * ((T₃ z)⁻¹ * u⁻¹) ∈ D₃ := by
    simpa only [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left] using
      (D₃).mul_mem ((D₃).inv_mem hprod) hx
  have hk : (T₃ z)⁻¹ * u⁻¹ ∈ H₃ := by
    refine ⟨⟨t, unitFiltration_antitone E hh ht⟩, _, ?_, (mul_inv_cancel_left (e₃ t) _).symm⟩
    simpa only [Nat.cast_add, Nat.cast_one] using hrem
  have hs : e₃ s.val ∈ H₃ := ⟨s, 1, (U F _ _).one_mem, (mul_one _).symm⟩
  refine ⟨z, ?_⟩
  rw [hg', ← mul_assoc]
  exact (H₃).mul_mem hk ((H₃).inv_mem hs)

/-- The pair of free digits parametrizes the actual quotient of principal products. -/
def principalQuotientEquiv (hchar : residueCharacteristic F = 3) :
    (k₃ × k₃) ≃ (J₃ ⧸ (H₃).subgroupOf J₃) := by
  let r (z : k₃ × k₃) : J₃ := ⟨T₃ z, principalTransversal_mem F E hdeg hres pi hpi h hh z⟩
  refine Equiv.ofBijective (fun z => QuotientGroup.mk (r z)) ⟨?_, ?_⟩
  · intro z w hzw
    exact principalTransversal_sep F E hdeg hres pi hpi h hh z w
      ((QuotientGroup.eq (a := r z) (b := r w)).mp hzw)
  · intro y
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
    obtain ⟨z, hz⟩ := principalTransversal_cover F E hdeg hres pi hpi h hh hchar g.val g.property
    exact ⟨z, QuotientGroup.eq.mpr hz⟩

/-- The square of the residue cardinality gives the even index. -/
theorem principalProduct_relIndex (hchar : residueCharacteristic F = 3) :
    Subgroup.relIndex H₃ J₃ = (residueCard F)^2 := by
  letI := residueFieldFintype F
  rw [Subgroup.relIndex, Subgroup.index_eq_card,
    ← Nat.card_congr (principalQuotientEquiv F E hdeg hres pi hpi h hh hchar),
    Nat.card_prod, Nat.card_eq_fintype_card, sq]
  rfl

end

end GL3LLC.AutomorphicCubic
