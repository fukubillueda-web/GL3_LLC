import GL3LLC.LocalRamDigits
import GL3LLC.PrincipalLayerIndex
import GL3LLC.Section17ScalarApproximation

/-!
# The scalar subgroup and the index in the Heisenberg dimension formula

The index is computed for the principal products themselves. The
representatives use two free digits and a field lift for the third.
Neither statement requires a condition on the residue characteristic.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.LocalRam

open ArtinTraceCharacter IwahoriDeterminantPhase StationaryQuadraticConductor
open CubicInductionConstant EpsilonPower AutomorphicCubic CubicIwahoriBasis
open IwahoriUnits Section17IwahoriPowers GodementJacquet IwahoriTopology
open Section17Supercuspidal VectorInduction RankThree CubicStationaryArithmetic
open scoped Classical

noncomputable section

open IwahoriGradedTrace IwahoriDigits IwahoriPlane IwahoriCosets CubicResidueData

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
variable {E : Type} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] [Algebra F E] [ValuativeExtension F E] [Module.Finite F E]
  {hdeg : Module.finrank F E = 3} {hres : residueDegree F E = 1}
  {pi : ringOfIntegers E} {hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E)}
  {ψ : LocalAddCharData F} {m : ℕ} {β : E} {ξ : ContinuousQuasiChar E}
  {h : ℕ} (hh : 0 < h)

local notation "B₀" => emb F E hdeg hres pi hpi
local notation "j₀" => embUnit F E hdeg hres pi hpi
local notation "A₀" => B₀ ((pi:E)^h)
local notation "hA₀" => pow_mem F E hdeg hres pi hpi h
local notation "U₀" => U F (h:ℤ) (Nat.cast_pos.mpr hh)
local notation "U₁" => U F ((h:ℤ)+1) (Int.add_pos_of_nonneg_of_pos (Int.natCast_nonneg h) one_pos)
local notation "K₀" => ResidueField F
local notation "R₀" => RingEquiv.symm (commonResidue F E hdeg hres)
local notation "y₀" => digitUnit E pi hpi h hh

local notation "J₁" => principalProduct F E hdeg hres pi hpi h hh
local notation "H₁" => principalProduct F E hdeg hres pi hpi (h+1) (Nat.succ_pos h)
local notation "T₁" => principalTransversal F E hdeg hres pi hpi h hh
local notation "ι₁" => Units.map (RingHom.toMonoidHom (algebraMap F E))

private theorem principal_cover (g : Group3 F) (hg : g ∈ J₁) :
    ∃ z, (T₁ z)⁻¹ * g ∈ H₁ := by
  obtain ⟨t,u,hu,he⟩ := (J₁).inv_mem hg
  change g⁻¹ = j₀ t.val * u at he
  obtain ⟨v,hv,_⟩ := unique_digit (hdeg:=hdeg) (hres:=hres) (pi:=pi) (hpi:=hpi)
    hh u⁻¹ ((U₀).inv_mem hu)
  let y := commonResidue F E hdeg hres (v 2)
  let z := (v 0-v 2,v 1-v 2)
  have hd : vec z + (fun _ => R₀ y) = v := by
    rw [show R₀ y = v 2 from (commonResidue F E hdeg hres).symm_apply_apply _]
    funext i
    fin_cases i <;> simp [vec,z]
  have ht := hasDigit_rep (hdeg:=hdeg) (hres:=hres) (pi:=pi) (hpi:=hpi) hh (vec z)
  have hr : (T₁ z * j₀ (y₀ y))⁻¹ * u⁻¹ ∈ U₁ :=
    ((ht.mul hh (field_digit hh y)).congr hh hv).mpr hd
  have hU : U₁ ≤ H₁ := TorusProduct.le_prod _ _ _
  have hy : j₀ (y₀ y) ∈ H₁ :=
    ⟨⟨y₀ y,unitFiltration_antitone E hh (digitUnit_mem E pi hpi h hh y)⟩,
      1,(U F _ _).one_mem,(mul_one _).symm⟩
  have hk : j₀ t.val ∈ H₁ := ⟨t,1,(U F _ _).one_mem,(mul_one _).symm⟩
  refine ⟨z,?_⟩
  rw [show g = u⁻¹ * (j₀ t.val)⁻¹ by rw [←mul_inv_rev,←he,inv_inv],←mul_assoc]
  apply (H₁).mul_mem _ ((H₁).inv_mem hk)
  simpa only [mul_inv_rev,mul_assoc,mul_inv_cancel_left] using (H₁).mul_mem hy (hU hr)

/-- Two coordinates for the quotient J¹/H¹ of consecutive principal products. -/
def quotient_equiv : (K₀ × K₀) ≃ (J₁ ⧸ (H₁).subgroupOf J₁) := by
  let r (z : K₀ × K₀) : J₁ := ⟨T₁ z,principalTransversal_mem F E hdeg hres pi hpi h hh z⟩
  refine Equiv.ofBijective (fun z => QuotientGroup.mk (r z)) ⟨?_,?_⟩
  · intro v w hvw
    exact principalTransversal_sep F E hdeg hres pi hpi h hh v w
      ((QuotientGroup.eq (a:=r v) (b:=r w)).mp hvw)
  · intro y
    obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective y
    obtain ⟨v,hv⟩ := principal_cover (hdeg:=hdeg) (hres:=hres) (pi:=pi) (hpi:=hpi)
      hh g.val g.property
    exact ⟨v,QuotientGroup.eq.mpr hv⟩

theorem principal_index : (H₁).relIndex J₁ = (residueCard F)^2 := by
  letI := residueFieldFintype F
  rw [Subgroup.relIndex,Subgroup.index_eq_card,←Nat.card_congr
    (quotient_equiv (hdeg:=hdeg) (hres:=hres) (pi:=pi) (hpi:=hpi) hh),
    Nat.card_prod,Nat.card_eq_fintype_card,sq]
  rfl

include hdeg hres in
/-- An element of order divisible by three belongs to Fˣ U_E¹. -/
theorem scalar_of_order (z : Eˣ) (hz : (3:ℤ) ∣ unitOrder E z) :
    ∃ t : Fˣ, z / ι₁ t ∈ unitFiltration E 1 := by
  obtain ⟨k,hk⟩ := hz
  obtain ⟨c,hc⟩ := exists_ord_eq F k
  let C := Units.mk0 c ((ord_ne_top_iff F).mp (by rw [hc];simp))
  let u := z / ι₁ C
  have he := ramification_three F E hdeg hres
  have hu : ord E (u:E) = 0 := by
    unfold u
    rw [Units.val_div_eq_div_val]
    change ord E ((z:E)/algebraMap F E c) = 0
    rw [ord_div,ord_coe_eq_unitOrder,hk,ord_algebraMap,he,hc,←WithTop.coe_nsmul,
      nsmul_eq_mul,←WithTop.LinearOrderedAddCommGroup.coe_sub]
    norm_num
  obtain ⟨p,hp⟩ := exists_ord_eq F 1
  obtain ⟨b,hb,hd⟩ := Section17ScalarApproximation.exists_scalar_approximation F E
    he hres 0 p hp (u:E) (by simpa using hu)
  simp only [Nat.cast_zero,neg_zero,WithTop.coe_zero] at hb
  let B := Units.mk0 b ((ord_ne_top_iff F).mp (by rw [hb];simp))
  have hB : ord E (ι₁ B:E) = 0 := by
    change ord E (algebraMap F E b) = _
    rw [ord_algebraMap,hb,smul_zero]
  refine ⟨C * B,?_⟩
  rw [map_mul,←div_div]
  change u / ι₁ B ∈ unitFiltration E 1
  rw [div_mem_unitFiltration_iff_congruentAtDepth E _ _ _
    ((mem_unitGroup_iff_ord_eq_zero E u).mpr hu)
    ((mem_unitGroup_iff_ord_eq_zero E _).mpr hB),congruentAtDepth_iff_sub_mem_lattice]
  simp only [pow_zero,map_one,one_mul] at hd
  exact hd


end

end GL3LLC.LocalRam
