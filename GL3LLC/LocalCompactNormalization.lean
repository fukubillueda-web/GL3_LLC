import GL3LLC.LocalCompactCenter
import GL3LLC.LocalWildOrder
import GL3LLC.LocalSkewScalar

/-!
# Comparing the two inducing representations in §7

We work on the actual finite subgroup J⁰ and its preimage in FˣK.
The Heisenberg condition only concerns J¹. The determinant condition
and the action of the scalar uniformizer concern the wild extension.
-/
open LanglandsFirstMainLemma
namespace GL3LLC.LocalUnram.Compact
open GodementJacquet RankThree CubicInductionConstant
noncomputable section
variable (F L : Type) [Field F] [Field L]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra F L] [ValuativeExtension F L] [Module.Finite F L] [IsGalois F L]
  {r : ℕ} (hr : 1 < r) (D : Skew.Frame (R F r) (R L r))
local notation "H" => Wild.J F L D
local notation "pos" => Nat.zero_lt_of_lt hr

def IntegralFrame (hdeg : Module.finrank F L = 3) (hres : residueDegree F L = 3) : Prop :=
  ∃ (g : L ≃ₐ[F] L) (he : ramificationIndex F L = 1) (hg : g ≠ 1),
    D = Skew.frame F L r g hdeg hres he hg

def Jone : Subgroup H :=
  (Skew.principal F r 1 pos).comap (H).subtype

theorem torus_one (hd : Module.finrank F L = 3) (hf : residueDegree F L = 3)
    (hD : IntegralFrame F L D hd hf) (t : (R L r)ˣ) :
    Skew.reduction F r 1 pos (D.embed t) = 1 ↔ Wild.res L pos t = 1 := by
  obtain ⟨g,he,hg,rfl⟩ := hD
  have h := Skew.embed_scalar F L r g hd hf he hg pos t 1
  rw [← map_one (Skew.reduction F r 1 pos),Skew.reduction_one]
  rw [← Units.val_inj (a := Wild.res L pos t)]
  simpa only [Skew.ScalarAt,Units.val_one,map_one,one_smul] using! h

/-- The group on which the Heisenberg condition is imposed is U_L¹ K^h. -/
theorem Jone_iff (hd : Module.finrank F L = 3) (hf : residueDegree F L = 3)
    (hD : IntegralFrame F L D hd hf) (x : H) :
    x ∈ Jone F L hr D ↔
      ∃ t, Wild.res L pos t = 1 ∧ ∃ u ∈ Skew.principal F r (r/2) (Nat.div_le_self _ _),
        x.val = D.embed t * u := by
  obtain ⟨t,u,hu,he⟩ := (Skew.level_product F L r (r/2) _ D x.val).mp x.property
  have aux (v : GM F r) (hv : v ∈ Skew.principal F r (r/2) (Nat.div_le_self _ _)) :
      Skew.reduction F r 1 pos v = 1 := by
    have e : Skew.reduction F r (r/2) (Nat.div_le_self _ _) v =
        Skew.reduction F r (r/2) (Nat.div_le_self _ _) 1 := by
      rw [map_one]; exact hv
    simpa only [map_one] using Skew.reduction_le F r (r/2) _ (show 1 ≤ r/2 by omega) e
  change Skew.reduction F r 1 pos x.val = 1 ↔ _
  constructor
  · intro hx
    rw [he,map_mul,aux u hu,mul_one] at hx
    exact ⟨t,(torus_one F L hr D hd hf hD t).mp hx,u,hu,he⟩
  · rintro ⟨s,hs,v,hv,eq⟩
    rw [eq,map_mul,aux v hv,mul_one,torus_one F L hr D hd hf hD]
    exact hs

variable (ξ : ContinuousQuasiChar L) (μ : Wild.J F L D →* ℂˣ)

def Tame : Prop :=
  (∀ x ∈ Jone F L hr D, μ x = 1) ∧
  ∀ a, μ (Wild.tame F L D a) =
    ξ ((unitGroupMulEquivRingOfIntegers L).symm (teichmullerUnits L a)).val

/-- The defining restriction to U_L¹ and K^j in the minimal stratum.
The same coefficient must give both actions on the intersection. -/
def Simple {W : Type} [AddCommGroup W] [Module ℂ W]
    (σ : Representation ℂ (Jone F L hr D) W) : Prop :=
  Representation.IsIrreducible σ ∧
  (∀ (x : Jone F L hr D) (t : (R L r)ˣ), x.val = Wild.embed F L D t →
    σ x = (ξ ((unitGroupMulEquivRingOfIntegers L).symm (Skew.liftUnit L r pos t)).val : ℂ) • 1) ∧
  ∃ (β : R L r) (ψ : AddChar (R F r) ℂ),
    ∀ x : Jone F L hr D, x.val.val ∈ Skew.principal F r ((r+1)/2) (by omega) →
      σ x = ψ (Matrix.trace (D.mult β * (x.val.val.val - 1))) • 1

variable (κ : FDRep ℂ (Wild.J F L D))

def restore : Representation ℂ H κ := pull (MonoidHom.id H) μ κ.ρ

omit [Algebra F L] [ValuativeExtension F L] [Module.Finite F L] [IsGalois F L] in
theorem strip (ht : Tame F L hr D ξ μ) :
    (restore F L D μ κ).comp (Jone F L hr D).subtype =
      κ.ρ.comp (Jone F L hr D).subtype := by
  apply MonoidHom.ext
  intro x
  change (μ x.val:ℂ) • κ.ρ x.val = κ.ρ x.val
  rw [ht.1 x.val x.property,Units.val_one,one_smul]

/-- Agreement on the residue units uniquely determines the tame factor. -/
theorem tame_unique (hd : Module.finrank F L = 3) (hf : residueDegree F L = 3)
    (hD : IntegralFrame F L D hd hf) (ht : Tame F L hr D ξ μ)
    {ν : Wild.J F L D →* ℂˣ} (ht' : Tame F L hr D ξ ν) : μ = ν := by
  apply MonoidHom.ext
  intro x
  obtain ⟨t,u,hu,e⟩ := (Skew.level_product F L r (r/2) _ D x.val).mp x.property
  let a := Wild.res L pos t
  let y := Wild.tame F L D a
  have h : y⁻¹ * x ∈ Jone F L hr D := by
    refine (Jone_iff F L hr D hd hf hD _).mpr ⟨(Wild.lift L r a)⁻¹ * t,?_,u,hu,?_⟩
    · rw [map_mul,map_inv,Wild.res_lift,inv_mul_cancel]
    · change (D.embed (Wild.lift L r a))⁻¹ * x.val = _
      rw [e,map_mul,map_inv,mul_assoc]
  have hy : μ y = ν y := (ht.2 a).trans (ht'.2 a).symm
  calc μ x = μ (y * (y⁻¹ * x)) := by rw [mul_inv_cancel_left]
       _ = ν (y * (y⁻¹ * x)) := by rw [map_mul μ y,map_mul ν y,ht.1 _ h,ht'.1 _ h,hy]
       _ = ν x := by rw [mul_inv_cancel_left]

omit [Algebra F L] [ValuativeExtension F L] [Module.Finite F L] [IsGalois F L]

variable (π : Fˣ) (hπ : ord F (π:F) = 1)
local notation "P" => project F π hπ r

def fullWild : FDRep ℂ (pre P H) := FDRep.of (κ.ρ.comp (toH P))

theorem determinant_lift
    (h : ∃ n : ℕ, determinantCharacter κ ^ (residueCharacteristic F ^ n) = 1) :
    ∃ n : ℕ, determinantCharacter (fullWild F L D κ π hπ) ^ (residueCharacteristic F ^ n) = 1 := by
  obtain ⟨n,hn⟩ := h
  refine ⟨n,MonoidHom.ext fun x => ?_⟩
  have e := DFunLike.congr_fun hn (toH P x)
  rw [MonoidHom.pow_apply,MonoidHom.one_apply] at e ⊢
  rw [show determinantCharacter (fullWild F L D κ π hπ) x = determinantCharacter κ (toH P x) from Units.ext rfl]
  exact e

theorem scalar_action (c : ℂˣ) :
    ∃ x : pre P H, x.val = scalar F π ∧
      (fullWild F L D κ π hπ).ρ x = 1 ∧
      (extend F π hπ c) (toB P x) * μ (toH P x) = c := by
  obtain ⟨b,hb,hp,hc⟩ := uniformizer F π hπ r c
  let x : pre P H := up P b (by rw [hp]; exact (H).one_mem)
  have hx : toH P x = (1:H) := Subtype.ext hp
  refine ⟨x,hb,?_,?_⟩
  · change κ.ρ (toH P x) = 1
    rw [hx,map_one]
  · rw [hx,map_one,mul_one]
    exact hc

end
end GL3LLC.LocalUnram.Compact
