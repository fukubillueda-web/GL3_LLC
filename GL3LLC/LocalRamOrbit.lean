import GL3LLC.LocalPair
import GL3LLC.CubicInertiaDegree
import GL3LLC.CubicSourceUnits
import GL3LLC.IwahoriNormalizer
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Coordinates for the embeddings of a tame, totally ramified cubic

Adjust a uniformizer by a principal cube root so its cube lies in F.
The ratio of two conjugates is a cube root of unity, giving affine
coordinates on the three embeddings. This works in equal or mixed
characteristic and does not require a normal extension.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.LocalRam.Orbit

open LocalWeil CubicNormalOverfield CubicEmbeddingRepresentation IwahoriNormalizer
open scoped Classical CubicNormalOverfield LocalWeil

noncomputable section

variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

private theorem order_zpow (t : Fˣ) (n : ℤ) :
    unitOrder F (t^n) = n * unitOrder F t := by
  have h (k : ℕ) : unitOrder F (t^k) = (k:ℤ) * unitOrder F t := by
    apply WithTop.coe_injective
    rw [←ord_coe_eq_unitOrder,Units.val_pow_eq_pow_val,ord_pow,ord_coe_eq_unitOrder,
      ←WithTop.coe_nsmul,nsmul_eq_mul]
  cases n with
  | ofNat k => simpa using h k
  | negSucc k =>
    rw [Int.negSucc_eq,neg_mul,zpow_neg,←Nat.cast_succ,zpow_natCast,order_inv,h]

/-- The Frobenius image has order ±1. Either sign gives the same
permutation sign and hence suffices for the calculation. -/
theorem order_frobenius (τ : W F) (hτ : τ ∈ frobeniusLifts F) :
    unitOrder F (recMap F τ) = 1 ∨ unitOrder F (recMap F τ) = -1 := by
  obtain ⟨x,hx⟩ := exists_ord_eq F 1
  let u := Units.mk0 x ((ord_ne_top_iff F).mp (by rw [hx];simp))
  obtain ⟨g,hg⟩ := (reciprocity F).1 u
  obtain ⟨n,k,hk,hg'⟩ := exists_zpow_mul_inertia F τ hτ g
  have hv : unitOrder F (recMap F g) = 1 := by
    apply WithTop.coe_injective
    rw [←ord_coe_eq_unitOrder,hg]
    exact hx
  have hu : unitOrder F (recMap F k) = 0 := by
    apply WithTop.coe_injective
    rw [←ord_coe_eq_unitOrder]
    exact (mem_unitGroup_iff_ord_eq_zero F _).mp (recMap_mem_unitGroup_of_mem_inertia F k hk)
  rw [hg',map_mul,map_zpow,order_mul,hu,add_zero,order_zpow] at hv
  exact Int.isUnit_eq_one_or (isUnit_of_dvd_one ⟨n,hv.symm.trans (mul_comm _ _)⟩)

open Polynomial in
private theorem principal_cube (ht : ¬ residueCharacteristic F ∣ 3)
    (w : Fˣ) (hw : w ∈ unitFiltration F 1) :
    ∃ r : F, ord F r = 0 ∧ r^3 = (w:F) := by
  haveI : HenselianRing (ringOfIntegers F) (IsLocalRing.maximalIdeal (ringOfIntegers F)) := by
    letI := IsTopologicalAddGroup.rightUniformSpace F
    letI := isUniformAddGroup_of_addCommGroup (G:=F)
    infer_instance
  have ho := (mem_unitGroup_iff_ord_eq_zero F w).mp (unitFiltration_le_unitGroup F _ hw)
  let t : ringOfIntegers F := ⟨(w:F),(ord_nonneg_iff_mem_integer F _).mp ho.ge⟩
  let f : (ringOfIntegers F)[X] := X^3 - C t
  have hf : f.eval 1 ∈ IsLocalRing.maximalIdeal (ringOfIntegers F) := by
    apply (mem_lattice_one_iff_mem_maximalIdeal F _).mp
    have hd := (mem_unitFiltration_succ_iff_sub_mem_lattice F 0 _).mp hw
    simpa [f,t] using neg_mem_lattice F hd
  have hder : IsUnit (residueMap F (f.derivative.eval 1)) := by
    have h3 : (3:ResidueField F) ≠ 0 := by
      rw [←Nat.cast_three,ne_eq,ringChar.spec];exact ht
    rw [isUnit_iff_ne_zero]
    simp [f,map_ofNat]
    convert h3 using 2;norm_num
  obtain ⟨r,hr,_⟩ := HenselianRing.is_henselian f (monic_X_pow_sub_C t (by decide : 3 ≠ 0)) 1 hf hder
  have hp : r^3 = t := by simpa [IsRoot.def,f,sub_eq_zero] using hr
  have hpow : (r:F)^3 = (w:F) := by rw [←Subring.coe_pow,hp]
  refine ⟨r,?_,hpow⟩
  have h := congrArg (ord F) hpow
  rw [ord_pow,ho] at h
  obtain ⟨k,hk⟩ := WithTop.ne_top_iff_exists.mp ((ord_ne_top_iff F).mpr
    (show (r:F) ≠ 0 from fun he => w.ne_zero (by rw [←hpow,he];simp)))
  rw [←hk,←WithTop.coe_nsmul,WithTop.coe_eq_zero,nsmul_eq_mul] at h
  rw [←hk,WithTop.coe_eq_zero]
  omega

variable (E : Type) [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] [Algebra F E] [ValuativeExtension F E] [Module.Finite F E]
  (hdeg : Module.finrank F E = 3) (he : ramificationIndex F E = 3)
  (ht : ¬ residueCharacteristic F ∣ 3)

include hdeg he ht in
theorem uniformizer :
    ∃ p : E, ord E p = 1 ∧ ∃ a : F, p^3 = algebraMap F E a := by
  have hres : residueDegree F E = 1 := by
    have h := finrank_eq_ramificationIndex_mul_residueDegree F E
    rw [hdeg,he] at h
    omega
  obtain ⟨x,hx⟩ := exists_ord_eq E 1
  let u := Units.mk0 x ((ord_ne_top_iff E).mp (by rw [hx];simp))
  have hc := CubicSourceUnits.cube_div_norm_mem F E hdeg hres u
  have ht' : ¬ residueCharacteristic E ∣ 3 := by
    letI : Algebra (ResidueField F) (ResidueField E) := (extensionResidueMap F E).toAlgebra
    rw [show residueCharacteristic E = residueCharacteristic F from
      (Algebra.ringChar_eq (ResidueField F) (ResidueField E)).symm]
    exact ht
  obtain ⟨r,hr,hpow⟩ := principal_cube E ht' _ hc
  refine ⟨x/r,by rw [ord_div,hx,hr,sub_zero];rfl,(normUnits F E u:F),?_⟩
  rw [Units.val_div_eq_div_val,Units.val_pow_eq_pow_val] at hpow
  have hr' : r^3 ≠ 0 := pow_ne_zero _ ((ord_ne_top_iff E).mp (by rw [hr];simp))
  rw [div_pow,div_eq_iff hr',mul_comm]
  exact ((eq_div_iff (show algebraMap F E (normUnits F E u:F) ≠ 0 from
    (map_ne_zero _).mpr (Units.ne_zero _))).mp hpow).symm

private theorem coords {X : Type} [Fintype X] (hX : Fintype.card X = 3)
    (Y : X → AlgebraicClosure F) (hy : Function.Injective Y) (b : X)
    (hn : ∀ x, Y x ≠ 0) (hc : ∀ x, Y x ^ 3 = Y b ^ 3)
    (g : W F) (P : X → X) (hP : ∀ x, Y (P x) = g.val (Y x))
    (q : ℕ) (hg : ∀ z : AlgebraicClosure F, z^3 = 1 → g.val z = z ^ q) :
    ∃ (e : X ≃ ZMod 3) (a : ZMod 3), ∀ z, e (P z) = a + (q:ZMod 3) * e z := by
  let r := fun x => Y x / Y b
  have hr (x) : r x ^ 3 = 1 := by
    unfold r
    rw [div_pow,hc,div_self (pow_ne_zero _ (hn b))]
  have hi : Function.Injective r := by
    intro x y h
    exact hy ((div_left_inj' (hn b)).mp h)
  haveI : Nontrivial X := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨c,hc'⟩ := exists_ne b
  have hne : r c ≠ 1 := by
    intro he
    exact hc' (hy ((div_eq_one_iff_eq (hn b)).mp he))
  haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hp : IsPrimitiveRoot (r c) 3 :=
    IsPrimitiveRoot.iff_orderOf.mpr (orderOf_eq_prime (hr c) hne)
  have hfin : IsOfFinOrder (r c) := isOfFinOrder_iff_pow_eq_one.mpr ⟨3,by decide,hr c⟩
  choose f _ hpow using fun x => hp.eq_pow_of_pow_eq_one (hr x)
  have he : Function.Bijective (fun x => (f x:ZMod 3)) := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_,by rw [ZMod.card,hX]⟩
    intro x y h
    apply hi
    rw [←hpow x,←hpow y,hfin.pow_eq_pow_iff_modEq,←hp.eq_orderOf,←ZMod.natCast_eq_natCast_iff]
    exact h
  refine ⟨Equiv.ofBijective _ he,(f (P b):ZMod 3),?_⟩
  intro x
  change (f (P x):ZMod 3) = f (P b)+(q:ZMod 3)*f x
  rw [←Nat.cast_mul,←Nat.cast_add,ZMod.natCast_eq_natCast_iff,hp.eq_orderOf,
    ←hfin.pow_eq_pow_iff_modEq,pow_add,pow_mul',hpow,hpow,hpow,←hg _ (hr x)]
  unfold r
  rw [hP,hP,map_div₀]
  have hgn := (map_ne_zero g.val).mpr (hn b)
  field_simp [hn b]

variable [Algebra.IsSeparable F E]

include hdeg he ht in
/-- Coordinates on embeddings by ratios of conjugate uniformizers. -/
theorem affine (g : W F) (q : ℕ)
    (hg : ∀ z : AlgebraicClosure F, z^3 = 1 → g.val z = z ^ q) :
    ∃ (e : Points F E ≃ ZMod 3) (a : ZMod 3),
      ∀ z, e (g • z) = a + (q:ZMod 3) * e z := by
  obtain ⟨p,hp,t,htp⟩ := uniformizer F E hdeg he ht
  let π : ringOfIntegers E := ⟨p,(ord_nonneg_iff_mem_integer E _).mp
    (by rw [hp];exact zero_le_one)⟩
  have hπ := (ord_eq_one_iff_isUniformizer E p).mp hp
  have hres : residueDegree F E = 1 := by
    have h := finrank_eq_ramificationIndex_mul_residueDegree F E
    rw [hdeg,he] at h
    omega
  let B := PowerBasis.ofAdjoinEqTop (Algebra.IsIntegral.isIntegral p)
    (CubicDifferent.field_adjoin_eq_top_of_integer_adjoin_eq_top F E π
      (algebra_adjoin_uniformizer_eq_top_of_residueDegree_eq_one F E hres π hπ))
  let Y := fun z : Points F E => closureMap F E (z p)
  have hi : Function.Injective Y := by
    intro x y h
    exact B.algHom_ext ((closureMap F E).injective h)
  have hn (z) : Y z ≠ 0 :=
    (map_ne_zero _).mpr ((map_ne_zero _).mpr hπ.ne_zero)
  have hc (z) : Y z ^ 3 = algebraMap F (AlgebraicClosure F) t := by
    unfold Y
    rw [←map_pow,←map_pow,htp,AlgHom.commutes,AlgHom.commutes]
  refine coords F (card_embeddings_eq_three F E (overfield F E) hdeg) Y hi (base F E)
    hn (fun z => (hc z).trans (hc _).symm) g (fun y => g • y) ?_ q hg
  intro z
  exact projection_apply F (overfield F E) (closureMap F E) g (z p)

end
end GL3LLC.LocalRam.Orbit
