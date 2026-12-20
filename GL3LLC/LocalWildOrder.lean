import GL3LLC.LocalTypeDegree
import GL3LLC.LocalUnramNormalization

/-!
# The determinant on the unramified inducing group

Strip the tame character from the extension. On Teichmüller units its
action is trivial on the central scalars. The degree-three character
formula on the other units determines its determinant on the quotient.
The kernels of reduction of the torus and of the matrix group are
p-groups. We compute their orders and pass from the Teichmüller
subgroup to the entire inducing group.
-/

open LanglandsFirstMainLemma
namespace GL3LLC.LocalUnram.Wild

open CubicInductionConstant
noncomputable section

variable (F L : Type) [Field F] [Field L]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]

private theorem kernel_card {A B : Type} [Group A] [Group B] [Finite B]
    (f : A →* B) (hf : Function.Surjective f) (n : ℕ)
    (hc : Nat.card A = Nat.card B * n) : Nat.card f.ker = n := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := B))
  have h := f.ker.index_mul_card
  rw [Subgroup.index_ker,MonoidHom.range_eq_top.mpr hf,Nat.card_congr
    (Subgroup.topEquiv (G := B)).toEquiv] at h
  exact h.trans hc

variable {r : ℕ}

theorem principal_card (h : 0 < r) :
    Nat.card (Skew.reduction F r 1 h).ker = residueCard F ^ (9*(r-1)) := by
  apply kernel_card _ (TypeDegree.reduction_onto F r 1 (by decide) h)
  rw [group_card F h,group_card F (by decide : 0 < 1)]
  simp

def lift (r : ℕ) : (ResidueField L)ˣ →* (R L r)ˣ :=
  Units.map ((DVR.red L r).toMonoidHom.comp (teichmuller L).toMonoidHom)

def res (h : 0 < r) : (R L r)ˣ →* (ResidueField L)ˣ :=
  Units.map (Skew.residue L r h).toMonoidHom

theorem res_lift (h : 0 < r) (a : (ResidueField L)ˣ) :
    res L h (lift L r a) = a := Units.ext (residueMap_teichmuller L a.val)

theorem unit_card (h : 0 < r) :
    Nat.card (res L h).ker = residueCard L ^ (r-1) := by
  letI := residueFieldFintype L
  apply kernel_card _ (fun a => ⟨lift L r a,res_lift L h a⟩)
  rw [Nat.card_congr (TypeDegree.unitEquiv L h),unitFiltrationQuotient_card_zero L h,
    Nat.card_units,Nat.card_eq_fintype_card]
  rfl

private theorem in_kernel {A B : Type} [Group A] [Group B] [Finite A]
    (f : A →* B) (x : A) (h : f x = 1) : x ^ Nat.card f.ker = 1 :=
  congrArg (fun a : f.ker => a.val) (show (⟨x,h⟩ : f.ker) ^ Nat.card f.ker = 1 from pow_card_eq_one')

variable (D : Skew.Frame (R F r) (R L r))
abbrev J := Skew.level F L r (r/2) (Nat.div_le_self _ _) D

def embed : (R L r)ˣ →* J F L D :=
  D.embed.codRestrict _ (Skew.embed_mem F L r (r/2) _ D)

def tame : (ResidueField L)ˣ →* J F L D := (embed F L D).comp (lift L r)

variable [Algebra F L] [ValuativeExtension F L]

set_option maxHeartbeats 720000

/-- Restriction data on Teichmüller units for the wild extension.
At even level the defining wild character is trivial there.
At odd level the regular value is the sign of AOPS10, Lemma 5.6
with the tame character removed. -/
structure Extension (F L : Type) [Field F] [Field L]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra F L] [ValuativeExtension F L] (r : ℕ) where
  frame : Skew.Frame (R F r) (R L r)
  κ : FDRep ℂ (J F L frame)
  trivial : ∀ a : (ResidueField L)ˣ, a ∈ (tameScalars F L).range → κ.ρ (tame F L frame a) = 1
  regular : ∀ a : (ResidueField L)ˣ, a ∉ (tameScalars F L).range → κ.character (tame F L frame a) = 1

variable (E : Extension F L r)

def quotient : FDRep ℂ (Gamma F L) :=
  FDRep.of (QuotientGroup.lift (tameScalars F L).range
    (E.κ.ρ.comp (tame F L E.frame)) (fun a ha => E.trivial a ha))

theorem tame_det (hres : residueDegree F L = 3) (a : (ResidueField L)ˣ) :
    determinantCharacter E.κ (tame F L E.frame a) = 1 := by
  let q := QuotientGroup.mk' (tameScalars F L).range
  have hv (x : Gamma F L) (hx : x ≠ 1) : (quotient F L E).character x = 1 := by
    obtain ⟨b,rfl⟩ := QuotientGroup.mk'_surjective (tameScalars F L).range x
    exact E.regular b (fun hb => hx ((QuotientGroup.eq_one_iff b).mpr hb))
  change determinantCharacter (quotient F L E) (q a) = 1
  rw [wild_determinant F L hres _ hv,MonoidHom.one_apply]

/-- The full p-power determinant condition of BH05I §2.3. The scalar
uniformizer acts trivially in the wild extension. -/
def Normalized : Prop :=
  ∃ n : ℕ, (determinantCharacter E.κ) ^ (residueCharacteristic F ^ n) = 1

theorem normalized (hres : residueDegree F L = 3) (hr : 1 < r) :
    Normalized F L E := by
  have h : 0 < r := by omega
  letI := residueFieldFintype F
  letI := residueFieldFintype L
  have hc : residueCard L = residueCard F ^ 3 := by
    have h' : Nat.card (ResidueField L) = Nat.card (ResidueField F) ^ residueDegree F L := by
      rw [residueDegree_eq_finrank_residueField]
      exact Module.natCard_eq_pow_finrank
    rw [hres] at h'
    rwa [residueCard,residueCard,← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card]
  obtain ⟨n,_,hn⟩ := FiniteField.card (ResidueField F) (ringChar (ResidueField F))
  change residueCard F = residueCharacteristic F ^ (n:ℕ) at hn
  letI : Finite (R L r)ˣ := Finite.of_equiv _ (TypeDegree.unitEquiv L h).symm
  let d := determinantCharacter E.κ
  let a := residueCard L ^ (r-1)
  let b := residueCard F ^ (9*(r-1))
  have hp (t : (R L r)ˣ) : d (embed F L E.frame t) ^ a = 1 := by
    let z := res L h t
    let y := t / lift L r z
    have hy : y ^ a = 1 := by
      rw [show a = Nat.card (res L h).ker from (unit_card L h).symm]
      apply in_kernel
      dsimp only [y,z]
      rw [map_div,res_lift,div_eq_mul_inv,mul_inv_cancel]
    have hd := congrArg (d.comp (embed F L E.frame)) hy
    rw [map_pow,map_one,MonoidHom.comp_apply,show y = t / lift L r z from rfl,
      map_div,map_div,show d (embed F L E.frame (lift L r z)) = 1 from
        tame_det F L E hres z,div_one] at hd
    exact hd
  have hm (u : J F L E.frame) (hu : Skew.reduction F r 1 h u.val = 1) : d u ^ b = 1 := by
    have he : u ^ b = 1 := by
      apply Subtype.ext
      change u.val ^ b = 1
      rw [show b = Nat.card (Skew.reduction F r 1 h).ker from (principal_card F h).symm]
      exact in_kernel _ _ hu
    rw [← map_pow,he,map_one]
  refine ⟨(n:ℕ) * (3*(r-1) + 9*(r-1)),?_⟩
  have hab : residueCharacteristic F ^ ((n:ℕ) * (3*(r-1) + 9*(r-1))) = a*b := by
    dsimp only [a,b]
    rw [pow_mul,← hn,pow_add,hc,pow_mul]
  rw [hab]
  apply MonoidHom.ext
  intro x
  obtain ⟨t,ht⟩ := (Skew.level_iff F L r (r/2) _ E.frame x.val).mp x.property
  have ht' := Skew.reduction_le F r (r/2) _ (show 1 ≤ r/2 by omega) ht
  let v := embed F L E.frame t
  have hu : d (v⁻¹ * x) ^ b = 1 := hm _ (by
    change Skew.reduction F r 1 h ((E.frame.embed t)⁻¹ * x.val) = 1
    rw [map_mul,map_inv,ht',inv_mul_cancel])
  change d x ^ (a*b) = 1
  rw [show x = v * (v⁻¹*x) from (mul_inv_cancel_left _ _).symm,map_mul,mul_pow,
    pow_mul,show d v ^ a = 1 from hp t,one_pow,one_mul,Nat.mul_comm,pow_mul,hu,one_pow]

end
end GL3LLC.LocalUnram.Wild
