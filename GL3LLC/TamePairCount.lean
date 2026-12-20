import GL3LLC.TamePowerCard
import GL3LLC.TamePowerClassification
import GL3LLC.TamePowerFree
import GL3LLC.TameUnitTransport

/-!
# Counting tame field and unit-character pairs

Include every coefficient in the power equation. For a fixed pair,
an isomorphism to a new power presentation is determined by a
residue unit z. This unit determines both the new coefficient and
the transported character. Freeness at the last nontrivial layer
makes the resulting pairs distinct.
-/

open LanglandsFirstMainLemma
open scoped LaurentSeries GL3LLC.CloseFields

namespace GL3LLC.Fourier

open TameUnitTransport PowerField

noncomputable section

variable (k : Type) [Field k] [Finite k] [CharP k 3]
  (n : ℕ) (hn : 0 < n) (hp : ¬ 3 ∣ n) (m : ℕ) (hm : 0 < m) (hc : n.Coprime m)

local notation "B" => k⸨X⸩
local notation "C" => (ResidueField B)ˣ
local notation "L" => PowerField (k := k) n hn

abbrev TamePair := Σ a : C, ExactUnitCharacters (L a) m

namespace TamePair

def setoid : Setoid (TamePair k n hn m) where
  r x y := ∃ e : L x.1 ≃ₐ[B] L y.1, pull e m y.2 = x.2
  iseqv := {
    refl := fun x => ⟨AlgEquiv.refl, pull_refl B _ m _⟩
    symm := by
      rintro x y ⟨e,h⟩
      exact ⟨e.symm, by rw [← h, symm_pull]⟩
    trans := by
      rintro x y z ⟨e,h⟩ ⟨f,h'⟩
      exact ⟨e.trans f, by rw [pull_trans,h',h]⟩ }

abbrev Classes := Quotient (setoid k n hn m)

def cls : TamePair k n hn m → Classes k n hn m := Quotient.mk _


omit [CharP k 3] in
theorem cls_eq (x y : TamePair k n hn m) :
    cls k n hn m x = cls k n hn m y ↔
    ∃ e : L x.1 ≃ₐ[B] L y.1, pull e m y.2 = x.2 :=
  Quotient.eq

def extension (x : TamePair k n hn m) :
    {χ : ContinuousQuasiChar (L x.1) // IsMultiplicativeConductor (L x.1) χ (m+1) ∧
      χ (uniformizer n hn x.1) = 1} :=
  (ExactUnitCharacters.restrictEquiv _ m _ (uniformizer_ord n hn x.1) 1).symm x.2

omit [CharP k 3] in
theorem extension_restrict (x : TamePair k n hn m) :
    ExactUnitCharacters.restrict (L x.1) m (extension k n hn m x).val
      (extension k n hn m x).property.1 = x.2 :=
  (ExactUnitCharacters.restrictEquiv _ m _ (uniformizer_ord n hn x.1) 1).apply_symm_apply _

include hp hm hc

theorem free (x : TamePair k n hn m) (e : L x.1 ≃ₐ[B] L x.1)
    (he : pull e m x.2 = x.2) : e = AlgEquiv.refl := by
  let a := x.1
  let u := uniformizer n hn a
  let ψ := extension k n hn m x
  let z := PowerField.isoEquiv k n hn hp a a e
  have hz : z.val ^ n = 1 := mul_right_cancel (z.property.trans (one_mul a).symm)
  have hs : e (u : L a) = algebraMap B (L a) (teichmuller B z.val : B) * (u : L a) :=
    TamePowerIsomorphisms.equiv_apply B _ _ n hn
      (by rwa [show residueCharacteristic B = 3 from ringChar.eq _ 3]) (degree n hn a)
      (degree n hn a) (residue n hn a) (residue n hn a) u u (parameterUnit k) a a
      (uniformizer_ord n hn a) (uniformizer_pow n hn a) (uniformizer_pow n hn a) e
  have hz1 := TamePowerFree.free B _ (residue n hn a) n u (uniformizer_ord n hn a)
    e z.val hz hs m hm hc ψ.val ψ.property.1 (by
      intro v hv
      rw [← extension_restrict k n hn m x] at he
      exact congrArg (fun t : ExactUnitCharacters (L a) m => t.val ⟨v,hv⟩) he)
  apply TamePowerIsomorphisms.ext_uniformizer B _ _ (residue n hn a) u
    (uniformizer_ord n hn a)
  rw [hs,hz1,Units.val_one,map_one,Subring.coe_one,map_one,one_mul]
  rfl

theorem unique (x y : TamePair k n hn m) (e f : L x.1 ≃ₐ[B] L y.1)
    (he : pull e m y.2 = x.2) (hf : pull f m y.2 = x.2) : e = f := by
  have h := free k n hn hp m hm hc x (e.trans f.symm)
    (by rw [pull_trans,← hf,symm_pull,he,hf])
  ext v
  have hv : f.symm (e v) = v := DFunLike.congr_fun h v
  exact f.symm.injective (hv.trans (f.symm_apply_apply v).symm)

/-- Each possible scaling z specifies the target power equation uniquely. -/
def frames (hp : ¬ 3 ∣ n) (a : C) :
    (Σ b : C, L a ≃ₐ[B] L b) ≃ C :=
  (Equiv.sigmaCongrRight (fun b => PowerField.isoEquiv k n hn hp a b)).trans
    { toFun := fun t => t.2.val
      invFun := fun z => ⟨a / z^n,z,by rw [mul_div_cancel]⟩
      left_inv := by
        rintro ⟨b,z,h⟩
        dsimp only
        have hb : a / z ^ n = b := by rw [← h,mul_div_cancel_left]
        subst b
        rfl
      right_inv := by intro z; rfl }

def transport (x : TamePair k n hn m) (f : Σ b : C, L x.1 ≃ₐ[B] L b) :
    {y // cls k n hn m y = cls k n hn m x} :=
  ⟨⟨f.1,pull f.2.symm m x.2⟩,(cls_eq k n hn m _ _).mpr ⟨f.2.symm,rfl⟩⟩

theorem transport_bijective (x : TamePair k n hn m) :
    Function.Bijective (transport k n hn m x) := by
  constructor
  · rintro ⟨b,e⟩ ⟨d,f⟩ h
    have h' := congrArg Subtype.val h
    change (⟨b,pull e.symm m x.2⟩ : TamePair k n hn m) = ⟨d,pull f.symm m x.2⟩ at h'
    obtain ⟨rfl,he⟩ := Sigma.mk.inj h'
    have hχ : pull e.symm m x.2 = pull f.symm m x.2 := eq_of_heq he
    have ef := unique k n hn hp m hm hc x ⟨b,pull e.symm m x.2⟩ e f
      (pull_symm _ m _) ((congrArg (pull f m) hχ).trans (pull_symm _ m _))
    rw [ef]
  · rintro ⟨y,h⟩
    obtain ⟨e,he⟩ := (cls_eq k n hn m y x).mp h
    refine ⟨⟨y.1,e.symm⟩,Subtype.ext ?_⟩
    change (⟨y.1,pull e.symm.symm m x.2⟩ : TamePair k n hn m) = y
    rw [AlgEquiv.symm_symm,he]

theorem fiber_card (q : Classes k n hn m) :
    Nat.card {x // cls k n hn m x = q} = Nat.card C := by
  obtain ⟨x,rfl⟩ := Quotient.exists_rep q
  exact Nat.card_congr ((Equiv.ofBijective _ (transport_bijective k n hn hp m hm hc x)).symm.trans
    (frames k n hn hp x.1))

theorem card :
    Nat.card (Classes k n hn m) = (residueCard B - 1)^2 * residueCard B ^ (m-1) := by
  classical
  letI := Fintype.ofFinite C
  letI := Fintype.ofFinite (Classes k n hn m)
  apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := C))
  calc
    _ = ∑ q : Classes k n hn m, Nat.card {x // cls k n hn m x = q} := by
      simp only [fiber_card k n hn hp m hm hc, Finset.sum_const, Finset.card_univ,
        smul_eq_mul, Nat.card_eq_fintype_card]
    _ = Nat.card (TamePair k n hn m) := by
      rw [← Nat.card_sigma]
      exact Nat.card_congr (Equiv.sigmaFiberEquiv (cls k n hn m))
    _ = _ := by
      rw [Nat.card_sigma]
      simp only [ExactUnitCharacters.card _ m hm, PowerField.residueCard_eq,
        Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]
      rw [mul_comm]

end TamePair
end
end GL3LLC.Fourier
