import GL3LLC.TameInductionClasses
import GL3LLC.TamePairCount

/-!
# The source count in the equal-characteristic orbit argument

Tame induction gives a bijection between power-field pairs modulo
isomorphism and inertial classes at coprime rank and Swan conductor.
-/

open LanglandsFirstMainLemma
open scoped LaurentSeries GL3LLC.CloseFields

namespace GL3LLC.Fourier.TamePair

open TameUnitTransport PowerField LocalWeil

noncomputable section

variable (k : Type) [Field k] [Finite k] [CharP k 3]
  (n : ℕ) (hn : 0 < n) (hp : ¬ 3 ∣ n) (m : ℕ) (hm : 0 < m) (hc : n.Coprime m)

local notation "B" => k⸨X⸩
local notation "C" => (ResidueField B)ˣ
local notation "L" => PowerField (k := k) n hn


theorem prime_degree (hp : ¬ 3 ∣ n) (a : C) :
    ¬ residueCharacteristic B ∣ Module.finrank B (L a) := by
  rwa [degree,show residueCharacteristic B = 3 from ringChar.eq _ 3]

def level (hp : ¬ 3 ∣ n) (m : ℕ) (hm : 0 < m) (hc : n.Coprime m) (x : TamePair k n hn m) :
    WeilLevel B n m := by
  letI := separable n hn x.1 hp
  let χ := extension k n hn m x
  have h := tame_induction B (L x.1) (residue n hn x.1) (prime_degree k n hn hp x.1)
    χ.val m hm ((canonicalLocalQuasiCharData _ _).isConductor.unique χ.property.1)
    (by rwa [degree])
  exact ⟨induced B (L x.1) χ.val,h.1,h.2.2.1,h.2.1.trans (degree n hn x.1),h.2.2.2.2.2⟩

include hp hm hc

theorem level_eq (x y : TamePair k n hn m) :
    (level k n hn hp m hm hc x).cls = (level k n hn hp m hm hc y).cls ↔
      cls k n hn m x = cls k n hn m y := by
  letI := separable n hn x.1 hp
  letI := separable n hn y.1 hp
  have h := induced_inertia_iff B (L x.1) (L y.1) (prime_degree k n hn hp x.1)
    ((degree n hn x.1).trans (degree n hn y.1).symm) (residue n hn x.1)
    (residue n hn y.1) m hm (by rwa [degree]) _ _
    (extension k n hn m x).property.1 (extension k n hn m y).property.1
  rw [extension_restrict,extension_restrict] at h
  rw [WeilLevel.cls_eq,cls_eq]
  exact h

theorem level_surjective :
    Function.Surjective (fun x => (level k n hn hp m hm hc x).cls) := by
  intro q
  obtain ⟨V,rfl⟩ := Quotient.exists_rep q
  obtain ⟨E,_,_,_,_,_,_,_,_,χ,hd,hr,hχ,⟨i⟩⟩ := inducing_line B n m
    (by rwa [show residueCharacteristic B = 3 from ringChar.eq _ 3]) hm hc V
  obtain ⟨a,⟨e⟩⟩ := PowerField.classification k E n hn hp hd hr
  letI := separable n hn a hp
  let x : TamePair k n hn m := ⟨a,pull e m (ExactUnitCharacters.restrict E m χ hχ)⟩
  have h := (induced_inertia_iff B (L a) E (prime_degree k n hn hp a)
    ((degree n hn a).trans hd.symm) (residue n hn a) hr m hm (by rwa [degree]) _ _
    (extension k n hn m x).property.1 hχ).mpr
      ⟨e,(extension_restrict k n hn m x).symm⟩
  exact ⟨x,(WeilLevel.cls_eq _ V).mpr (h.trans (InertiaIso.of_iso B i.symm))⟩

def inductionEquiv (hp : ¬ 3 ∣ n) (m : ℕ) (hm : 0 < m) (hc : n.Coprime m) :
    Classes k n hn m ≃ WeilLevel.Orbits B n m :=
  Equiv.ofBijective (Quotient.lift (fun x => (level k n hn hp m hm hc x).cls)
    (fun x y h => (level_eq k n hn hp m hm hc x y).mpr (Quotient.sound h))) (by
    constructor
    · intro a b
      obtain ⟨x,rfl⟩ := Quotient.exists_rep a
      obtain ⟨y,rfl⟩ := Quotient.exists_rep b
      exact (level_eq k n hn hp m hm hc x y).mp
    · intro q
      obtain ⟨x,h⟩ := level_surjective k n hn hp m hm hc q
      exact ⟨cls k n hn m x,h⟩)

include hn in
theorem source_count :
    Nat.card (WeilLevel.Orbits B n m) = (residueCard B - 1)^2 * residueCard B ^ (m-1) :=
  (Nat.card_congr (inductionEquiv k n hn hp m hm hc).symm).trans (card k n hn hp m hm hc)

end
end GL3LLC.Fourier.TamePair
