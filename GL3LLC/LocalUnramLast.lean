import GL3LLC.LocalUnramDVR
import GL3LLC.LocalUnramPhases

/-!
# The last residue layer of a truncated local ring

Multiplication by the penultimate power of a uniformizer embeds the
residue field additively in the quotient. The resulting additive
character of the residue field is nontrivial by the exact conductor.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.LocalUnram.Top

open DVR
noncomputable section

variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] (M : ℕ) (hm : 1 < M)
  (π : Fˣ) (hπ : ord F (π:F) = 1)
  (ψ : LocalAddCharData F) (hψ : ψ.conductor = 0)

def residue : R F M →+* ResidueField F :=
  Ideal.Quotient.factor (Ideal.pow_le_self (Nat.ne_of_gt (lt_trans Nat.zero_lt_one hm)))

@[simp] theorem residue_red (x : ringOfIntegers F) :
    residue F M hm (red F M x) = residueMap F x := rfl

def uniformizer : ringOfIntegers F :=
  ⟨π,by rw [← mem_lattice_zero_iff,mem_lattice,hπ]; simp⟩

def scale := uniformizer F π hπ ^ (M-1)

include hm in
theorem scale_mem : (scale F M π hπ:F) ∈ lattice F ((M:ℤ)-1) := by
  change (π:F)^(M-1) ∈ _
  rw [mem_lattice, ord_pow,hπ]
  rw [show (M:ℤ)-1 = ((M-1:ℕ):ℤ) by omega]
  simp

include hm in
theorem independent (x y : ringOfIntegers F) (h : residueMap F x = residueMap F y) :
    red F M (scale F M π hπ * x) = red F M (scale F M π hπ * y) := by
  have hx : ((x-y:ringOfIntegers F):F) ∈ lattice F 1 :=
    (residueMap_eq_zero_iff F _).mp (by rw [map_sub,h,sub_self])
  rw [← sub_eq_zero, ← map_sub, ← mul_sub, ← map_zero (red F M), red_eq]
  have h' := mul_mem_lattice F (scale_mem F M hm π hπ) hx
  simpa using h'

def put (x : ResidueField F) : R F M :=
  red F M (scale F M π hπ * teichmuller F x)

include hm in
theorem put_red (x : ringOfIntegers F) :
    put F M π hπ (residueMap F x) = red F M (scale F M π hπ * x) :=
  independent F M hm π hπ _ _ (residueMap_teichmuller F _)

def insert : ResidueField F →+ R F M where
  toFun := put F M π hπ
  map_zero' := by simp [put]
  map_add' := by
    intro x y
    obtain ⟨a,rfl⟩ := residueMap_surjective F x
    obtain ⟨b,rfl⟩ := residueMap_surjective F y
    rw [← map_add,put_red F M hm,put_red F M hm,put_red F M hm,mul_add,map_add]

theorem mul_insert (x : R F M) (y : ResidueField F) :
    x * insert F M hm π hπ y = insert F M hm π hπ (residue F M hm x * y) := by
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨b,rfl⟩ := residueMap_surjective F y
  change red F M a * put F M π hπ (residueMap F b) = put F M π hπ (residueMap F a * residueMap F b)
  rw [← map_mul,put_red F M hm,put_red F M hm,← map_mul]
  congr 1
  ring

theorem residue_insert (y : ResidueField F) :
    residue F M hm (insert F M hm π hπ y) = 0 := by
  change residue F M hm (red F M (scale F M π hπ * teichmuller F y)) = 0
  have hs : residueMap F (scale F M π hπ) = 0 :=
    (residueMap_eq_zero_iff F _).mpr
      (lattice_antitone F (by omega) (scale_mem F M hm π hπ))
  rw [residue_red,map_mul,hs,zero_mul]

def additive (x : R F M) : ℂˣ :=
  ψ.character ((lift F M x:F) / (π:F)^M)

include hπ hψ in
theorem additive_red (x : ringOfIntegers F) :
    additive F M π ψ (red F M x) = ψ.character ((x:F) / (π:F)^M) := by
  let a := lift F M (red F M x)
  have hd : (a:F) - x ∈ lattice F (M:ℤ) := (red_eq F M _ _).mp (red_lift F M _)
  have hpow : ord F ((π:F)^M) = ((M:ℤ):WithTop ℤ) := by rw [ord_pow,hπ]; simp
  have h : ψ.character (((a:F) - x) / (π:F)^M) = 1 := by
    apply (ψ.trivialOnLattice_iff 0).mpr (by omega)
    rw [div_mem_lattice_iff F _ _ _ _ hpow]
    simpa using hd
  change ψ.character.toAddChar _ = _ at h
  rw [sub_div,ψ.character.toAddChar.map_sub_eq_div] at h
  exact div_eq_one.mp h

include hπ hψ in
theorem additive_add (x y : R F M) :
    additive F M π ψ (x+y) = additive F M π ψ x * additive F M π ψ y := by
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective y
  change additive F M π ψ (red F M a + red F M b) = _
  rw [← map_add,additive_red F M π hπ ψ hψ]
  change ψ.character.toAddChar (((a:F) + b) / (π:F)^M) =
    additive F M π ψ (red F M a) * additive F M π ψ (red F M b)
  rw [add_div,ψ.character.toAddChar.map_add_eq_mul,
    additive_red F M π hπ ψ hψ,additive_red F M π hπ ψ hψ]
  rfl

def character (x : ResidueField F) : ℂˣ :=
  additive F M π ψ (insert F M hm π hπ x)

include hψ in
theorem character_add (x y : ResidueField F) :
    character F M hm π hπ ψ (x+y) = character F M hm π hπ ψ x * character F M hm π hπ ψ y := by
  rw [character,map_add,additive_add F M π hπ ψ hψ]
  rfl

include hψ in
theorem character_red (x : ringOfIntegers F) :
    character F M hm π hπ ψ (residueMap F x) = ψ.character ((x:F) / (π:F)) := by
  change additive F M π ψ (put F M π hπ (residueMap F x)) = _
  rw [put_red F M hm,additive_red F M π hπ ψ hψ]
  change ψ.character ((π:F)^(M-1) * (x:F) / (π:F)^M) = _
  conv_lhs => rw [show M = M-1+1 by omega, Nat.add_sub_cancel,pow_succ]
  rw [mul_div_mul_left _ _ (pow_ne_zero _ π.ne_zero)]

include hψ in
theorem nontrivial : ∃ y, character F M hm π hπ ψ y ≠ 1 := by
  by_contra! h
  have he := (ψ.trivialOnLattice_iff (-1)).mp (by
    intro x hx
    have hx' : x*(π:F) ∈ lattice F 0 := by
      have hp : (π:F) ∈ lattice F 1 := by rw [mem_lattice,hπ]; simp
      simpa using mul_mem_lattice F hx hp
    let a : ringOfIntegers F := ⟨_,(mem_lattice_zero_iff F).mp hx'⟩
    have h' := h (residueMap F a)
    rw [character_red F M hm π hπ ψ hψ] at h'
    change ψ.character (x * (π:F) / (π:F)) = 1 at h'
    rwa [mul_div_cancel_right₀ _ π.ne_zero] at h')
  omega

end
end GL3LLC.LocalUnram.Top

