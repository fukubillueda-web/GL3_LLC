import GL3LLC.TamePowerFields
import GL3LLC.TamePowerIsomorphisms

/-!
# Counting tame Laurent power fields and their automorphisms

The power map on the cyclic residue-unit group controls both counts.
Its cokernel parametrizes the fields, and its kernel parametrizes each
automorphism group.
-/

open LanglandsFirstMainLemma
open scoped LaurentSeries GL3LLC.CloseFields

namespace GL3LLC.Fourier

noncomputable section

variable (k : Type) [Field k] [Finite k] (n : ℕ) (hn : 0 < n)

local notation "F" => k⸨X⸩
local notation "G" => (ResidueField k⸨X⸩)ˣ

/-- Isomorphism of the power fields over the fixed Laurent base. -/
def fieldSetoid : Setoid G where
  r a b := Nonempty (PowerField n hn a ≃ₐ[F] PowerField n hn b)
  iseqv := {
    refl := fun _ => ⟨AlgEquiv.refl⟩
    symm := fun h => h.map AlgEquiv.symm
    trans := fun h h' => h.map2 AlgEquiv.trans h' }

variable [CharP k 3] (hp : ¬ 3 ∣ n)

omit [CharP k 3] in
private theorem residue_units_card : Nat.card G = residueCard F - 1 := by
  letI := residueFieldFintype F
  rw [Nat.card_units, Nat.card_eq_fintype_card]
  rfl

namespace PowerField

def isoEquiv (a b : G) :
    (PowerField n hn a ≃ₐ[F] PowerField n hn b) ≃ {z : G // z^n * b = a} :=
  TamePowerIsomorphisms.equiv F _ _ n hn
    (by rw [show residueCharacteristic F = 3 from ringChar.eq _ 3]; exact hp)
    (degree n hn a) (degree n hn b) (residue n hn a) (residue n hn b)
    (uniformizer n hn a) (uniformizer n hn b) (parameterUnit k) a b
    (uniformizer_ord n hn a) (uniformizer_pow n hn a) (uniformizer_pow n hn b)

def autEquiv (a : G) :
    (PowerField n hn a ≃ₐ[F] PowerField n hn a) ≃ (powMonoidHom n : G →* G).ker := by
  refine (isoEquiv k n hn hp a a).trans (Equiv.subtypeEquivRight ?_)
  intro z
  rw [MonoidHom.mem_ker, powMonoidHom_apply]
  exact mul_eq_right

include hp in
theorem aut_card (a : G) :
    Nat.card (PowerField n hn a ≃ₐ[F] PowerField n hn a) = Nat.gcd n (residueCard F - 1) := by
  rw [Nat.card_congr (autEquiv k n hn hp a), IsCyclic.card_powMonoidHom_ker,
    residue_units_card, Nat.gcd_comm]

end PowerField

/-- The quotient of power-field parameters by isomorphism is the quotient
of the residue-unit group by its n-th powers. -/
def fieldClassEquiv :
    Quotient (fieldSetoid k n hn) ≃ G ⧸ (powMonoidHom n : G →* G).range := by
  apply Quotient.congrRight
  intro a b
  conv_rhs => rw [← Quotient.eq]
  rw [QuotientGroup.eq_iff_div_mem, MonoidHom.mem_range]
  change Nonempty (PowerField n hn a ≃ₐ[F] PowerField n hn b) ↔ ∃ z : G, z ^ n = a / b
  let e := PowerField.isoEquiv k n hn hp a b
  exact ⟨fun ⟨i⟩ => ⟨(e i).val, eq_div_iff_mul_eq'.mpr (e i).property⟩,
    fun ⟨z,hz⟩ => ⟨e.symm ⟨z,eq_div_iff_mul_eq'.mp hz⟩⟩⟩

@[simp] theorem fieldClassEquiv_mk (a : G) :
    fieldClassEquiv k n hn hp (Quotient.mk _ a) = (a : G ⧸ (powMonoidHom n : G →* G).range) :=
  rfl

include hp in
theorem fieldClass_card :
    Nat.card (Quotient (fieldSetoid k n hn)) = Nat.gcd n (residueCard F - 1) := by
  rw [Nat.card_congr (fieldClassEquiv k n hn hp), ← Subgroup.index_eq_card,
    IsCyclic.index_powMonoidHom_range, residue_units_card, Nat.gcd_comm]

end
end GL3LLC.Fourier
