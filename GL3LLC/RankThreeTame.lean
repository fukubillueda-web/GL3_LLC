import GL3LLC.RankThreeMatching

/-!
# The essentially tame classes in rank three

Use the numerical criterion on the number of unramified self-twists.
In residue characteristic three it selects the classes with three
self-twists. In all other residue characteristics it selects every class.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.RankThree

open LocalWeil Section17ClassicalSimpleTypes

variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- The quotient of the rank by the number of unramified self-twists
is prime to the residue characteristic. -/
def EssentiallyTame (n : ℕ) : Prop := n ∣ 3 ∧ ¬ residueCharacteristic F ∣ 3 / n

abbrev TameAuto := {a : AutoClass F // EssentiallyTame F a.number}

abbrev TameWeil := {r : WeilClass F // EssentiallyTame F r.number}

theorem essentiallyTame_three : EssentiallyTame F 3 := by
  refine ⟨dvd_refl _, ?_⟩
  rw [show 3 / 3 = (1 : ℕ) by decide]
  exact fun h => (residueCharacteristic_prime F).ne_one (Nat.eq_one_of_dvd_one h)

theorem essentiallyTame_iff [CharP (ResidueField F) 3] (n : ℕ) :
    EssentiallyTame F n ↔ n = 3 := by
  constructor
  · rintro ⟨hd, hp⟩
    apply ((Nat.dvd_prime Nat.prime_three).mp hd).resolve_left
    intro he
    exact hp (by rw [he, Nat.div_one, show residueCharacteristic F = 3 from ringChar.eq _ 3])
  · rintro rfl
    exact essentiallyTame_three F

private theorem tame_of_dvd {n : ℕ} (hn : n ∣ 3) (hp : residueCharacteristic F ≠ 3) :
    EssentiallyTame F n := by
  refine ⟨hn, fun h => ?_⟩
  have hd := h.trans (Nat.div_dvd_of_dvd hn)
  exact hp (((Nat.dvd_prime Nat.prime_three).mp hd).resolve_left
    (residueCharacteristic_prime F).ne_one)

variable {F}

theorem AutoClass.number_dvd_three (a : AutoClass F) (ψ : LocalAddCharData F)
    (hψ : ψ.conductor = -1) : a.number ∣ 3 := by
  obtain ⟨A, rfl⟩ := Auto.cls_surjective a
  obtain ⟨D⟩ := exists_simple_type_data F A.rep A.superc ψ.character (hψ ▸ ψ.isConductor)
  rw [Auto.number_cls]
  exact ⟨ramificationIndex F D.E, D.selftwist_formula.symm⟩

theorem WeilClass.number_dvd_three (r : WeilClass F) : r.number ∣ 3 := by
  obtain ⟨R, rfl⟩ := Weil.cls_surjective r
  exact unramifiedTwists_dvd_three F R.rep R.dim

theorem AutoClass.tame (a : AutoClass F) (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1)
    (hp : residueCharacteristic F ≠ 3) : EssentiallyTame F a.number :=
  tame_of_dvd F (a.number_dvd_three ψ hψ) hp

theorem WeilClass.tame (r : WeilClass F) (hp : residueCharacteristic F ≠ 3) :
    EssentiallyTame F r.number :=
  tame_of_dvd F r.number_dvd_three hp

variable (F)

def tameAutoEquiv [CharP (ResidueField F) 3] :
    TameAuto F ≃ {a : AutoClass F // a.number = 3} :=
  Equiv.subtypeEquivRight (fun a => essentiallyTame_iff F a.number)

def tameWeilEquiv [CharP (ResidueField F) 3] :
    TameWeil F ≃ {r : WeilClass F // r.number = 3} :=
  Equiv.subtypeEquivRight (fun r => essentiallyTame_iff F r.number)

def allAutoEquiv (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1)
    (hp : residueCharacteristic F ≠ 3) : TameAuto F ≃ AutoClass F :=
  Equiv.subtypeUnivEquiv (fun a => a.tame ψ hψ hp)

def allWeilEquiv (hp : residueCharacteristic F ≠ 3) : TameWeil F ≃ WeilClass F :=
  Equiv.subtypeUnivEquiv (fun r => r.tame hp)

@[simp] theorem tameAutoEquiv_val [CharP (ResidueField F) 3] (a : TameAuto F) :
    (tameAutoEquiv F a).val = a.val := rfl

@[simp] theorem tameWeilEquiv_val [CharP (ResidueField F) 3] (r : TameWeil F) :
    (tameWeilEquiv F r).val = r.val := rfl

@[simp] theorem allAutoEquiv_apply (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1)
    (hp : residueCharacteristic F ≠ 3) (a : TameAuto F) :
    allAutoEquiv F ψ hψ hp a = a.val := rfl

@[simp] theorem allWeilEquiv_apply (hp : residueCharacteristic F ≠ 3) (r : TameWeil F) :
    allWeilEquiv F hp r = r.val := rfl

end GL3LLC.RankThree
