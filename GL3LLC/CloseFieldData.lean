import GL3LLC.LocalCorrectionCharacter
import GL3LLC.NormalizedAdditiveExistence

/-!
# Pointed truncated rings for comparison of local fields

We use a chosen pair of matching uniformizers. This specifies the
identification of the two multiplicative groups modulo principal units
and the identification of the additive character windows.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.CloseFields

noncomputable section

variable (F K : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

abbrev Trunc (n : ℕ) :=
  (ringOfIntegers F) ⧸ (IsLocalRing.maximalIdeal (ringOfIntegers F)) ^ n

abbrev reduce (n : ℕ) : ringOfIntegers F →+* Trunc F n :=
  Ideal.Quotient.mk _

theorem reduce_surjective (n : ℕ) : Function.Surjective (reduce F n) :=
  Ideal.Quotient.mk_surjective

theorem reduce_eq_iff (n : ℕ) (u v : ringOfIntegers F) :
    reduce F n u = reduce F n v ↔ (u : F) - v ∈ lattice F (n : ℤ) := by
  rw [reduce, Ideal.Quotient.eq]
  exact LocalCorrectionCharacter.mem_maximalIdeal_pow_iff_mem_lattice F n (u - v)

structure Proximity (n : ℕ) where
  left : ringOfIntegers F
  right : ringOfIntegers K
  ord_left : ord F (left : F) = 1
  ord_right : ord K (right : K) = 1
  iso : Trunc F n ≃+* Trunc K n
  uniformizer : iso (reduce F n left) = reduce K n right

namespace Proximity

variable {F K} {n : ℕ} (C : Proximity F K n)

def leftUnit : Fˣ :=
  Units.mk0 (C.left : F) ((ord_ne_top_iff F).mp (by simp [C.ord_left]))

def rightUnit : Kˣ :=
  Units.mk0 (C.right : K) ((ord_ne_top_iff K).mp (by simp [C.ord_right]))

@[simp] theorem ord_leftUnit : ord F (C.leftUnit : F) = 1 := C.ord_left
@[simp] theorem ord_rightUnit : ord K (C.rightUnit : K) = 1 := C.ord_right

def symm : Proximity K F n where
  left := C.right
  right := C.left
  ord_left := C.ord_right
  ord_right := C.ord_left
  iso := C.iso.symm
  uniformizer := C.iso.symm_apply_eq.mpr C.uniformizer.symm

def Rel (x : Fˣ) (y : Kˣ) : Prop :=
  ∃ (i : ℤ) (u : ringOfIntegers F) (v : ringOfIntegers K),
    IsUnit u ∧ IsUnit v ∧ (x : F) = (C.left : F) ^ i * (u : F) ∧
    (y : K) = (C.right : K) ^ i * (v : K) ∧ C.iso (reduce F n u) = reduce K n v

theorem rel_uniformizer : C.Rel C.leftUnit C.rightUnit :=
  ⟨1, 1, 1, isUnit_one, isUnit_one, by simp [leftUnit], by simp [rightUnit], by simp⟩

theorem rel_symm_iff (x : Fˣ) (y : Kˣ) : C.symm.Rel y x ↔ C.Rel x y := by
  constructor
  · rintro ⟨i,v,u,hv,hu,hy,hx,h⟩
    exact ⟨i,u,v,hu,hv,hx,hy,(C.iso.symm_apply_eq.mp h).symm⟩
  · rintro ⟨i,u,v,hu,hv,hx,hy,h⟩
    exact ⟨i,v,u,hv,hu,hy,hx,C.iso.symm_apply_eq.mpr h.symm⟩

def Compatible (ν : ContinuousQuasiChar F) (η : ContinuousQuasiChar K) : Prop :=
  ∀ x y, C.Rel x y → ν x = η y

/-- For conductor exponent −1, the conductor ideal is the maximal ideal.
The required finite window is therefore p^(1−n) / p. -/
def CompatibleAdd (ψ : LocalAddCharData F) (φ : LocalAddCharData K) : Prop :=
  ∀ (u : ringOfIntegers F) (v : ringOfIntegers K),
    C.iso (reduce F n u) = reduce K n v →
    ψ.character ((C.left : F) ^ (1 - (n : ℤ)) * (u : F)) =
      φ.character ((C.right : K) ^ (1 - (n : ℤ)) * (v : K))

end Proximity
end

end GL3LLC.CloseFields
