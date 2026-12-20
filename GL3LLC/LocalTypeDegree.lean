import GL3LLC.LocalSkewLevel
import GL3LLC.LocalGJBoxes
import Mathlib.GroupTheory.Index

/-!
# Index of the unramified inducing subgroup

The inducing subgroup at level r is the inverse image of the unramified
torus modulo the power ⌊r/2⌋. Its index is computed in that smaller
quotient. Multiplying by the Heisenberg dimension recovers the degree
for both parities.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.LocalUnram.TypeDegree
noncomputable section

variable (F L : Type) [Field F] [Field L]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]

def inducing (r : ℕ) (D : Skew.Frame (R F (r/2)) (R L (r/2))) :
    Subgroup (GM F r) :=
  D.embed.range.comap (Skew.reduction F r (r/2) (by omega))

theorem reduction_onto (r m : ℕ) (hm : 0 < m) (h : m ≤ r) :
    Function.Surjective (Skew.reduction F r m h) := by
  intro x
  obtain ⟨a,rfl⟩ := GJ.reduce_onto F hm x
  exact ⟨reduce F r a,rfl⟩

private def unitClass {m : ℕ} (hm : 0 < m) (x : (R L m)ˣ) :
    UnitFiltrationQuotient L 0 m (Nat.zero_le _) :=
  unitFiltrationQuotientMk L (Nat.zero_le m)
    ((unitGroupMulEquivRingOfIntegers L).symm (Skew.liftUnit L m hm x))

private theorem unitClass_eq {m : ℕ} (hm : 0 < m) (x : (R L m)ˣ)
    (u : unitFiltration L 0) :
    unitClass L hm x = unitFiltrationQuotientMk L (Nat.zero_le m) u ↔
      x.val = DVR.red L m (unitGroupMulEquivRingOfIntegers L u) := by
  rw [unitClass, unitFiltrationQuotientMk_eq_mk_iff_congruentAtDepth,
    ← Skew.red_unit L m hm x, DVR.red_eq]
  rfl

def unitEquiv {m : ℕ} (hm : 0 < m) :
    (R L m)ˣ ≃ UnitFiltrationQuotient L 0 m (Nat.zero_le _) :=
  Equiv.ofBijective (unitClass L hm) (by
    constructor
    · intro x y h
      have e := (unitClass_eq L hm x
        ((unitGroupMulEquivRingOfIntegers L).symm (Skew.liftUnit L m hm y))).mp h
      rw [MulEquiv.apply_symm_apply, Skew.red_unit] at e
      exact Units.ext e
    · intro y
      obtain ⟨u,rfl⟩ := unitFiltrationQuotientMk_surjective L (Nat.zero_le m) y
      exact ⟨Units.map (DVR.red L m).toMonoidHom (unitGroupMulEquivRingOfIntegers L u),
        (unitClass_eq L hm _ _).mpr rfl⟩)

private theorem powers (q : ℂ) (r : ℕ) (hr : 1 < r) :
    (q^3-1) * ((q^3-q) * (q^3-q^2)) * q^(9*(r/2-1)) * q^(3*((r+1)/2-r/2)) =
      (q-1)*(q^2-1)*q^(3*(r-1)) * ((q^3-1)*q^(3*(r/2-1))) := by
  have he : 9*(r/2-1)+3*((r+1)/2-r/2)+3 = 3*(r/2-1)+3*(r-1) := by omega
  rw [show (q^3-q) * (q^3-q^2) = (q-1)*(q^2-1)*q^3 by ring]
  calc
    _ = (q^3-1)*(q-1)*(q^2-1) * (q^(9*(r/2-1)) * q^(3*((r+1)/2-r/2)) * q^3) := by ac_rfl
    _ = _ := by
      rw [← pow_add, ← pow_add, he, pow_add]
      ac_rfl

variable [Algebra F L] [ValuativeExtension F L] (hres : residueDegree F L = 3)

include hres in
theorem count (r : ℕ) (hr : 1 < r) (D : Skew.Frame (R F (r/2)) (R L (r/2))) :
    ((inducing F L r D).index : ℂ) * (residueCard F : ℂ)^(3*((r+1)/2-r/2)) =
      dimension (residueCard F) r := by
  have hh : 0 < r/2 := by omega
  have hcard : (Nat.card D.embed.range : ℂ) =
      ((residueCard F:ℂ)^3-1) * (residueCard F:ℂ)^(3*(r/2-1)) := by
    rw [← Nat.card_congr (MonoidHom.ofInjective D.embed_injective).toEquiv,
      Nat.card_congr (unitEquiv L hh)]
    exact torus_card F L hh hres
  have hn : (Nat.card D.embed.range : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [inducing, Subgroup.index_comap_of_surjective _ (reduction_onto F r _ hh _)]
  apply mul_right_cancel₀ hn
  rw [mul_right_comm, ← Nat.cast_mul, Subgroup.index_mul_card,
    Nat.card_eq_fintype_card, group_card_complex F hh, hcard, dimension]
  exact powers _ _ hr

end
end GL3LLC.LocalUnram.TypeDegree
