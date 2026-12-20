import GL3LLC.FourierAutomorphicValue
import GL3LLC.FourierSubstitution
import GL3LLC.FourierFamilyLinearizer

/-!
# Regularity of the shifted element and its phase

The coefficient ring is the polynomial ring of the parameter line.
The two possible orders of the shift are distinct. This gives an
invertible Laurent series before specialization. The logarithmic
residue is one polynomial over the whole line, regardless of the
vanishing of the derivative on a particular fiber.
-/

open LanglandsFirstMainLemma
open scoped LaurentSeries Polynomial GL3LLC.CloseFields GL3LLC.Fourier

namespace GL3LLC.Fourier

open WittPolar LaurentEmbedding HahnSeries

noncomputable section

variable {k K : Type} [Field k] [Field K] {n : ℕ}

def specializeUnit (y : k[X] →+* K) : k[X]⸨X⸩ˣ →* K⸨X⸩ˣ :=
  Units.map (WittLift.map y).toMonoidHom

@[simp] theorem specializeUnit_val (y : k[X] →+* K) (X : k[X]⸨X⸩ˣ) :
    (specializeUnit y X : K⸨X⸩) = WittLift.map y (X : k[X]⸨X⸩) := rfl

theorem specializeUnit_order (y : k[X] →+* K) (X : k[X]⸨X⸩ˣ) :
    (specializeUnit y X : K⸨X⸩).order = (X : k[X]⸨X⸩).order := by
  have h := ((isUnit_iff_coeff_order _).mp X.isUnit).map y
  apply le_antisymm (order_le_of_coeff_ne_zero h.ne_zero)
  by_contra! he
  have hu := (specializeUnit y X).ne_zero
  apply hu
  apply coeff_order_eq_zero.mp
  rw [specializeUnit_val] at he
  rw [specializeUnit_val, WittLift.map_coeff, coeff_eq_zero_of_lt_order he, map_zero]

/-- The leading coefficient is a single nonzero constant. -/
theorem leading_constant (X : k[X]⸨X⸩ˣ) :
    ∃ b : kˣ, (X : k[X]⸨X⸩).leadingCoeff = Polynomial.C (b : k) := by
  obtain ⟨b,hb,h⟩ := Polynomial.isUnit_iff.mp ((isUnit_iff_coeff_order _).mp X.isUnit)
  exact ⟨hb.unit, by rw [leadingCoeff_eq,hb.unit_spec,h]⟩

def relativeResidue (T : k[X]⸨X⸩) (X : k[X]⸨X⸩ˣ) : k[X] :=
  ((X : k[X]⸨X⸩) * LaurentSeries.derivative k[X] T * Ring.inverse T).coeff (-1)

theorem relativeResidue_spec (T : k[X]⸨X⸩) (hT : IsUnit T) (X : k[X]⸨X⸩ˣ)
    (y : k[X] →+* K) :
    y (relativeResidue T X) =
      phaseResidue (WittLift.map y T) (specializeUnit y X : K⸨X⸩) := by
  have hi : WittLift.map y (Ring.inverse T) = (WittLift.map y T)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← map_mul, Ring.inverse_mul_cancel _ hT, map_one]
  rw [relativeResidue, ← WittLift.map_coeff, map_mul, map_mul, hi, WittLift.map_derivative,
    phaseResidue, specializeUnit_val, div_eq_mul_inv]
  rfl

variable [CharP k 3] (a : WittPolar.Vector k n) (m e l : ℕ) (c : kˣ)
    (ha : Standard a) (hm : m = weight a) (hpos : 3 < m) (hp : ¬ 3 ∣ m)

include ha hm hpos hp

theorem deformed_orders :
    let T := deformedT a m e l c
    let B := deformedBeta a m e l
    T.order = 3 ∧ IsUnit (T.coeff 3) ∧ IsUnit T ∧
    B.order = -(m : ℤ) ∧ IsUnit B ∧
    B.coeff (-(m : ℤ)) = Polynomial.C ((critical a m).coeff (-(m : ℤ))) := by
  obtain ⟨g,hg⟩ := exists_critical_leading a m ha hm hpos hp
  have ho := order_critical a m ha hm (by omega) hp
  have ht : (deformedT a m e l c).order = 3 := familyT_order _ _ _ _ _ g ho hg
  have hu : IsUnit ((deformedT a m e l c).coeff 3) := by
    rw [deformedT, familyT_coeff_three _ _ _ _ _ g ho hg]
    exact (isUnit_iff_ne_zero.mpr (div_ne_zero (neg_ne_zero.mpr c.ne_zero) g.ne_zero)).map _
  refine ⟨ht,hu,(isUnit_iff_coeff_order _).mpr (by rw [ht]; exact hu),
    familyBeta_order _ _ _ _ g ho hg, deformedBeta_isUnit a m e l ha hm hpos hp,?_⟩
  rw [hg]
  exact familyBeta_coeff_leading _ _ _ _ g hg

variable [Finite k]

/-- A single unit in the relative Laurent ring realizes the shifted
element at every finite point. Its phase is the evaluation of a single
polynomial, even where the section is inseparable. -/
theorem regular_shift (ν : ContinuousQuasiChar k⸨X⸩) (C : k⸨X⸩)
    (hc : CubicWeil.Linearizes k⸨X⸩ (laurentPsi k) (canonicalLocalQuasiCharData _ ν) C) :
    let T := deformedT a m e l c
    let B := deformedBeta a m e l
    ∃ (X : k[X]⸨X⸩ˣ) (b : kˣ) (R : k[X]),
      (X : k[X]⸨X⸩).order = -((max m (3*sw ν) : ℕ) : ℤ) ∧
      (X : k[X]⸨X⸩).leadingCoeff = Polynomial.C (b : k) ∧
      ∀ (L : Type) [Field L] [Finite L] (y : k[X] →+* L)
        (hT : 0 < (WittLift.map y T).order),
        let Xy := (specializeUnit y X : L⸨X⸩)
        Xy = WittLift.map y B + embed (WittLift.map y T) hT (WittLift.map (y.comp Polynomial.C) C) ∧
        y R = phaseResidue (WittLift.map y T) Xy := by
  intro T B
  obtain ⟨hto,htu,ht,hbo,hb,_⟩ := deformed_orders a m e l c ha hm hpos hp
  have hex : ∃ X : k[X]⸨X⸩, IsUnit X ∧ X.order = -((max m (3*sw ν) : ℕ) : ℤ) ∧
      ∀ (L : Type) [Field L] [Finite L] (y : k[X] →+* L)
        (hT : 0 < (WittLift.map y T).order),
        WittLift.map y X = WittLift.map y B +
          embed (WittLift.map y T) hT (WittLift.map (y.comp Polynomial.C) C) := by
    rcases hc.1 with ⟨hd, rfl⟩ | ⟨hd,ho⟩
    · change sw ν = 0 at hd
      exact ⟨B,hb,by simpa [hd] using hbo,fun L _ _ y hT => by simp⟩
    change ord k⸨X⸩ C = ↑(-(sw ν : ℤ)) at ho
    have hC : C ≠ 0 := (ord_ne_top_iff _).mp (by rw [ho]; exact WithTop.coe_ne_top)
    rw [ord_laurent hC, WithTop.coe_eq_coe] at ho
    obtain ⟨G,hG,hgo,hG'⟩ := exists_substitution T hto htu C hC
    have hf : ∀ (L : Type) [Field L] [Finite L] (y : k[X] →+* L)
        (hT : 0 < (WittLift.map y T).order), WittLift.map y (B + G) =
          WittLift.map y B + embed (WittLift.map y T) hT (WittLift.map (y.comp Polynomial.C) C) :=
      fun L _ _ y hT => by rw [map_add,hG' L y hT]
    have hne : m ≠ 3*sw ν := fun ee => hp ⟨_,ee⟩
    change B.order = -(m : ℤ) at hbo
    rcases lt_or_gt_of_ne hne with h | h
    · obtain ⟨hu, hu'⟩ := unit_add_of_order_lt (H := B) hG (by omega)
      rw [add_comm] at hu hu'
      exact ⟨B+G,hu,by omega,hf⟩
    obtain ⟨hu, hu'⟩ := unit_add_of_order_lt (H := G) hb (by change B.order < _; omega)
    change (B+G).order = B.order at hu'
    exact ⟨B+G,hu,by rw [hu',hbo,max_eq_left h.le],hf⟩
  obtain ⟨X,hX,hord,hx⟩ := hex
  obtain ⟨b,hb'⟩ := leading_constant hX.unit
  exact ⟨hX.unit,b,relativeResidue T hX.unit,hord,hb',
    fun L _ _ y hT => ⟨hx L y hT,relativeResidue_spec T ht hX.unit y⟩⟩

end
end GL3LLC.Fourier
