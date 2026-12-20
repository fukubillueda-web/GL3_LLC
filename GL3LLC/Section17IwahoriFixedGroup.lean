import GL3LLC.Section17IwahoriPowers
import GL3LLC.Section17IwahoriFixedVector

/-!
# Fixed vectors for the actual standard Iwahori filtration

This identifies the scaled matrices in the determinant cancellation with
every element of the concrete group `U^(3a)`. The witnesses are actual
general linear group elements, so no filtration-identification hypothesis
is required by the resulting fixed-vector theorem.
-/

open LanglandsFirstMainLemma
open GL3LLC.Section17IwahoriTrace
open GL3LLC.Section17IwahoriPowers
open GL3LLC.Section17IwahoriFixedVector

namespace GL3LLC.Section17IwahoriFixedGroup

variable (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Fixed by every actual `g` for which `g-1` is in the standard layer `j`. -/
def IsFixedByIwahoriPower
    (rho : Representation ℂ (Matrix.GeneralLinearGroup (Fin 3) F) V)
    (j : ℤ) (v : V) : Prop :=
  ∀ g : Matrix.GeneralLinearGroup (Fin 3) F,
    InIwahoriPower F j ((g : Matrix (Fin 3) (Fin 3) F) - 1) → rho g v = v

/-- The matrix-chart condition already proved in the lowering calculation
is precisely fixedness under the entire standard group `U^(3a)`. -/
theorem fixed_iff_scaled
    (rho : Representation ℂ (Matrix.GeneralLinearGroup (Fin 3) F) V)
    (a : ℕ) (ha : 0 < a) (pi : F) (hpi : ord F pi = 1) (v : V) :
    IsFixedByIwahoriPower F rho (3 * (a : ℤ)) v ↔
      ∀ (Y : Matrix (Fin 3) (Fin 3) F) (hY : IsIntegralIwahori F Y),
        rho (iwahoriElement F ha pi hpi Y hY) v = v := by
  constructor
  · intro hv Y hY
    apply hv
    have hmem := (three_mul_iff_uniformizer_pow_smul F a pi hpi (pi ^ a • Y)).2
      ⟨Y, hY, rfl⟩
    simpa only [iwahoriElement, coe_oneAddGL, add_sub_cancel_left] using hmem
  · intro hv g hg
    obtain ⟨Y, hY, heq⟩ :=
      (three_mul_iff_uniformizer_pow_smul F a pi hpi _).1 hg
    have hgY : g = iwahoriElement F ha pi hpi Y hY := by
      apply Units.ext
      rw [iwahoriElement, coe_oneAddGL, ← heq]
      abel
    rw [hgY]
    exact hv Y hY

/-- A genuine lowering character with a nonzero `U^(3a)`-fixed vector in
the actual inverse determinant twist. -/
theorem exists_inverse_twist_iwahori_fixed_vector
    (a : ℕ) (ha : 0 < a)
    (psi : ContinuousAddChar F) (hpsi : IsAdditiveConductor F psi (-1))
    (b : F) (hb : ord F b = ((-(a : ℤ)) : WithTop ℤ))
    (pi : F) (hpi : ord F pi = 1)
    (beta : Matrix (Fin 3) (Fin 3) F)
    (hbeta : IsIwahoriRadical F (pi ^ a • (beta - b • 1)))
    (rho : Representation ℂ (Matrix.GeneralLinearGroup (Fin 3) F) V)
    (v : V) (hv : v ≠ 0)
    (heigen : ∀ (Y : Matrix (Fin 3) (Fin 3) F) (hY : IsIntegralIwahori F Y),
      rho (iwahoriElement F ha pi hpi Y hY) v =
        (psi (Matrix.trace (beta * (pi ^ a • Y))) : ℂ) • v) :
    ∃ chi : ContinuousQuasiChar F,
      IsMultiplicativeConductor F chi (a + 1) ∧
      ∃ w : V, w ≠ 0 ∧
        IsFixedByIwahoriPower F (inverseDeterminantTwist rho chi) (3 * (a : ℤ)) w := by
  obtain ⟨chi, hcond, w, hw, hfixed⟩ :=
    exists_inverse_twist_fixed_vector F a ha psi hpsi b hb pi hpi beta hbeta rho v hv heigen
  exact ⟨chi, hcond, w, hw, (fixed_iff_scaled F _ a ha pi hpi w).2 hfixed⟩

end GL3LLC.Section17IwahoriFixedGroup

#print axioms GL3LLC.Section17IwahoriFixedGroup.fixed_iff_scaled
#print axioms GL3LLC.Section17IwahoriFixedGroup.exists_inverse_twist_iwahori_fixed_vector
