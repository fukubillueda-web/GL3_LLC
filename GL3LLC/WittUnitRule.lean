import GL3LLC.FourierGamma
import GL3LLC.WittCriticalEstimate

/-!
# The field-unit condition in a cubic Laurent embedding

The residue form of the trace phase on the half-depth subgroup is
linear even at the even boundary. The key extra order comes from the
vanishing of the derivative of the leading cubic monomial.
-/

open LanglandsFirstMainLemma
open scoped LaurentSeries GL3LLC.CloseFields GL3LLC.Fourier

namespace GL3LLC.WittPolar

open Fourier HahnSeries

noncomputable section

variable {k : Type} [Field k] [Finite k] [CharP k 3] {n m : ℕ}
  {t β : k⸨X⸩} {ξ : ContinuousQuasiChar k⸨X⸩}

def traceWeight (t β : k⸨X⸩) :=
  single 1 1 * (β * LaurentSeries.derivative k t / t)

def UnitRule (m : ℕ) (t β : k⸨X⸩) (ξ : ContinuousQuasiChar k⸨X⸩) : Prop :=
  ∀ u ∈ unitFiltration k⸨X⸩ ((m+1)/2),
    ξ u = (laurentPsi k).character (traceWeight t β * ((u:k⸨X⸩)-1))

theorem derivative_three (ht : ord k⸨X⸩ t = 3) :
    LaurentSeries.derivative k t ∈ lattice k⸨X⸩ 3 := by
  have h : t ∈ lattice k⸨X⸩ 3 := by rw [mem_lattice,ht];norm_num
  apply (laurent_mem_lattice_iff _ _ _).mpr
  intro j hj
  rw [LaurentSupport.derivative_coeff]
  by_cases he : j = 2
  · subst j
    norm_num
    exact Or.inl (by simpa using CharP.cast_eq_zero k 3)
  rw [coeff_zero_of_mem_lattice k h (show j+1 < 3 by omega),mul_zero]

theorem traceWeight_mem (ht : ord k⸨X⸩ t = 3) (hb : ord k⸨X⸩ β = ↑(-(m:ℤ))) :
    traceWeight t β ∈ lattice k⸨X⸩ (1+ -(m:ℤ)) := by
  have hh : β * LaurentSeries.derivative k t / t ∈ lattice k⸨X⸩ (-(m:ℤ)) := by
    rw [div_mem_lattice_iff _ _ _ 3 _ (by simpa using ht),add_comm]
    exact mul_mem_lattice _ ((mem_lattice _).mpr hb.ge) (derivative_three ht)
  exact mul_mem_lattice _ (laurent_single_mem k 1 1) hh

private theorem quadratic_trivial (ht : ord k⸨X⸩ t = 3) (hb : ord k⸨X⸩ β = ↑(-(m:ℤ)))
    {x : k⸨X⸩} (hx : x ∈ lattice k⸨X⸩ (↑((m+1)/2 : ℕ))) :
    (laurentPsi k).character (traceWeight t β * (x^2/2)) = 1 := by
  have h2 : ord k⸨X⸩ (2 : k⸨X⸩) = 0 := by
    have h : residueCharacteristic k⸨X⸩ = 3 := ringChar.eq _ 3
    simpa using ord_natCast_eq_zero_of_lt_residueCharacteristic k⸨X⸩
      (show 0 < 2 by decide) (by omega)
  have hx2 : x^2/2 ∈ lattice k⸨X⸩ (↑((m+1)/2 : ℕ) + ↑((m+1)/2 : ℕ)) := by
    rw [div_mem_lattice_iff _ _ _ 0 _ h2,zero_add,pow_two]
    exact mul_mem_lattice _ hx hx
  exact ((laurentPsi k).trivialOnLattice_iff _).mpr (by rw [laurentPsi_conductor]; omega)
    _ (mul_mem_lattice _ (traceWeight_mem ht hb) hx2)

theorem UnitRule.trivial (h : UnitRule m t β ξ) (hm : 0 < m) (ht : ord k⸨X⸩ t = 3)
    (hb : ord k⸨X⸩ β = ↑(-(m:ℤ))) :
    QuasiCharTrivialOnUnitFiltration k⸨X⸩ ξ m := by
  intro u hu
  have hx := StationaryQuadraticConductor.unit_displacement_mem k⸨X⸩ hm hu
  rw [h u (unitFiltration_antitone _ (by omega) hu)]
  exact ((laurentPsi k).trivialOnLattice_iff _).mpr (by rw [laurentPsi_conductor]; omega)
    _ (mul_mem_lattice _ (traceWeight_mem ht hb) hx)

theorem UnitRule.exponential (h : UnitRule m t β ξ) (hm : 0 < m) (ht : ord k⸨X⸩ t = 3)
    (hb : ord k⸨X⸩ β = ↑(-(m:ℤ))) (x : k⸨X⸩) (hx : x ∈ lattice k⸨X⸩ (↑((m+1)/2 : ℕ)))
    (u : k⸨X⸩ˣ) (hu : (u:k⸨X⸩) = 1+x+x^2/2) :
    ξ u = (laurentPsi k).character (traceWeight t β * x) := by
  obtain ⟨v,hv⟩ := exp2_unit (show 0 < (m+1)/2 by omega) hx
  have huv : u = v.val := Units.ext (hu.trans hv.symm)
  rw [h u (huv ▸ v.property), hu, add_assoc, add_sub_cancel_left,
    mul_add,ContinuousAddChar.map_add_eq_mul,quadratic_trivial ht hb hx,mul_one]

theorem Represents.unitRule {a : Vector k n} (hr : Represents a ξ) (hf : Fil m a)
    (hm : 0 < m) (ht : ord k⸨X⸩ t = 3) (hb : ord k⸨X⸩ β = ↑(-(m:ℤ)))
    (hd : D a = -β * LaurentSeries.derivative k t / t) : UnitRule m t β ξ := by
  intro u hu
  have hx := StationaryQuadraticConductor.unit_displacement_mem k⸨X⸩
    (show 0 < (m+1)/2 by omega) hu
  rw [tame_unit_log a m hf hf.exp_evaluation ξ hr _ (by omega) _ hx u
    (add_sub_cancel 1 (u:k⸨X⸩)).symm]
  have he : -(single 1 1 * D a) = traceWeight t β := by
    rw [hd,neg_mul,neg_div,mul_neg,neg_neg]
    rfl
  rw [← neg_mul,he,mul_sub]
  have heq (y z : k⸨X⸩) (hz : (laurentPsi k).character z = 1) :
      (laurentPsi k).character (y-z) = (laurentPsi k).character y := by
    rw [← mul_one ((laurentPsi k).character (y-z)),← hz,
      ← ContinuousAddChar.map_add_eq_mul,sub_add_cancel]
  exact heq _ _ (quadratic_trivial ht hb hx)

end
end GL3LLC.WittPolar
