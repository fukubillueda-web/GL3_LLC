import GL3LLC.Section17ClassicalSimpleTypes

/-!
# The ramification deduction from the actual unramified self-twist number

The simple-type input gives numerical formulas, not total ramification.
Here rank three and the exclusion of three unramified self-twists force
ramification index three, degree three, residue degree one, positive level,
and equality of the stratum level with the actual Swan conductor.
-/

open LanglandsFirstMainLemma
open GL3LLC.Section17ClassicalDepth
open GL3LLC.Section17ActualSelfTwists
open GL3LLC.Section17ClassicalSimpleTypes

namespace GL3LLC.Section17SimpleTypeRamification

universe u v

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
variable {V : Type v} [AddCommGroup V] [Module ℂ V]

/-- All the ramification and positivity consequences are deductions from
the stated classical type formulas; none is an extra application premise. -/
theorem totally_ramified_of_selftwist_number_ne_three
    (rho : Representation ℂ (Matrix.GeneralLinearGroup (Fin 3) F) V)
    (psi : ContinuousAddChar F) (D : SimpleTypeData F rho psi)
    (ht : unramifiedSelfTwistNumber rho ≠ 3) :
    ramificationIndex F D.E = 3 ∧ Module.finrank F D.E = 3 ∧
      residueDegree F D.E = 1 ∧ D.n = swanConductor F rho ∧
      0 < swanConductor F rho := by
  have hediv : ramificationIndex F D.E ∣ 3 := by
    refine ⟨unramifiedSelfTwistNumber rho, ?_⟩
    simpa only [mul_comm] using D.selftwist_formula.symm
  have he : ramificationIndex F D.E = 3 := by
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 3)).1 hediv with he | he
    · exact False.elim (ht (by simpa only [he, mul_one] using D.selftwist_formula))
    · exact he
  have hfund : Module.finrank F D.E = 3 * residueDegree F D.E := by
    simpa only [he] using finrank_eq_ramificationIndex_mul_residueDegree F D.E
  have hdegree : Module.finrank F D.E = 3 := by
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 3)).1 D.degree_dvd_three with hd | hd
    · omega
    · exact hd
  have hres : residueDegree F D.E = 1 := by omega
  have hn : D.n = swanConductor F rho := by
    have h := D.swan_formula
    rw [he] at h
    omega
  have hnpos : 0 < D.n := by
    by_contra h
    have hzero : D.n = 0 := by omega
    have hz := D.level_zero hzero
    omega
  exact ⟨he, hdegree, hres, hn, by omega⟩

end GL3LLC.Section17SimpleTypeRamification

#print axioms GL3LLC.Section17SimpleTypeRamification.totally_ramified_of_selftwist_number_ne_three
