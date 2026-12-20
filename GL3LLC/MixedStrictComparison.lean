import GL3LLC.StrictDescent
import GL3LLC.StrictSimpleComparison

/-!
# Corrected cubic induction in mixed characteristic

The correction used in the descent is uniquely specified by the
canonical jets. Thus the character in the stationary calculation is
the very same one. The deep and strict branches give the same matching
statement for the original supercuspidal representation.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.CubicParameter

open GodementJacquet AutomorphicCubic CubicResidueData CubicWeil
open CubicStationaryArithmetic CubicComparison Section17Supercuspidal
open CompactLineCriterion StrictCubicKappa

variable {F V : Type} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharP (ResidueField F) 3]
  [AddCommGroup V] [Module ℂ V] {m : ℕ} (A : CubicParameter F m)
  (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1) (hψ₀ : NormalizedPsi F ψ)
  (hp : ¬ 3 ∣ m) (w : ℕ) (hdiff : A.HasDifferent w)
  (hmw : 2*w < m) (hm3w : m < 3*w)
  (hs : A.IsSimple ψ) (ρ : Representation ℂ (Group3 F) V)
  (hρ : IsSupercuspidal ρ) (ho : Occurs ρ A.H A.θ)

local notation "p₃" => (ringChar.eq (ResidueField F) 3)

/-- The trivial correction in the deep range and the finite correction
at the normalized parameter in the strict range. -/
def ChosenCorrection (k : ContinuousQuasiChar A.E) : Prop :=
  (3*w < m ∧ k = 1 ∧ A.Quadratic ψ ((m+1-w)/2)) ∨
  (m < 3*w ∧ ∃ a : ResidueField F, a ≠ 0 ∧ A.Normalized a ∧
    A.IsCorrection ψ hψ w a k ∧ A.Corrected ψ k (jmin m w))

include hψ₀ hp hdiff hmw hs hρ ho

include hm3w in
set_option maxHeartbeats 2400000 in
/-- The strict range with the corrected character obtained by descent. -/
theorem strict_normal_form :
    ∃ (D : CubicParameter F m) (a : ResidueField F) (k ξ : ContinuousQuasiChar D.E),
      A.Same D ∧ D.HasDifferent w ∧ D.IsAdapted ψ ∧ Occurs ρ D.H D.θ ∧
      a ≠ 0 ∧ D.Normalized a ∧ D.IsCorrection ψ hψ w a k ∧ D.Corrected ψ k (jmin m w) ∧
      (∀ t : Fˣ, k (Units.map (algebraMap F D.E).toMonoidHom t) = 1) ∧
      D.Model ψ ρ ξ ∧ IsMultiplicativeConductor D.E (ξ*k) (m-w+1) ∧
      Matches F D.E ψ m ξ ρ (sigma F D.E (ξ*k)) := by
  obtain ⟨D, a, k, ha, hAD, hsD, hd, hn, hk, hc⟩ :=
    A.corrected_normal_form ψ hψ hψ₀ hp w hdiff hmw hm3w hs
  letI := D.char_zero
  letI := D.residue_three p₃
  letI := residueFieldFintype D.E
  have hD := D.compatible_standard ψ hψ hψ₀
  have ha' := (map_ne_zero_iff _ D.resEquiv.injective).mpr ha
  obtain ⟨k', hk', hkF, _, hcalc⟩ := strict_normalized (V := V)
    F D.E D.degree D.res p₃ w m hmw hm3w hp standardPsi0 ψ hψ D.pi D.uniformizer
    hd _ ha' hD
  have hkk' : k = k' := Canonical.unique hk hk'
  subst k'
  have hbet := D.beta_eq p₃ a hn
  rw [← hbet] at hcalc
  have hocc := A.occurs_of_same D ρ hAD ho
  have htr := D.corrector_trivial ψ hψ p₃ w a standardPsi0 k hk
  have had := simpleAdapted_of_corrected F D.E D.degree D.res D.pi D.uniformizer ψ hψ m
    D.β D.order D.θ hsD p₃ w hmw hm3w k htr hc
  obtain ⟨ξ, hag, hcond, hmatch, hind⟩ := strict_simple F D.E D.degree D.res D.pi D.uniformizer
    ψ hψ m D.β D.order D.θ hsD ρ hρ hocc p₃ hp w hmw hm3w k htr hc hcalc
  exact ⟨D, a, k, ξ, hAD, hd, had, hocc, ha, hn, hk, hc, hkF, ⟨hag, hind⟩, hcond, hmatch⟩

set_option maxHeartbeats 1600000 in
/-- Theorem thm:mixed-strict for every m > 2w prime to three. -/
theorem mixed_strict :
    ∃ (D : CubicParameter F m) (k ξ : ContinuousQuasiChar D.E),
      A.Same D ∧ D.HasDifferent w ∧ Algebra.adjoin F ({D.β} : Set D.E) = ⊤ ∧
      D.IsAdapted ψ ∧ Occurs ρ D.H D.θ ∧ D.ChosenCorrection ψ hψ w k ∧
      (∀ t : Fˣ, k (Units.map (algebraMap F D.E).toMonoidHom t) = 1) ∧
      D.Model ψ ρ ξ ∧ IsMultiplicativeConductor D.E (ξ*k) (m-w+1) ∧
      Matches F D.E ψ m ξ ρ (sigma F D.E (ξ*k)) := by
  have hne : m ≠ 3*w := fun h => hp ⟨w, h⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨D, a, k, ξ, hAD, hd, had, hocc, ha, hn, hk, hc, hF, hrest⟩ :=
      A.strict_normal_form ψ hψ hψ₀ hp w hdiff hmw hlt hs ρ hρ ho
    exact ⟨D, k, ξ, hAD, hd, (D.minimal hp).1, had, hocc,
      .inr ⟨hlt, a, ha, hn, hk, hc⟩, hF, hrest⟩
  · obtain ⟨D, _, hAD, hd, hgen, hocc, had, hq, ξ, hmodel, hcond, hmatch⟩ :=
      A.deep_normal_form ψ hψ p₃ hp hs ρ hρ ho w hdiff hgt
    refine ⟨D, 1, ξ, hAD, hd, hgen, had, hocc, .inl ⟨hgt, rfl, hq⟩, fun _ => rfl, hmodel, ?_⟩
    have h1 : ξ * (1 : ContinuousQuasiChar D.E) = ξ := by
      apply ContinuousMonoidHom.ext
      intro t
      exact mul_one (ξ t)
    rw [h1]
    exact ⟨hcond, hmatch⟩

end GL3LLC.CubicParameter
