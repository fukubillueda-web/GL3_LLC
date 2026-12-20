import GL3LLC.ClassicalParameterAdjustment

/-!
# Deep normal form and comparison from an occurring cubic stratum

The simple character is transported through a change of chain basis.
All the statements below concern the original representation. In
particular, the quasi-character of the adjusted field is extracted
after the parameter adjustment.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.CubicParameter

open AutomorphicCubic GodementJacquet CompactLineCriterion CompactInducedLine
open CubicWeil CubicComparison Section17Supercuspidal Section17ClassicalDepth

variable {F V : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [AddCommGroup V] [Module ℂ V]
  {m : ℕ} (A : CubicParameter F m) (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1)
  (hchar : residueCharacteristic F = 3) (hp : ¬ 3 ∣ m) (hs : A.IsSimple ψ)
  (ρ : Representation ℂ (Group3 F) V) (hρ : IsSupercuspidal ρ)
  (hocc : Occurs ρ A.H A.θ)

/-- The restrictions and the actual induced realization at this parameter. -/
def Model (ξ : ContinuousQuasiChar A.E) : Prop :=
  Agrees F A.E A.degree A.res A.pi A.uniformizer m A.θ ξ ∧
  ∃ (I : Subgroup (Group3 F)) (χ : I →* ℂˣ),
    Adapted F A.E A.degree A.res A.pi A.uniformizer ψ m A.β ξ I χ ∧ IsInduced I χ ρ

include hψ hchar hp hs hρ hocc

/-- The adapted character model without a separability assumption. -/
theorem adapted_model :
    ∃ D : CubicParameter F m, A.Same D ∧ D.IsAdapted ψ ∧ Occurs ρ D.H D.θ ∧
      ∃! ξ : ContinuousQuasiChar D.E, D.Model ψ ρ ξ := by
  have hm : 0 < m := Nat.pos_of_ne_zero fun h => hp (h.symm ▸ dvd_zero 3)
  obtain ⟨D, hsame, had⟩ :=
    ClassicalAdjustment.adapted A ψ hψ hchar hm hp (A.minimal hp) hs
  have ho := A.occurs_of_same D ρ hsame hocc
  exact ⟨D, hsame, had, ho,
    unique_field_character F D.E D.degree D.res D.pi D.uniformizer m hm hp ψ hψ hchar
      D.β D.order D.θ had ρ hρ ho⟩

/-- A representation containing these simple data has Swan conductor m. -/
theorem swan : swanConductor F ρ = m := by
  obtain ⟨D, _, _, _, ξ, ⟨_, I, χ, htype, hind⟩, _⟩ :=
    A.adapted_model ψ hψ hchar hp hs ρ hρ hocc
  have hm : 0 < m := Nat.pos_of_ne_zero fun h => hp (h.symm ▸ dvd_zero 3)
  exact model_swan F D.E D.degree D.res D.pi D.uniformizer ψ hψ m hm D.β D.order
    ξ I χ htype ρ hind hρ hchar hp

set_option maxHeartbeats 1400000 in
/-- Proposition sep-normal-form and Theorem sep-deep, starting with
the occurring simple character for the original separable stratum. -/
theorem deep_normal_form [Algebra.IsSeparable F A.E]
    (w : ℕ) (hdiff : A.HasDifferent w) (hdeep : 3*w < m) :
    ∃ (D : CubicParameter F m) (_ : Algebra.IsSeparable F D.E),
      A.Same D ∧ D.HasDifferent w ∧ Algebra.adjoin F ({D.β} : Set D.E) = ⊤ ∧
      Occurs ρ D.H D.θ ∧ D.IsAdapted ψ ∧ D.Quadratic ψ ((m+1-w)/2) ∧
      ∃ ξ : ContinuousQuasiChar D.E, D.Model ψ ρ ξ ∧
        IsMultiplicativeConductor D.E ξ (m-w+1) ∧ Matches F D.E ψ m ξ ρ (sigma F D.E ξ) := by
  obtain ⟨D, hsame, hsep, hdiff', hs', hq⟩ :=
    ClassicalAdjustment.quadratic A ψ hψ hchar (by omega) hp (A.minimal hp) hs w hdiff (by omega)
  letI := hsep
  have ho := A.occurs_of_same D ρ hsame hocc
  have hw := CubicWildDifferent.w_pos F D.E D.degree D.res hchar w D.pi D.uniformizer hdiff'
  have had := simpleAdapted_of_quadratic F D.E D.degree D.res D.pi D.uniformizer ψ hψ m D.β
    D.order D.θ hs' hchar ((m+1-w)/2) (by omega) hq
  obtain ⟨ξ, ha, hc, hcmp, hmod⟩ := deep_simple F D.E D.degree D.res D.pi D.uniformizer ψ hψ
    m D.β D.order D.θ hs' ρ hρ ho hchar hp w hdeep hdiff' hq
  exact ⟨D, hsep, hsame, hdiff', (D.minimal hp).1, ho, had, hq, ξ, ⟨ha, hmod⟩, hc, hcmp⟩

end GL3LLC.CubicParameter
