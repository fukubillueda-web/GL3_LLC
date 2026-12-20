import GL3LLC.AutomorphicShift
import GL3LLC.IwahoriPlane
import GL3LLC.GodementCoefficient
import GL3LLC.GodementFiniteFormula

/-!
# Applying the adapted cubic character model

We start with the character and subgroup in the statement of the
adapted character parametrization. The even and odd alternatives specify
the unit restrictions separately. We derive the common deep restriction,
identify the central character of the actual compact induction, and verify
the linear phase on the test layer for every ordinary twist coefficient.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.AutomorphicCubic

open GodementJacquet CubicIwahoriBasis Section17IwahoriPowers IwahoriUnits IwahoriPlane
open IwahoriDeterminantPhase CubicStationaryArithmetic Section17Supercuspidal
open Section17ClassicalDepth CompactInducedLine

noncomputable section

variable (F E : Type) [Field F] [Field E]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [ValuativeExtension F E] [Module.Finite F E]
  (hdeg : Module.finrank F E = 3) (hres : residueDegree F E = 1)
  (pi : ringOfIntegers E) (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))

/-- The inverse image of the sum-zero plane in the uniformizer basis. -/
abbrev planeGroup (h : ℕ) (hh : 0 < h) :=
  K F (h : ℤ) (by omega) (emb F E hdeg hres pi hpi ((pi : E) ^ h))
    (pow_mem F E hdeg hres pi hpi h)

/-- Character model of the adapted type, stated on the matrix subgroup.
The even formula is written using the trace of the two terms separately. -/
def Adapted (ψ : LocalAddCharData F) (m : ℕ) (β : E) (ξ : ContinuousQuasiChar E)
    (I : Subgroup (Group3 F)) (χ : I →* ℂˣ) : Prop :=
  let B := emb F E hdeg hres pi hpi β
  (∀ t : Eˣ, ∃ ht : embUnit F E hdeg hres pi hpi t ∈ I,
      χ ⟨embUnit F E hdeg hres pi hpi t, ht⟩ = ξ t) ∧
  (Odd m →
    let H := U F ((m / 2 + 1 : ℕ) : ℤ) (by omega)
    (∀ g ∈ I, ∃ (t : Eˣ) (k : Group3 F), k ∈ H ∧
      g.val = emb F E hdeg hres pi hpi (t : E) * k.val) ∧
    ∃ hH : H ≤ I, ∀ u (hu : u ∈ H),
      χ ⟨u, hH hu⟩ = ψ.character (B * (u.val - 1)).trace) ∧
  (∀ (h : ℕ) (hh : 0 < h), m = 2*h →
    let H := planeGroup F E hdeg hres pi hpi h hh
    (∀ g ∈ I, ∃ (t : Eˣ) (k : Group3 F), k ∈ H ∧
      g.val = emb F E hdeg hres pi hpi (t : E) * k.val) ∧
    ∃ hH : H ≤ I, ∀ u (hu : u ∈ H),
      χ ⟨u, hH hu⟩ = ψ.character ((B * (u.val - 1)).trace -
        (B * (u.val - 1)^2).trace / 2))

variable (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1)
  (m : ℕ) (hm : 0 < m) (β : E) (hβ : ord E β = ((-(m : ℤ)) : WithTop ℤ))
  (ξ : ContinuousQuasiChar E) (I : Subgroup (Group3 F)) (χ : I →* ℂˣ)
  (htype : Adapted F E hdeg hres pi hpi ψ m β ξ I χ)

include hm hβ hψ htype in
theorem deep_character (hchar : residueCharacteristic F = 3) :
    let H := U F ((m / 2 + 1 : ℕ) : ℤ) (by omega)
    ∃ hH : H ≤ I, ∀ u (hu : u ∈ H),
      χ ⟨u, hH hu⟩ = ψ.character (emb F E hdeg hres pi hpi β * (u.val - 1)).trace := by
  rcases Nat.even_or_odd m with he | ho
  · obtain ⟨h, hh⟩ := he
    have hm' : m = 2*h := by omega
    let H := planeGroup F E hdeg hres pi hpi h (by omega)
    obtain ⟨hK, hq⟩ := (htype.2.2 h (by omega) hm').2
    have hle : U F ((m / 2 + 1 : ℕ) : ℤ) (by omega) ≤ H := by
      apply le_trans _ (U_le_K F _ _ _ _)
      exact U_antitone F _ _ (by omega)
    refine ⟨hle.trans hK, ?_⟩
    intro u hu
    have hu' : InIwahoriPower F ((m / 2 + 1 : ℕ) : ℤ) (u.val - 1) := hu
    have hb : InIwahoriPower F (-(m : ℤ)) (emb F E hdeg hres pi hpi β) := by
      rw [emb_mem_iff, mem_lattice, hβ]
      simp
    have ht := IwahoriTraceDual.trace_mem F (IwahoriTraceDual.mul_mem F hb
      (IwahoriTraceDual.mul_mem F hu' hu'))
    have h2 : ord F (2 : F) = 0 :=
      ord_natCast_eq_zero_of_lt_residueCharacteristic F (by norm_num)
        (by rw [hchar]; norm_num)
    have h2' : (2 : F)⁻¹ ∈ lattice F 0 := by rw [mem_lattice, ord_inv, h2]; simp
    have hz : ψ.character (-((emb F E hdeg hres pi hpi β * (u.val - 1)^2).trace / 2)) = 1 := by
      apply (ψ.trivialOnLattice_iff 1).mpr (by omega)
      rw [sq, div_eq_mul_inv]
      exact neg_mem_lattice F (lattice_antitone F (by omega) (mul_mem_lattice F ht h2'))
    rw [hq u (hle hu), sub_eq_add_neg, ContinuousAddChar.map_add_eq_mul, hz, mul_one]
  · exact (htype.2.1 ho).2

variable {V : Type} [AddCommGroup V] [Module ℂ V]
  (ρ : Representation ℂ (Group3 F) V) (hind : IsInduced I χ ρ)

include htype hind in
theorem central_character (t : Fˣ) (v : V) :
    let z := Units.map (algebraMap F E).toMonoidHom t
    ρ (embUnit F E hdeg hres pi hpi z) v = (ξ z : ℂ) • v := by
  let z := Units.map (algebraMap F E).toMonoidHom t
  obtain ⟨hz, he⟩ := htype.1 z
  have hcentral (g : Group3 F) :
      g * embUnit F E hdeg hres pi hpi z = embUnit F E hdeg hres pi hpi z * g := by
    apply Units.ext
    rw [Units.val_mul, Units.val_mul, embUnit_val]
    change g.val * emb F E hdeg hres pi hpi (algebraMap F E (t : F)) =
      emb F E hdeg hres pi hpi (algebraMap F E (t : F)) * g.val
    rw [AlgHom.commutes]
    exact (Algebra.commutes (t : F) g.val).symm
  exact (CompactInducedLine.central I χ ρ hind _ hz hcentral v).trans
    (congrArg (fun a : ℂˣ => (a : ℂ) • v) he)

variable (ν : LocalQuasiCharData F) (c : F) (hc : TwistCoefficient F ψ ν c)
  (x : Eˣ) (hx : (x : E) = β + algebraMap F E c)

include htype hind hψ hm hβ hc hx in
theorem twisted_phase (hchar : residueCharacteristic F = 3)
    (N : ℤ) (hn : 0 < N) (hN : N = ((S m (ν.conductor - 1) / 2 + 1 : ℕ) : ℤ)) :
    LinearPhase F ψ (embUnit F E hdeg hres pi hpi x) N hn (coefficient F I χ ν) ∧
    IsCoefficient F (twist F ρ ν.character) (coefficient F I χ ν) := by
  obtain ⟨hU, hlin⟩ := deep_character F E hdeg hres pi hpi ψ hψ m hm β hβ ξ I χ htype hchar
  have hmS : m ≤ S m (ν.conductor - 1) := le_max_left _ _
  have hle := U_antitone F (show 0 < ((m / 2 + 1 : ℕ) : ℤ) by omega) hn (by omega)
  apply coefficient_phase F I χ ν ρ hind ψ hψ _ _ hn (hle.trans hU)
  intro u hu
  have hX : InIwahoriPower F ((S m (ν.conductor - 1) / 2 + 1 : ℕ) : ℤ) (u.val - 1) := by
    rw [← hN]
    exact hu
  have hdet := det_phase_N F ψ ν c hc m _ hX (Matrix.GeneralLinearGroup.det u)
    (by rw [add_sub_cancel]; rfl)
  rw [hlin u (hle hu), hdet, trace_shift_mul F E hdeg hres pi hpi β c x hx,
    ContinuousAddChar.map_add_eq_mul]

end
end GL3LLC.AutomorphicCubic
