import GL3LLC.BoundaryLinear
import GL3LLC.BoundaryWeil

/-!
# From the prescribed boundary values to cubic Weil induction

The determinant of the discriminant-corrected induction agrees with
the central action of the original adapted model. The character on
the new field need not furnish an adapted model for that field.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.CubicParameter

open CubicInductionConstant CubicWeil LocalWeil MonomialInduction GodementJacquet
open AutomorphicCubic CubicIwahoriBasis CubicStationaryArithmetic

variable {F V : Type} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [AddCommGroup V] [Module ℂ V] {m : ℕ}
  (A D : CubicParameter F m)
  (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1) (hchar : residueCharacteristic F = 3)
  (h : ℕ) (hm : m = 2*h) (hp : ¬ 3 ∣ m) (hdiff : D.HasDifferent h)
  (k : ContinuousQuasiChar D.E) (ξ : ContinuousQuasiChar A.E) (z : ℂˣ)
  (χ : ContinuousQuasiChar D.E)

/-- The conclusions common to the initial and the normalized inducing character. -/
def BoundaryInduction : Prop :=
  let W₀ := sigma F D.E χ
  IsMultiplicativeConductor D.E χ (h+1) ∧
  (∀ u : D.Eˣ, u ∈ unitFiltration D.E h →
    χ u = ψ.character (Algebra.trace F D.E (D.β * ((u:D.E)-1)))) ∧
  Module.finrank ℂ W₀ = 3 ∧ smooth F W₀ ∧ Irreducible F W₀ ∧
  irreducibleOnWildInertia F W₀ ∧ artinConductor F W₀ = m + 3 ∧ LocalWeil.swan F W₀ = m ∧
  (∀ g : W F, determinantCharacter W₀ g = ξ (A.scalarUnits (recMap F g))) ∧
  ∀ ν : LocalQuasiCharData F,
    let T := MonomialInduction.twist W₀ (lift F ν.character)
    let r := S m (ν.conductor-1)
    smooth F T ∧ Irreducible F T ∧ irreducibleOnWildInertia F T ∧
      artinConductor F T = r+3 ∧ LocalWeil.swan F T = r

include hψ hchar hm hp hdiff in
theorem boundary_values_weil (hl : D.LinearProduct ψ h k)
    (hχ : A.BoundaryValues D k ξ z χ) : A.BoundaryInduction D ψ h ξ χ := by
  have hh : 0 < h := Nat.pos_of_ne_zero fun hz => hp (by simp [hm,hz])
  have hlin (u : D.Eˣ) (hu : u ∈ unitFiltration D.E h) :
      χ u = ψ.character (Algebra.trace F D.E (D.β * ((u:D.E)-1))) :=
    (hχ.1 ⟨u,unitFiltration_antitone D.E hh hu⟩).trans
      (hl u hu (unitFiltration_antitone D.E hh hu))
  have hcond := boundary_conductor F D.E D.degree D.res h hh D.pi D.uniformizer hdiff χ
    ψ hψ D.β (by rw [← hm]; exact D.order) hlin
  obtain ⟨hd,hs,hi,hwi,hdet,ha,hw,ht⟩ := boundary_weil F D.E D.degree D.res hchar h hh
    (hm ▸ hp) D.pi D.uniformizer hdiff χ hcond ψ hψ
  rw [← hm] at ha hw ht
  exact ⟨hcond,hlin,hd,hs,hi,hwi,ha,hw,fun g => (hdet g).trans (hχ.2.1 _),ht⟩

omit [CharZero F] in
theorem model_scalar_action (ρ : Representation ℂ (Group3 F) V) (hmodel : A.Model ψ ρ ξ)
    (t : Fˣ) (v : V) :
    ρ (Units.map (algebraMap F (Mat F)).toMonoidHom t) v = (ξ (A.scalarUnits t) : ℂ) • v := by
  obtain ⟨_,I,η,hη,hi⟩ := hmodel
  have he : Units.map (algebraMap F (Mat F)).toMonoidHom t = A.unitEmb (A.scalarUnits t) := by
    apply Units.ext
    exact (A.embed.commutes (t:F)).symm
  rw [he]
  exact central_character F A.E A.degree A.res A.pi A.uniformizer ψ m A.β ξ I η hη ρ hi t v

end GL3LLC.CubicParameter
