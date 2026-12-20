import GL3LLC.LocalIdentification
import GL3LLC.FieldSquareTrace
import GL3LLC.LaurentFieldRule
import GL3LLC.FourierGenericMatch

/-!
# Adapted data through a commuting square of local fields

Recover the character on the half-depth unit group of the original
field. Trace commutes with the square even when the horizontal cubic
extensions are inseparable. The pulled character therefore gives
an adapted inducing line in any chosen uniformizer basis.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.FieldSquare

open LocalWeil MonomialInduction GodementJacquet RankThree AutomorphicCubic
open CompactInducedLine Section17Supercuspidal IwahoriDeterminantPhase

noncomputable section

variable {K F D E : Type} [Field K] [Field F] [Field D] [Field E]
  [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel D] [TopologicalSpace D] [IsNonarchimedeanLocalField D]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra K D] [ValuativeExtension K D] [Module.Finite K D]
  [Algebra F E] [ValuativeExtension F E] [Module.Finite F E]
  (a : LocalIdentification K F) (b : LocalIdentification D E)
  (h : ∀ x, b.e (algebraMap K D x) = algebraMap F E (a.e x))

omit [ValuativeExtension K D] [ValuativeExtension F E] [Module.Finite F E] in
include h in
theorem norm_units (x : Dˣ) :
    a.units (normUnits K D x) = normUnits F E (b.units x) := by
  apply Units.ext
  rw [LocalIdentification.units_coe,coe_normUnits,coe_normUnits,
    norm_apply,norm_apply,LocalIdentification.units_coe]
  exact norm_map _ _ h _

omit [Module.Finite K D] [Module.Finite F E] in
include h in
theorem scalar (ξ : ContinuousQuasiChar E) :
    a.pull (Fourier.pullLine F E ξ) = Fourier.pullLine K D (b.pull ξ) := by
  apply ContinuousMonoidHom.ext
  intro x
  change ξ (Units.map (algebraMap F E).toMonoidHom (a.units x)) =
    ξ (b.units (Units.map (algebraMap K D).toMonoidHom x))
  exact congrArg ξ (Units.ext (h x).symm)

omit [ValuativeExtension K D] [Module.Finite K D] [ValuativeExtension F E]
  [Module.Finite F E] in
include h in
theorem twist_point (β : D) (c : K) (x : Dˣ)
    (hx : (x : D) = β + algebraMap K D c) :
    (b.units x : E) = b.e β + algebraMap F E (a.e c) := by
  rw [LocalIdentification.units_coe,hx,map_add,h]


variable (d : Module.finrank K D = 3) (r : residueDegree K D = 1)
  (d' : Module.finrank F E = 3) (r' : residueDegree F E = 1)
  (p : ringOfIntegers D) (hp : (ValuativeRel.valuation D).IsUniformizer (p : D))
  (p' : ringOfIntegers E) (hp' : (ValuativeRel.valuation E).IsUniformizer (p' : E))
  (ψ : LocalAddCharData K) (hψ : ψ.conductor = -1) (hK : residueCharacteristic K = 3)
  (hF : residueCharacteristic F = 3)
  (m : ℕ) (hm : 0 < m) (hm' : ¬ 3 ∣ m) (β : D) (hβ : ord D β = ↑(-(m : ℤ)))
  (ξ : ContinuousQuasiChar E)
  (I : Subgroup (Group3 K)) (χ : I →* ℂˣ)
  (hd : Adapted K D d r p hp ψ m β (b.pull ξ) I χ)
  (J : Subgroup (Group3 F)) (η : J →* ℂˣ)
  (he : Adapted F E d' r' p' hp' (a.psi ψ) m (b.e β) ξ J η)

include h hψ hK hF hm hm' hβ he in
theorem adapted :
    ∃ (I : Subgroup (Group3 K)) (χ : I →* ℂˣ),
      Adapted K D d r p hp ψ m β (b.pull ξ) I χ := by
  have hβ' := (b.order β).trans hβ
  obtain ⟨hle,hs,hξ⟩ := simple_adapted_restriction F E d' r' p' hp' m hm (a.psi ψ)
    (a.conductor hK ψ hψ) hF _ hβ' ξ J η he
  have hg : Agrees F E d' r' p' hp' m (η.comp (Subgroup.inclusion hle)) ξ :=
    fun u hu => (hξ u hu).symm
  apply adapted_of_phase K D d r p hp m hm hm' ψ hψ hK β hβ
  intro t ht
  have ht' := (b.filtration t _).mpr ht
  rw [LocalIdentification.pull_apply,← a.psi_map,trace_map a.e b.e h,map_mul,map_sub,map_one,
    ← LocalIdentification.units_coe]
  rcases Nat.even_or_odd m with ⟨j,hj⟩ | ⟨j,hj⟩
  · exact agrees_even F E d' r' p' hp' m _ _ _ hs ξ hg j (by omega) (by omega)
      _ (unitFiltration_antitone E (by omega) ht')
  exact agrees_deep F E d' r' p' hp' m _ _ _ hs ξ hg _
    (unitFiltration_antitone E (by omega) ht')

omit [Algebra K D] [ValuativeExtension K D] [Module.Finite K D] in
include he in
theorem scalar_action (A : Auto F) (hi : IsInduced J η A.rep) :
    A.Scalar (Fourier.pullLine F E ξ) := by
  intro t v
  have h₀ : Units.map (algebraMap F (Mat F)).toMonoidHom t =
      embUnit F E d' r' p' hp' (Units.map (algebraMap F E).toMonoidHom t) := by
    apply Units.ext
    rw [embUnit_val]
    exact (AlgHom.commutes (CubicIwahoriBasis.emb F E d' r' p' hp') (t : F)).symm
  rw [h₀]
  exact central_character F E d' r' p' hp' _ m (b.e β) ξ J η he _ hi t v

end
end GL3LLC.FieldSquare
