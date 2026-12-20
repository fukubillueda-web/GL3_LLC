import GL3LLC.LocalRamStationary
import GL3LLC.Section17ScalarApproximation
import GL3LLC.LocalPair

/-!
# Removing a scalar leading digit

If the Swan exponent is divisible by three, its leading digit comes
from the base. Construct the character of the base unit layer and
extend it. The norm error estimate proves that its inverse removes
the leading layer on the extension.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.LocalRam

open ArtinTraceCharacter IwahoriDeterminantPhase StationaryQuadraticConductor
open CubicInductionConstant EpsilonPower AutomorphicCubic CubicIwahoriBasis
open IwahoriUnits Section17IwahoriPowers GodementJacquet IwahoriTopology
open Section17Supercuspidal VectorInduction RankThree CubicStationaryArithmetic
open scoped Classical

noncomputable section

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
variable {E : Type} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] [Algebra F E] [ValuativeExtension F E] [Module.Finite F E]
  {hdeg : Module.finrank F E = 3} {hres : residueDegree F E = 1}
  {pi : ringOfIntegers E} {hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E)}
  {ψ : LocalAddCharData F} {m : ℕ} {β : E} {ξ : ContinuousQuasiChar E}
variable [Algebra.IsSeparable F E]

/-- At the last layer this uses only the linear character of U^a.
Applying the norm bound with 2a−1 gives the trace in depth a. -/
private theorem last_layer (he : ramificationIndex F E = 3)
    (hψ : ψ.conductor = -1) (a : ℕ) (ha : 0 < a) (b : F)
    (hb : ord F b = ((-(a:ℤ)):WithTop ℤ)) (χ : ContinuousQuasiChar F)
    (hχ : ∀ v ∈ unitFiltration F a, χ v = ψ.character (b*((v:F)-1)))
    (u : Eˣ) (hu : u ∈ unitFiltration E (3*a)) :
    χ.compNorm u = (traceAddCharData F E ψ).character
      (algebraMap F E b * ((u:E)-1)) := by
  let x := (u:E)-1
  have hx : x ∈ lattice E ((3*a:ℕ):ℤ) := unit_displacement_mem E (by omega) hu
  obtain ⟨htr,herr⟩ := TameHighNorm.norm_bounds F E 3 he (2*a-1) x
    (lattice_antitone E (by omega) hx)
  have hn : (normUnits F E u:F) = Algebra.norm F (1+x) := by
    rw [coe_normUnits,norm_apply,show 1+x = (u:E) from add_sub_cancel _ _]
  rw [←hn] at herr
  have hNu : (normUnits F E u:F)-1 ∈ lattice F (a:ℤ) := by
    simpa only [sub_add_cancel] using add_mem_lattice F
      (lattice_antitone F (show (a:ℤ) ≤ ((2*a-1+1:ℕ):ℤ) by omega) herr)
      (lattice_antitone F (by omega) htr)
  let w := positiveUnitOfLattice F ha ⟨_,hNu⟩
  have hw : normUnits F E u = w.val := Units.ext (add_sub_cancel _ _).symm
  have hv : normUnits F E u ∈ unitFiltration F a := hw.symm ▸ w.property
  have hz := Section17LoweringUnitLayer.scaled_next_lattice_trivial ψ.character
    (hψ ▸ ψ.isConductor) hb (lattice_antitone F (by omega) herr)
  change χ (normUnits F E u) = _
  rw [hχ _ hv,traceAddCharData_apply,←Algebra.smul_def,map_smul,smul_eq_mul]
  change _ = ψ.character (b * Algebra.trace F E x)
  rw [mul_sub b _ (Algebra.trace F E x)] at hz
  rw [←sub_add_cancel (b*((normUnits F E u:F)-1)) (b*Algebra.trace F E x),
    ContinuousAddChar.map_add_eq_mul,hz,one_mul]

theorem coefficient (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1)
    (χ : ContinuousQuasiChar F) (m : ℕ) (hm : 0 < m)
    (ha : IsMultiplicativeConductor F χ (m+1)) :
    ∃ c, ord F c = ((-(m:ℤ)):WithTop ℤ) ∧
      ∀ u ∈ unitFiltration F (m/2+1), χ u = ψ.character (c*((u:F)-1)) := by
  obtain ⟨c,hh,hl⟩ := coefficient_exists F ψ hψ ⟨χ,m+1,ha⟩
  simp only [Nat.add_sub_cancel] at hh hl
  exact ⟨c,(hh.resolve_left (fun e => hm.ne' e.1)).2,hl⟩

theorem lower (he : ramificationIndex F E = 3) (hres : residueDegree F E = 1)
    (ht : ¬ residueCharacteristic F ∣ Module.finrank F E) (hψ : ψ.conductor = -1)
    (a : ℕ) (ha : 0 < a) (hξ : IsMultiplicativeConductor E ξ (3*a+1)) :
    ∃ χ : ContinuousQuasiChar F, ∀ u ∈ unitFiltration E (3*a),
      (ξ * χ.compNorm : ContinuousQuasiChar E) u = 1 := by
  have hE := trace_conductor F E ht ψ hψ
  obtain ⟨z,hz,hl⟩ := coefficient _ hE ξ _ (by omega) hξ
  obtain ⟨p,hp⟩ := exists_ord_eq F 1
  obtain ⟨b,hb,hsub⟩ := Section17ScalarApproximation.exists_scalar_approximation
    F E he hres a p hp z (by simpa using hz)
  obtain ⟨χ,_,hχ⟩ := Section17LoweringUnitLayer.exists_lowering_character
    a ha ψ.character (hψ ▸ ψ.isConductor) b hb
  have hscale : ord E (algebraMap F E (p^a)) = (((3*a:ℕ):ℤ):WithTop ℤ) := by
    have hp' : ord F p = 1 := hp
    rw [ord_algebraMap,he,ord_pow,hp']
    simp only [nsmul_one]
    change (3:ℕ) • ((a:ℤ):WithTop ℤ) = _
    rw [←WithTop.coe_nsmul]
    norm_num
  refine ⟨χ⁻¹,?_⟩
  intro u hu
  have hdiff : (z - algebraMap F E b)*((u:E)-1) ∈ lattice E 1 := by
    have hq : ((u:E)-1) / algebraMap F E (p^a) ∈ lattice E 0 := by
      rw [div_mem_lattice_iff E _ _ _ _ hscale]
      simpa using unit_displacement_mem E (by omega : 0 < 3*a) hu
    have heq : algebraMap F E (p^a) ≠ 0 := (ord_ne_top_iff E).mp (by rw [hscale];exact WithTop.coe_ne_top)
    rw [← show algebraMap F E (p^a) * (z-algebraMap F E b) *
        (((u:E)-1)/algebraMap F E (p^a)) = (z - algebraMap F E b)*((u:E)-1) by
          rw [mul_comm _ (z-_),mul_assoc,mul_div_cancel₀ _ heq]]
    simpa only [add_zero] using mul_mem_lattice E hsub hq
  have hz0 := ((traceAddCharData F E ψ).trivialOnLattice_iff 1).mpr (by omega) _ hdiff
  change ξ u * (χ.compNorm u)⁻¹ = 1
  rw [hl u (unitFiltration_antitone E (by omega) hu),last_layer he hψ a ha b hb χ hχ u hu,
    ←sub_add_cancel z (algebraMap F E b),add_mul,ContinuousAddChar.map_add_eq_mul,
    hz0,one_mul,mul_inv_cancel]


end

end GL3LLC.LocalRam
