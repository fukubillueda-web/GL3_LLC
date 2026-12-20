import GL3LLC.BoundaryNormalizedCharacter
import GL3LLC.BoundaryFullCharacter
import GL3LLC.BoundaryLeadingGauss
import GL3LLC.BoundaryStationarySum
import GL3LLC.BoundaryStationaryPhase
import GL3LLC.CubicComparison

/-!
# The comparison across two fields at the cubic boundary

Stationary summation takes place on D, the normalized field chosen
by descent. Its phase is the correction on the principal factor of
the twisted parameter. The character identity cancels this phase
and the trace multiplier. The expression left over is on the original
adapted field A, with its original choice of uniformizer.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.CubicParameter

open GodementJacquet Section17IwahoriPowers AutomorphicCubic IwahoriDeterminantPhase
open CubicInductionConstant CubicResidueData CubicTwistResidue CubicStationaryArithmetic
open ArtinTraceCharacter CubicWeil LocalWeil MonomialInduction EpsilonPower CubicDeepStationary

variable {F : Type} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharP (ResidueField F) 3] {m : ℕ}
  (A D : CubicParameter F m)
  (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1) (hψ₀ : NormalizedPsi F ψ)
  (h : ℕ) (hm : m = 2*h) (hp : ¬ 3 ∣ m)
  (hs : A.IsSimple ψ) (g : Group3 F) (hAD : A.SameAt D g)
  (hc : InIwahoriPower F (-(h:ℤ)) (D.embedAt g D.β - A.matrix))
  (htr : A.tr = 0) (hd : D.HasDifferent h)
  (a : ResidueField F) (ha : a ≠ 0) (hn : D.Normalized a)
  (ξ : ContinuousQuasiChar A.E)
  (hξ : Agrees F A.E A.degree A.res A.pi A.uniformizer m A.θ ξ)
  (k χ : ContinuousQuasiChar D.E) (hk : D.IsCorrection ψ hψ h a k)
  (ht : D.Corrected ψ k (jmin m h))
  (hχ : A.BoundaryValues D k ξ (ξ A.paramUnit * ψ.character D.tr) χ)

local notation "p₃" => (ringChar.eq (ResidueField F) 3)

include hψ₀ hm hp hs hAD hc htr hd ha hn hξ hk ht hχ

set_option maxHeartbeats 2000000 in
/-- Cancellation at the central point for the same linearizer and all
admissible denominators. The resulting character values are on A. -/
theorem boundary_stationary_cancel (ν : LocalQuasiCharData F) :
    letI := residueFieldFintype F
    let d := ν.conductor - 1
    let ψD := traceAddCharData F D.E ψ
    ∃ (c : F) (θ : LocalQuasiCharData D.E) (x : A.Eˣ) (b : ringOfIntegers D.E),
      Linearizes F ψ ν c ∧
      θ.character = χ * (ν.character * discriminantDet F D.E).compNorm ∧
      θ.conductor = S m d - h + 1 ∧ (x : A.E) = A.β + algebraMap F A.E c ∧
      (b : D.E) = (D.β + algebraMap F D.E c) * (D.pi:D.E)^S m d ∧
      ∀ Γ : AdmissibleGamma D.E θ ψD,
        (langlandsConstant F D.E ψ : ℂ) * deltaFinite θ ψD Γ =
          (ξ x : ℂ)⁻¹ * (ν.character (normUnits F A.E x) : ℂ)⁻¹ *
          (ψ.character (A.tr + 3*c) : ℂ) *
          (if Even (S m d) then CubicQuadraticGauss.G (ResidueField F)
            (basePsi F ψ hψ) (D.resEquiv.symm (residueMap D.E b)) else 1) := by
  have hquad (u : D.Eˣ) (hu : u ∈ unitFiltration D.E (jmin m h)) :
      χ u = ψ.character (Algebra.trace F D.E (D.β * ((u:D.E)-1-((u:D.E)-1)^2/2))) := by
    have hu' : u ∈ unitFiltration D.E 1 := unitFiltration_antitone D.E
      (by have hpos : 0 < m := Nat.pos_of_ne_zero fun hz => hp (by simp [hz])
          unfold jmin
          omega) hu
    exact (hχ.1 ⟨u,hu'⟩).trans (ht u hu hu')
  obtain ⟨c,θ,x',b,q,hlin,hθ,hcond,hx',hb,hq,hdual,hval⟩ :=
    D.boundary_stationary_sum ψ hψ p₃ h hm hp hd χ hquad ν
  obtain ⟨x,v,hx,_,hv,he⟩ := A.boundary_full_character D ψ hψ h hm hp hs g hAD hc htr ξ hξ
    k χ hχ ν c (of_linearizes F ψ ν c hlin) x' hx'
  have hphase := D.boundary_stationary_phase ψ hψ hψ₀ h hm hp hd a ha hn k hk
    (ν.conductor-1) c hlin.1 x' hx' q hq hdual v hv
  rw [hx'] at hb
  refine ⟨c,θ,x,b,hlin,hθ,hcond,hx,hb,?_⟩
  intro Γ
  rw [hval Γ, hphase, htr, zero_add, ← mul_inv, ← Units.val_mul, he]
  simp only [tr, ContinuousAddChar.map_add_eq_mul, Units.val_mul, mul_inv]
  have hkv := (k v).ne_zero
  have hψt := (ψ.character (Algebra.trace F D.E D.β)).ne_zero
  field_simp

set_option maxHeartbeats 2000000 in
/-- The induced representation satisfies both formulas for all twists.
The low Gaussian is transported back to A. The high one is absorbed
into the cube of the rank-one epsilon factor. -/
theorem boundary_weil_formulas (hw : A.BoundaryInduction D ψ h ξ χ) :
    WeilFormulas F A.E m ψ hψ ξ A.β (A.resEquiv.symm
      (residueMap A.E (leadingUnit A.E A.pi A.uniformizer m A.β A.order)))
        (sigma F D.E χ) := by
  letI := residueFieldFintype F
  obtain ⟨_,_,hdim,hsm,hi,_,hart,hsw,hdet,htw⟩ := hw
  refine ⟨hdim,hsm,hi,hdet,hart,hsw,?_⟩
  intro ν
  obtain ⟨hsm',hi',_,hart',hsw'⟩ := htw ν
  obtain ⟨c,θ,x,b,hlin,hθ,hcond,hx,hb,hval⟩ := A.boundary_stationary_cancel D ψ hψ hψ₀
    h hm hp hs g hAD hc htr hd a ha hn ξ hξ k χ hk ht hχ ν
  obtain ⟨Γ⟩ := AdmissibleGamma.exists_admissible (F := D.E) (χ := θ)
    (ψ := traceAddCharData F D.E ψ)
  have hcD := CubicTraceImage.traceAddCharData_conductor F D.E D.degree D.res h
    D.pi D.uniformizer hd ψ hψ
  let d := ν.conductor - 1
  have hep := epsilon_twist F D.E D.res h (S m d) (by unfold S; omega) ψ hcD χ
    ν.character θ hθ hcond Γ
  refine ⟨hsm',hi',hart',hsw',c,x,hlin,hx,?_,?_⟩
  · intro hlo s
    have hr : S m d = m := max_eq_left hlo.le
    have hb' := leading_residue_core F D.E (ramification_three F D.E D.degree D.res)
      m d hlo D.pi D.uniformizer D.β D.order c hlin.1 b hb
    have hb₀ : leadingUnit D.E D.pi D.uniformizer m D.β D.order =
        teichmuller D.E (D.resEquiv a) := by
      apply Subtype.ext
      exact Eq.trans hn (D.teich_base p₃ a)
    have hg := A.boundary_leading_gauss D ψ hψ h hm hp g hAD hc a ha hn
    rw [hep, hval Γ, hb', hb₀, residueMap_teichmuller, RingEquiv.symm_apply_apply,
      hg, hr]
  · intro hhi
    rcases hlin.1 with ⟨hd',_⟩ | ⟨hd',ho⟩
    · omega
    let u := Units.mk0 c ((ord_ne_top_iff F).mp (by rw [ho]; simp))
    refine ⟨u,rfl,?_⟩
    intro ΓF s
    have hb' := leading_residue_scalar F D.E D.degree D.res p₃ m d h hhi D.pi
      D.uniformizer hd D.β D.order c ho b hb
    have hscalar := CubicScalarTwist.scalar_identity F p₃ ψ hψ ν d hd'
      (by unfold d; omega) u ho hlin.2.1 D.normPi D.normPi_uniformizer A.tr
      (normUnits F A.E x) ΓF
    have hr : S m d = 3*d := max_eq_right hhi.le
    rw [hep,hval Γ]
    change D.resEquiv.symm (residueMap D.E b) = _ at hb'
    rw [hb', hr, lineEpsilon_cube F ψ hψ ν hd' ΓF s, ← mul_assoc]
    exact congrArg (fun z : ℂ => z * power F (↑(3*d:ℕ)) s) (by
      simpa only [← mul_assoc, u, Units.val_mk0] using
        congrArg (fun z : ℂ => (ξ x : ℂ)⁻¹ * z) hscalar)

end GL3LLC.CubicParameter
