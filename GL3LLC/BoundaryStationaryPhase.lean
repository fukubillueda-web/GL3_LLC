import GL3LLC.StrictDescent
import GL3LLC.StationaryNormalizedCubicKappa

/-!
# The stationary phase on the boundary principal factor

At m = 2h the normalized cubic calculation evaluates the correction on
the principal factor v of β+c. Uniqueness of the canonical correction
identifies that character for all twists. Pairing agreement then
permits any norm-dual representative, including at the tame twist.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.CubicParameter

open CubicResidueData CubicStationaryArithmetic ArtinTraceCharacter
open StrictCubicKappa ResidualCharThree CorrectionCharacter
open StrictKappaTransportCompatibility StationaryFieldFormalEvaluation
open StationaryNormalizedCubicKappa StationaryNormalizedCubicLocalConstant
open StationaryActualBetaOrder

variable {F : Type} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharP (ResidueField F) 3]
  {m : ℕ} (A : CubicParameter F m)
  (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1) (hψ₀ : NormalizedPsi F ψ)
  (h : ℕ) (hm : m = 2 * h) (hp : ¬ 3 ∣ m) (hdiff : A.HasDifferent h)
  (a : ResidueField F) (ha : a ≠ 0) (hn : A.Normalized a)
  (k : ContinuousQuasiChar A.E) (hk : A.IsCorrection ψ hψ h a k)

local notation "p₃" => (ringChar.eq (ResidueField F) 3)
local notation "ψₑ" => traceAddCharData F A.E ψ

include hψ₀ hm hp hdiff ha hn hk

set_option maxHeartbeats 1600000 in
private theorem boundary_stationary_witness (d : ℕ) (c : F)
    (hc : ord F c = ((-(d : ℤ)) : WithTop ℤ))
    (x : A.Eˣ) (hx : (x : A.E) = A.β + algebraMap F A.E c)
    (v : A.Eˣ) (hv : (v : A.E) = if 3 * d < m then 1 + algebraMap F A.E c / A.β
      else 1 + A.β / algebraMap F A.E c) :
    ∃ q : A.E, q ∈ lattice A.E (-((h : ℤ) + d)) ∧
      (∀ y : A.E, y ∈ lattice A.E (statDepth m h d : ℤ) →
        (ψₑ).character (q * y) = ψ.character (c * Algebra.norm F y)) ∧
      ((ψₑ).character (-(q ^ 2 / (2 * (x : A.E)))) : ℂ) = (k v : ℂ) := by
  letI := A.char_zero
  letI := A.residue_three p₃
  letI := residueFieldFintype A.E
  have hunique (l : ContinuousQuasiChar A.E) (hl : A.IsCorrection ψ hψ h a l) : k = l :=
    Canonical.unique hk hl
  obtain ⟨e, he, h3F, h3E, _, hP, hcond, _⟩ := hk
  have hae := (map_ne_zero_iff _ A.resEquiv.injective).mpr ha
  obtain ⟨hprec, ρ, hρ, _, _, W, D, _, _, q, hnorm, _, _, _, _, _, _, hW, _, hD,
      _, _, _, _, _, _, _, hq, hdual, hn', hkprec, hH, hHord, u, hu, hphase⟩ :=
    exists_normalized_cubic_stationary_phase_eq_actual_kappa
      F A.E A.degree A.res p₃ e he h3F h3E h m d (by omega) hm.ge (by omega) hp
      (basePsi F ψ hψ) (basePsi_ne_one F ψ hψ) standardPsi0 hP ψ hψ
      (basePsi_normalization F ψ hψ) ψₑ hcond rfl A.pi A.uniformizer hdiff _ hae c hc
      A.resEquiv (commonResidue_apply F A.E A.degree A.res) (A.compatible_standard ψ hψ hψ₀)
  let l := continuousKappa A.E (3 * e) (by omega) h3E A.pi A.uniformizer
    (absoluteTraceAddCharThreeUnits (ResidueField A.E) standardPsi0)
    (actualNegativeCorrectionCoefficient (m : ℤ) (A.resEquiv a)
      (residueLaurentTransport A.resEquiv (dilateLaurentThree W)) D)
    (3 * h - m) hn' hkprec hH hHord
  have hkl : k = l :=
    hunique l ⟨e, he, h3F, h3E, hprec, hP, hcond, ρ, hρ, W, D, hnorm, hW, hD,
      hn', hkprec, hH, hHord, rfl⟩
  have hvu : v = (((unitGroupMulEquivRingOfIntegers A.E).symm u : unitGroup A.E) : A.Eˣ) := by
    apply Units.ext
    rw [hv, A.beta_eq p₃ a hn]
    exact hu.symm
  refine ⟨q, hq, hdual, ?_⟩
  rw [hx, A.beta_eq p₃ a hn, hkl, hvu]
  exact hphase

/-- The stationary additive phase is the canonical correction evaluated
on the principal factor itself. The formula covers both relative depths
and the zero linearization coefficient. -/
theorem boundary_stationary_phase (d : ℕ) (c : F)
    (hc : (d = 0 ∧ c = 0) ∨ (0 < d ∧ ord F c = ((-(d : ℤ)) : WithTop ℤ)))
    (x : A.Eˣ) (hx : (x : A.E) = A.β + algebraMap F A.E c)
    (q : A.E) (hq : q ∈ lattice A.E (-((h : ℤ) + d)))
    (hdual : ∀ y : A.E, y ∈ lattice A.E (statDepth m h d : ℤ) →
      (ψₑ).character (q * y) = ψ.character (c * Algebra.norm F y))
    (v : A.Eˣ) (hv : (v : A.E) = if 3 * d < m then 1 + algebraMap F A.E c / A.β
      else 1 + A.β / algebraMap F A.E c) :
    ((ψₑ).character (-(q ^ 2 / (2 * (x : A.E)))) : ℂ) = (k v : ℂ) := by
  letI := A.residue_three p₃
  have hcond := CubicTraceImage.traceAddCharData_conductor F A.E A.degree A.res h A.pi
    A.uniformizer hdiff ψ hψ
  have hxord : ord A.E (x : A.E) = ((-(S m d : ℤ) : ℤ) : WithTop ℤ) := by
    rw [hx]
    rcases hc with ⟨hd, hzero⟩ | ⟨_, ho⟩
    · simpa [hd, hzero, S] using A.order
    · exact StationaryActualDenominatorCompletion.actualStationaryXnu_order F A.E m d hp
        (ramification_three F A.E A.degree A.res) A.β c A.order ho
  have hj : (statDepth m h d : ℤ) ≤ (S m d : ℤ) - h - d := by
    have hd := (stationary_basic (d := d) (by omega : 0 < m) (by omega : 0 < h) hm.ge hp).1
    have hj' : statDepth m h d ≤ kstar m h d := Nat.min_le_left _ _
    unfold nstar at hd
    unfold kstar at hj'
    omega
  have replace_q (q' : A.E) (hq' : q' ∈ lattice A.E (-((h : ℤ) + d)))
      (hd' : ∀ y : A.E, y ∈ lattice A.E (statDepth m h d : ℤ) →
        (ψₑ).character (q' * y) = ψ.character (c * Algebra.norm F y)) :=
    negative_quadratic_phase_eq_of_pairing_agreement A.E ψₑ h d (S m d) (statDepth m h d)
      hcond q' q (x : A.E) hq' hq (fun y hy => (hdual y hy).trans (hd' y hy).symm)
      hxord (ord_two_eq_zero_of_residue_char_three A.E) hj
  rcases hc with ⟨_, rfl⟩ | ⟨_, ho⟩
  · have hv1 : v = 1 := by
      apply Units.ext
      simp [hv]
    rw [replace_q 0 (zero_mem _) (by intros; simp), hv1]
    simp
  · obtain ⟨q', hq', hd', hphase⟩ := A.boundary_stationary_witness ψ hψ hψ₀ h hm hp
      hdiff a ha hn k hk d c ho x hx v hv
    rw [replace_q q' hq' hd']
    exact hphase

end GL3LLC.CubicParameter
