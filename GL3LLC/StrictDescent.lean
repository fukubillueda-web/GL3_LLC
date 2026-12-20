import GL3LLC.ClassicalPerturbation
import GL3LLC.StrictCorrectionStability
import GL3LLC.StrictResidueCharacter
import GL3LLC.StrictThetaTransport
import GL3LLC.StrictPhaseTransport
import GL3LLC.StrictDiscrepancy
import GL3LLC.FieldLayerDual

/-!
# Descent of the strict normalized character identity

For each new depth the error on the residue layer is a character.
Correct the parameter by a trace-dual matrix, then compare both the
simple character and the actual stationary correction in the common
chain order. The parameter field is allowed to change at each step.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.CubicParameter

open GodementJacquet CubicIwahoriBasis Section17IwahoriPowers
open AutomorphicCubic CubicResidueData StrictCubicKappa
open ResidualCharThree ArtinTraceCharacter CubicStationaryArithmetic

variable {F : Type} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharP (ResidueField F) 3]
  {m : ℕ} (A : CubicParameter F m)
  (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1) (hψ₀ : NormalizedPsi F ψ)
  (hp : ¬ 3 ∣ m) (w : ℕ) (hdiff : A.HasDifferent w)
  (hmw : 2*w < m) (hm3w : m < 3*w)
  (a : ResidueField F) (ha : a ≠ 0) (hn : A.Normalized a)
  (k : ContinuousQuasiChar A.E)

local notation "p₃" => (ringChar.eq (ResidueField F) 3)

abbrev IsCorrection :=
  A.Corrector ψ hψ p₃ w a standardPsi0 k

omit [CharZero F] in
include hψ₀ in
theorem compatible_standard :
    letI := A.residue_three p₃
    ∀ z, absoluteTraceAddCharThree (ResidueField A.E) standardPsi0
      (A.resEquiv z) = basePsi F ψ hψ z := by
  letI := A.residue_three p₃
  exact strict_compatibility F A.E A.degree A.res ψ hψ hψ₀

open StationaryNormalizedCubicKappa in
include hψ₀ hp hdiff hm3w ha in
set_option maxHeartbeats 1600000 in
theorem exists_corrector_at (hweak : 2*w ≤ m) : ∃ k : ContinuousQuasiChar A.E, A.IsCorrection ψ hψ w a k := by
  letI := A.char_zero
  letI := A.residue_three p₃
  letI := residueFieldFintype A.E
  have hcompat := A.compatible_standard ψ hψ hψ₀
  have hP : absoluteTraceAddCharThree (ResidueField A.E) standardPsi0 ≠ 1 := by
    intro h
    apply basePsi_ne_one F ψ hψ
    ext z
    rw [← hcompat, h]
    rfl
  obtain ⟨e, d, h3F, hd, _, hbound, _⟩ :=
    CubicDifferent.cubic_different_norm_depth F A.E A.degree A.res p₃ (by norm_num)
      A.pi A.uniformizer
  have hwd : d = (w : ℤ) + 2 := WithTop.coe_injective (hd.symm.trans hdiff)
  have he : 0 < e := by omega
  have h3E : ord A.E (3 : A.E) = ((3 * e : ℤ) : WithTop ℤ) := by
    have h := ord_algebraMap F A.E (3 : F)
    rw [map_ofNat, h3F, ramification_three F A.E A.degree A.res, ← WithTop.coe_nsmul] at h
    simpa [nsmul_eq_mul] using h
  have hcond := CubicTraceImage.traceAddCharData_conductor F A.E A.degree A.res w A.pi
    A.uniformizer hdiff ψ hψ
  have hae := (map_ne_zero_iff _ A.resEquiv.injective).mpr ha
  obtain ⟨hr, p, hu, _, _, W, X, _, _, _, hnorm, _, _, _, _, _, _, hW, _, hX,
      _, _, _, _, _, _, _, _, _, hn', ht, hH, ho, _, _, _⟩ :=
    exists_normalized_cubic_stationary_phase_eq_actual_kappa
      F A.E A.degree A.res p₃ e he h3F h3E w m 0 (by omega) hweak hm3w hp
      (basePsi F ψ hψ) (basePsi_ne_one F ψ hψ) standardPsi0 hP ψ hψ
      (basePsi_normalization F ψ hψ) (traceAddCharData F A.E ψ) hcond rfl A.pi A.uniformizer
      hdiff _ hae 1 (by simp) A.resEquiv (commonResidue_apply F A.E A.degree A.res) hcompat
  exact ⟨_, e, he, h3F, h3E, hr, hP, hcond, p, hu, W, X, hnorm, hW, hX, hn', ht, hH, ho, rfl⟩

include hψ₀ hp hdiff hmw hm3w ha in
theorem exists_corrector : ∃ k : ContinuousQuasiChar A.E, A.IsCorrection ψ hψ w a k :=
  A.exists_corrector_at ψ hψ hψ₀ hp w hdiff hm3w a ha hmw.le

omit [CharZero F] [CharP (ResidueField F) 3] in
/-- The equation on the given layer, before extracting the inducing character. -/
def Corrected (j : ℕ) : Prop :=
  ∀ u : A.Eˣ, u ∈ unitFiltration A.E j → ∀ hu : u ∈ unitFiltration A.E 1,
    A.PrincipalValue u hu * k u =
      ψ.character (Algebra.trace F A.E (A.β * ((u:A.E) - 1 - ((u:A.E) - 1)^2 / 2)))

variable (hs : A.IsSimple ψ) (hk : A.IsCorrection ψ hψ w a k)

include hmw hs hk in
theorem corrected_start : A.Corrected ψ k (m/2+1) := by
  have hchar := A.residue_three p₃
  intro u hu hu'
  have he := (IwahoriPlaneField.embUnit_mem_U_iff F A.E A.degree A.res A.pi A.uniformizer
    (m/2+1) (by omega) u).mpr hu
  have hθ : A.PrincipalValue u hu' =
      ψ.character (Algebra.trace F A.E (A.β * ((u:A.E) - 1))) := by
    rw [← trace_emb F A.E A.degree A.res A.pi A.uniformizer, map_mul, map_sub, map_one]
    exact hs _ he
  have hx := (mem_unitFiltration_succ_iff_sub_mem_lattice A.E (m/2) u).mp hu
  have h2 : ord A.E (2:A.E) = 0 :=
    ord_natCast_eq_zero_of_lt_residueCharacteristic A.E (by norm_num)
      (by rw [show residueCharacteristic A.E = 3 from ringChar.eq _ 3]; norm_num)
  have hz : ψ.character (-(Algebra.trace F A.E (A.β * (((u:A.E) - 1)^2 / 2)))) = 1 := by
    apply (ψ.trivialOnLattice_iff 1).mpr (by omega)
    apply neg_mem_lattice F
    apply CubicWildDifferent.trace_integral F A.E A.degree A.res p₃ A.pi A.uniformizer
    have hb : A.β ∈ lattice A.E (-(m:ℤ)) := (mem_lattice A.E).mpr A.order.ge
    rw [← mul_div_assoc, div_mem_lattice_iff A.E 2 _ 0 0 h2, pow_two]
    exact lattice_antitone A.E (by omega)
      (mul_mem_lattice A.E hb (mul_mem_lattice A.E hx hx))
  rw [hθ, A.corrector_trivial ψ hψ p₃ w a standardPsi0 k hk _ (by omega) u hu,
    mul_sub A.β ((u:A.E)-1), map_sub, sub_eq_add_neg _ (Algebra.trace _ _ _),
    ContinuousAddChar.map_add_eq_mul, hz]

include hψ hdiff in
theorem layer_matrix (hw : m - w < 3 * jmin m w) (j : ℕ) (hj : jmin m w ≤ j) (ht : A.Corrected ψ k (j+1)) :
    ∃ Z : Mat F, InIwahoriPower F (-(j:ℤ)) Z ∧
      ∀ u : A.Eˣ, u ∈ unitFiltration A.E j → ∀ hu : u ∈ unitFiltration A.E 1,
        A.PrincipalValue u hu * k u =
          ψ.character (Algebra.trace F A.E (A.β * ((u:A.E)-1-((u:A.E)-1)^2/2))) *
          ψ.character (Z * A.embed ((u:A.E)-1)).trace := by
  obtain ⟨c, hc⟩ := A.quadratic_discrepancy ψ hψ p₃ w hdiff hw k j hj
  have hj' : 0 < j := by unfold jmin at hj hw; omega
  have htriv (u : unitFiltration A.E j) (hu : u.val ∈ unitFiltration A.E (j+1)) : c u = 1 := by
    have hu' := unitFiltration_antitone A.E hj' u.property
    have h := hc u hu'
    rw [ht u.val hu hu'] at h
    exact mul_right_cancel (h.trans (one_mul _).symm)
  obtain ⟨Z, hz, he⟩ := FieldLayerDual.exists_matrix F A.E A.degree A.res A.pi A.uniformizer
    ψ hψ j hj' c htriv
  refine ⟨Z, hz, ?_⟩
  intro u hu hu'
  have h := hc ⟨u, hu⟩ hu'
  rw [he, mul_comm] at h
  exact h.symm

include hψ hdiff hmw in
theorem discrepancy_matrix (j : ℕ) (hj : jmin m w ≤ j) (ht : A.Corrected ψ k (j+1)) :
    ∃ Z : Mat F, InIwahoriPower F (-(j:ℤ)) Z ∧
      ∀ u : A.Eˣ, u ∈ unitFiltration A.E j → ∀ hu : u ∈ unitFiltration A.E 1,
        A.PrincipalValue u hu * k u =
          ψ.character (Algebra.trace F A.E (A.β * ((u:A.E)-1-((u:A.E)-1)^2/2))) *
          ψ.character (Z * A.embed ((u:A.E)-1)).trace :=
  A.layer_matrix ψ hψ w hdiff k (by unfold jmin; omega) j hj ht

include hψ₀ hp hs hk in
set_option maxHeartbeats 2000000 in
/-- Transport of one corrected layer. The precision needed for the
comparison is w < m − j, which also holds in the boundary descent. -/
theorem transport_corrected (hweak : 2*w ≤ m) (j : ℕ) (hj' : 0 < j)
    (hjm : j ≤ m/2) (hl : w < m-j) (Z : Mat F) (hz : InIwahoriPower F (-(j:ℤ)) Z)
    (hZ : ∀ u : A.Eˣ, u ∈ unitFiltration A.E j → ∀ hu : u ∈ unitFiltration A.E 1,
        A.PrincipalValue u hu * k u =
          ψ.character (Algebra.trace F A.E (A.β * ((u:A.E)-1-((u:A.E)-1)^2/2))) *
          ψ.character (Z * A.embed ((u:A.E)-1)).trace)
    (D : CubicParameter F m) (g : Group3 F) (hAD : A.SameAt D g)
    (he : D.embedAt g D.β = A.matrix + Z)
    (hc : InIwahoriPower F ((m:ℤ)-j+1) (A.embed (A.pi:A.E) - D.embedAt g (D.pi:D.E)))
    (k' : ContinuousQuasiChar D.E) (hk' : D.IsCorrection ψ hψ w a k') :
    D.Corrected ψ k' j := by
  intro v hv hv'
  have hx : (v:D.E) - 1 ∈ lattice D.E (j:ℤ) := by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj'.ne'
    exact (mem_unitFiltration_succ_iff_sub_mem_lattice D.E i v).mp hv
  have hsub : InIwahoriPower F ((m:ℤ)-j-m) (D.embedAt g D.β - A.matrix) := by
    rwa [he, add_sub_cancel_left, show (m:ℤ)-j-m = -(j:ℤ) by omega]
  obtain ⟨y, hy, hclose⟩ := StrictLayerTransfer.transfer F D.E A.E D.degree D.res
    (D.embedAt g) A.embed hAD.layer A.layer m hp D.β A.β D.order A.order ((m:ℤ)-j)
    (by omega) hsub j _ hx
  rw [sub_add_cancel] at hclose
  let u := (positiveUnitOfLattice A.E hj' ⟨y, hy⟩).val
  have hu : u ∈ unitFiltration A.E j := (positiveUnitOfLattice A.E hj' ⟨y, hy⟩).property
  have hy' : (u:A.E) - 1 = y := by
    rw [show (u:A.E) = 1 + y from coe_positiveUnitOfLattice A.E hj' ⟨y,hy⟩, add_sub_cancel_left]
  rw [← hy'] at hy hclose
  have huv : InIwahoriPower F (((3*w-m:ℕ):ℤ)+1)
      (A.embed (u:A.E) - D.embedAt g (v:D.E)) := by
    rw [map_sub, map_sub, map_one, map_one, sub_sub_sub_cancel_right] at hclose
    exact inIwahoriPower_antitone F (by omega)
      (by simpa only [neg_sub] using IwahoriUnits.neg_mem F hclose :
        InIwahoriPower F (m:ℤ) (A.embed (u:A.E) - D.embedAt g (v:D.E)))
  have hkappa := A.corrector_agreement D g hAD.layer ψ hψ p₃ w a standardPsi0
    k k' hk hk' (A.compatible_standard ψ hψ hψ₀) (D.compatible_standard ψ hψ hψ₀)
    j hj' hweak hl hc u v hu hv huv
  have hθ := A.theta_transport D ψ hψ (by omega) hs g hAD j hj' u v hu hv hclose
  have hphase := A.strict_phase_transport D ψ hψ p₃ g hAD j hj' hjm Z hz he _ _ hx hy hclose
  rw [hphase, hθ, ← hkappa, ← hZ u hu (unitFiltration_antitone A.E hj' hu)]
  ac_rfl

include hψ₀ hp hdiff hmw hm3w ha hn hs hk in
set_option maxHeartbeats 2000000 in
/-- One descent step, including the trace-dual error correction and
transport to the changed field of the same simple character. -/
theorem correct_one_layer (j : ℕ) (hj : jmin m w ≤ j) (hjm : j ≤ m / 2)
    (ht : A.Corrected ψ k (j+1)) :
    ∃ (D : CubicParameter F m) (k' : ContinuousQuasiChar D.E),
      A.Same D ∧ D.IsSimple ψ ∧ D.HasDifferent w ∧ D.Normalized a ∧
      D.IsCorrection ψ hψ w a k' ∧ D.Corrected ψ k' j := by
  have hj' : 0 < j := by unfold jmin at hj; omega
  obtain ⟨Z, hz, hZ⟩ := A.discrepancy_matrix ψ hψ w hdiff hmw k j hj ht
  obtain ⟨D, g, hAD, hsD, hdD, hnD, he, hc⟩ :=
    A.perturb_normalized ψ hψ p₃ hp hs w hdiff hmw a ha hn j hjm Z hz
  obtain ⟨k', hk'⟩ := D.exists_corrector ψ hψ hψ₀ hp w hdD hmw hm3w a ha
  refine ⟨D, k', ⟨g, hAD⟩, hsD, hdD, hnD, hk', ?_⟩
  exact A.transport_corrected ψ hψ hψ₀ hp w a k hs hk hmw.le j hj' hjm (by omega)
    Z hz hZ D g hAD he hc k' hk'

include hψ₀ hp hdiff hmw hm3w hs in
/-- Lemma strict-normalization through the final required depth. -/
theorem corrected_normal_form :
    ∃ (D : CubicParameter F m) (b : ResidueField F) (k' : ContinuousQuasiChar D.E),
      b ≠ 0 ∧ A.Same D ∧ D.IsSimple ψ ∧ D.HasDifferent w ∧ D.Normalized b ∧
      D.IsCorrection ψ hψ w b k' ∧ D.Corrected ψ k' (jmin m w) := by
  obtain ⟨B, b, hb, hAB, hsB, hdB, hnB⟩ := A.initial_normalization ψ hψ p₃ hp hs w hdiff
  obtain ⟨kB, hkB⟩ := B.exists_corrector ψ hψ hψ₀ hp w hdB hmw hm3w b hb
  let P (j : ℕ) := ∃ (D : CubicParameter F m) (k' : ContinuousQuasiChar D.E),
    A.Same D ∧ D.IsSimple ψ ∧ D.HasDifferent w ∧ D.Normalized b ∧
    D.IsCorrection ψ hψ w b k' ∧ D.Corrected ψ k' j
  have hstart : P (m/2+1) :=
    ⟨B, kB, hAB, hsB, hdB, hnB, hkB, B.corrected_start ψ hψ w hmw b kB hsB hkB⟩
  have hfinish : P (jmin m w) := by
    refine Nat.decreasingInduction' (P := P) ?_ (by unfold jmin; omega) hstart
    intro j hjm hj h
    obtain ⟨D, kD, hAD, hsD, hdD, hnD, hkD, ht⟩ := h
    obtain ⟨C, kC, hDC, h'⟩ := D.correct_one_layer ψ hψ hψ₀ hp w hdD hmw hm3w
      b hb hnD kD hsD hkD j hj (by omega) ht
    exact ⟨C, kC, A.same_trans D C hAD hDC, h'⟩
  obtain ⟨D, k', h⟩ := hfinish
  exact ⟨D, b, k', hb, h⟩

end GL3LLC.CubicParameter
