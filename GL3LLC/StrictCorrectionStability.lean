import GL3LLC.StrictMatrixJets
import GL3LLC.StrictJetStability
import GL3LLC.StrictPrincipalTransport

/-!
# Stability of the actual strict correction

At depth j only coefficients of indices satisfying 3i ≤ 3w−m−j
are required. Compare those coefficients via determinants and traces,
then evaluate on principal digits and remove them one at a time.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.CubicParameter

open GodementJacquet CubicIwahoriBasis Section17IwahoriPowers
open CubicResidueData StationaryFieldFormalEvaluation StrictCubicKappa
open StationaryCanonicalCharacterNormalization StationaryCanonicalFormalData
open ResidualCharThree ArtinTraceCharacter CubicStationaryArithmetic

variable {F : Type} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {m : ℕ} (A D : CubicParameter F m)
  (g : Group3 F) (hAD : ∀ r x, InIwahoriPower F r (D.embedAt g x) ↔ x ∈ lattice D.E r)
  (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1) (hchar : residueCharacteristic F = 3)
  (w : ℕ) (a : ResidueField F) (ψ₀ : FiniteAddChar (ZMod 3))

noncomputable abbrev resEquiv := commonResidue F A.E A.degree A.res

def Corrector (k : ContinuousQuasiChar A.E) : Prop :=
  letI := A.char_zero
  letI := A.residue_three hchar
  Canonical F A.E A.degree A.res w m ψ₀ ψ hψ A.pi A.uniformizer (A.resEquiv a) k

def Compatible : Prop :=
  letI := A.residue_three hchar
  ∀ z : ResidueField F, absoluteTraceAddCharThree (ResidueField A.E) ψ₀
      (A.resEquiv z) = basePsi F ψ hψ z

variable (k : ContinuousQuasiChar A.E) (k' : ContinuousQuasiChar D.E)
  (hk : A.Corrector ψ hψ hchar w a ψ₀ k) (hk' : D.Corrector ψ hψ hchar w a ψ₀ k')
  (hA : A.Compatible ψ hψ hchar ψ₀) (hD : D.Compatible ψ hψ hchar ψ₀)
  (j : ℕ) (hj : 0 < j) (hmw : 2*w ≤ m) (hl : w < m-j)
  (hc : InIwahoriPower F ((m:ℤ)-j+1)
    (A.embed (A.pi : A.E) - D.embedAt g (D.pi : D.E)))

include hk in
theorem corrector_trivial (b : ℕ) (hb : 3*w-m < b) :
    ∀ u ∈ unitFiltration A.E b, k u = 1 := by
  letI := A.char_zero
  letI := A.residue_three hchar
  exact Canonical.trivial hk b hb

include hk hk' hA hD hAD hj hmw hl hc

set_option maxHeartbeats 2600000 in
private theorem digit_agreement (t : ℕ) (ht : j ≤ t) (z : ResidueField F)
    (u : A.Eˣ) (v : D.Eˣ)
    (hu : (u : A.E) = 1 + algebraMap F A.E (teichmuller F z : F) * (A.pi : A.E)^t)
    (hv : (v : D.E) = 1 + algebraMap F D.E (teichmuller F z : F) * (D.pi : D.E)^t) :
    k u = k' v := by
  letI := A.char_zero
  letI := D.char_zero
  letI := A.residue_three hchar
  letI := D.residue_three hchar
  obtain ⟨e, he, h3, h3A, hp, hP, ha, p, hu', W, X, hpn, rfl, rfl, hn, hn', hH, ho, rfl⟩ := hk
  obtain ⟨f, hf, h3', h3D, hq, hQ, hd, q, hv', Y, Z, hqn, rfl, rfl, hnD, hnD', hH', ho', rfl⟩ := hk'
  have hef : e = f := WithTop.coe_injective (h3.symm.trans h3')
  subst f
  let R := corrR m w
  let P := absoluteTraceAddCharThree (ResidueField A.E) ψ₀
  let Q := absoluteTraceAddCharThree (ResidueField D.E) ψ₀
  let C := canonicalBaseJetAtRadius F e he h3 R hp (basePsi F ψ hψ) (basePsi_ne_one F ψ hψ)
    ψ hψ p hu'
  let C' := canonicalBaseJetAtRadius F e he h3 R hp (basePsi F ψ hψ) (basePsi_ne_one F ψ hψ)
    ψ hψ q hv'
  let X := canonicalExtensionJet A.E e he h3A w R hp P hP (traceAddCharData F A.E ψ)
    ha A.pi A.uniformizer
  let Y := canonicalExtensionJet D.E e he h3D w R hp Q hQ (traceAddCharData F D.E ψ)
    hd D.pi D.uniformizer
  have hC : C 0 ≠ 0 := by
    have h := canonicalBaseJetAtRadius_zero_eq_one F e he h3 R hp (basePsi F ψ hψ)
      (basePsi_ne_one F ψ hψ) ψ hψ p hu' (basePsi_normalization F ψ hψ)
    exact fun hz => one_ne_zero (h.symm.trans hz)
  have hC' : C' 0 ≠ 0 := by
    have h := canonicalBaseJetAtRadius_zero_eq_one F e he h3 R hp (basePsi F ψ hψ)
      (basePsi_ne_one F ψ hψ) ψ hψ q hv' (basePsi_normalization F ψ hψ)
    exact fun hz => one_ne_zero (h.symm.trans hz)
  have hX : X 0 ≠ 0 := canonicalExtensionJet_zero_ne_zero A.E e he h3A w R hp P hP
    (traceAddCharData F A.E ψ) ha A.pi A.uniformizer
  have hY : Y 0 ≠ 0 := canonicalExtensionJet_zero_ne_zero D.E e he h3D w R hp Q hQ
    (traceAddCharData F D.E ψ) hd D.pi D.uniformizer
  have hPQ (b : ResidueField F) :
      absoluteTraceAddCharThreeUnits (ResidueField A.E) ψ₀ (A.resEquiv b) =
        absoluteTraceAddCharThreeUnits (ResidueField D.E) ψ₀ (D.resEquiv b) :=
    Units.ext ((hA b).trans (hD b).symm)
  rw [A.teich_base hchar] at hu
  rw [D.teich_base hchar] at hv
  rw [continuousKappa_principal _ _ _ _ _ _ _ _ _ _ _ _ _ t (by omega) _ u hu,
      continuousKappa_principal _ _ _ _ _ _ _ _ _ _ _ _ _ t (by omega) _ v hv]
  refine StrictJetStability.principal_eq A.resEquiv D.resEquiv _ _ hPQ m w j
    (by omega) R a C C' X Y hC hC' hX hY ?_ ?_ z t (by omega)
  · intro i hi
    exact A.base_close D g hAD ((m:ℤ)-j) hc ψ hψ e he h3 R hp p q hu' hv'
      hpn hqn i (by omega)
  · intro i hi
    have htrace := A.trace_close D g hAD ((m:ℤ)-j) hc (-((w:ℤ)+i.val)) (by omega)
    exact extensionJet_eq_of_trace_sub_mem F A.E D.E A.degree A.res D.degree D.res e he h3A
      h3D w R hp ψ hψ P hP Q hQ hA hD ha hd A.pi A.uniformizer D.pi D.uniformizer i htrace

/-- The matrix congruence form of lem:strict-kappa-stability. The units
need only agree in the common Iwahori quotient at precision nκ+1. -/
theorem corrector_agreement (u : A.Eˣ) (v : D.Eˣ)
    (hu : u ∈ unitFiltration A.E j) (hv : v ∈ unitFiltration D.E j)
    (huv : InIwahoriPower F (((3*w-m : ℕ):ℤ)+1)
      (A.embed (u:A.E) - D.embedAt g (v:D.E))) :
    k u = k' v := by
  have hpow (r : ℕ) (hr : j ≤ r) : InIwahoriPower F (((3*w-m : ℕ):ℤ)+1)
      (A.embed ((A.pi : A.E)^r) - D.embedAt g ((D.pi : D.E)^r)) := by
    have hc' := A.zpow_close D g hAD ((m:ℤ)-j) hc r
    rw [zpow_natCast, zpow_natCast] at hc'
    exact inIwahoriPower_antitone F (by omega) hc'
  refine StrictPrincipalTransport.transport F A.E D.E A.degree A.res A.embed (D.embedAt g)
    A.layer hAD (A.pi:A.E) (D.pi:D.E) A.uniformizer D.uniformizer
    (3*w-m) j hj hpow k k'
    (A.corrector_trivial ψ hψ hchar w a ψ₀ k hk _ (by omega))
    (D.corrector_trivial ψ hψ hchar w a ψ₀ k' hk' _ (by omega)) ?_ u v hu hv huv
  intro t ht _ z
  exact A.digit_agreement D g hAD ψ hψ hchar w a ψ₀ k k' hk hk' hA hD j hj hmw hl hc t ht z

end GL3LLC.CubicParameter
