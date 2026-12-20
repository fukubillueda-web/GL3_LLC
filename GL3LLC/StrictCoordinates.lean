import GL3LLC.CubicRebase
import GL3LLC.StrictLayerTransfer
import GL3LLC.StrictBetaNormalization
import GL3LLC.StrictMatrixUniformizer

/-!
# Uniformizers for varying strict cubic parameters

All comparisons take place in one matrix order. The leading digit
lies in the residue field of the base, and is lifted to both fields
by the same scalar. Principal roots are taken at the full precision
of the parameter change.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.CubicParameter

open AutomorphicCubic GodementJacquet CubicIwahoriBasis Section17IwahoriPowers
open IwahoriUnits Section17StratumConjugation CubicResidueData LocalCorrectionCharacter
open CubicTwistResidue StrictMatrixUniformizer

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {m : ℕ} (A D : CubicParameter F m)
  (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1) (hchar : residueCharacteristic F = 3)
  (hp : ¬ 3 ∣ m) (hs : A.IsSimple ψ)

noncomputable abbrev embedAt (g : Group3 F) :=
  conjugatedEmbedding F g⁻¹ A.embed

@[simp] theorem embedAt_apply (g : Group3 F) (x : A.E) :
    A.embedAt g x = g.val * A.embed x * (g⁻¹).val := by
  simp [embedAt, conjugatedEmbedding_apply]

theorem SameAt.layer {A D : CubicParameter F m} {g : Group3 F}
    (hsame : A.SameAt D g) (r : ℤ) (x : D.E) :
    InIwahoriPower F r (D.embedAt g x) ↔ x ∈ lattice D.E r := by
  rw [embedAt_apply, ← hsame.1, D.layer]

theorem SameAt.trans {A D B : CubicParameter F m} {g h : Group3 F}
    (ha : A.SameAt D g) (hd : D.SameAt B h) : A.SameAt B (g*h) := by
  refine ⟨?_, ?_, ?_⟩
  · intro r X
    rw [hd.1 r X, ha.1 r (h.val * X * (h⁻¹).val), mul_inv_rev, Units.val_mul, Units.val_mul]
    simp only [mul_assoc]
  · intro x
    rw [hd.2.1 x, ha.2.1 (h*x*h⁻¹), mul_inv_rev]
    simp only [mul_assoc]
  · intro x hx hx'
    have hD := (hd.2.1 x).mp hx
    rw [hd.2.2 x hx hD, ha.2.2 _ hD ((ha.2.1 _).mp hD)]
    exact congrArg A.θ (Subtype.ext (by simp only [mul_inv_rev, mul_assoc]))

include hchar in
theorem residue_three : CharP (ResidueField A.E) 3 := by
  let e := commonResidue F A.E A.degree A.res
  have hF : CharP (ResidueField F) 3 := by
    rw [← hchar]
    exact ringChar.charP _
  constructor
  intro n
  rw [← map_natCast e n, map_eq_zero_iff e e.injective, CharP.cast_eq_zero_iff _ 3]

theorem char_zero [CharZero F] : CharZero A.E := by
  constructor
  intro u v huv
  apply Nat.cast_injective (R := F)
  apply (algebraMap F A.E).injective
  simpa only [map_natCast] using huv

def Normalized (a : ResidueField F) : Prop :=
  A.β * (A.pi : A.E)^m = algebraMap F A.E (teichmuller F a : F)

variable [CharZero F]

include hchar in
theorem teich_base (a : ResidueField F) :
    algebraMap F A.E (teichmuller F a : F) =
      (teichmuller A.E (commonResidue F A.E A.degree A.res a) : A.E) := by
  letI := A.char_zero
  rw [commonResidue_apply]
  have heq := teichmuller_algebraMap_eq_of_residue_char_three F A.E A.res (A.residue_three hchar) a
  simpa using congrArg (fun x : ringOfIntegers A.E => (x : A.E)) heq

include hchar in
theorem beta_eq (a : ResidueField F) (hn : A.Normalized a) :
    A.β = (teichmuller A.E (commonResidue F A.E A.degree A.res a) : A.E) *
      (A.pi : A.E) ^ (-(m : ℤ)) := by
  rw [← A.teich_base hchar, ← show A.β * (A.pi : A.E)^m = _ from hn,
    zpow_neg, zpow_natCast, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ A.uniformizer.ne_zero),
    mul_one]

include hchar hp in
theorem choose_uniformizer (p : ringOfIntegers A.E)
    (hu : (ValuativeRel.valuation A.E).IsUniformizer (p : A.E))
    (a : ResidueField F) (ha : a ≠ 0) (l : ℤ) (hl : 0 < l)
    (he : A.β * (p : A.E)^m - algebraMap F A.E (teichmuller F a : F) ∈ lattice A.E l) :
    ∃ q : ringOfIntegers A.E, (ValuativeRel.valuation A.E).IsUniformizer (q : A.E) ∧
      (q : A.E) - (p : A.E) ∈ lattice A.E (l+1) ∧
      A.β * (q : A.E)^m = algebraMap F A.E (teichmuller F a : F) := by
  letI := A.char_zero
  letI := A.residue_three hchar
  rw [A.teich_base hchar] at he ⊢
  obtain ⟨q, hq, hqp, hb⟩ := StrictBetaNormalization.normalize_at_depth A.E
    (ringChar.eq _ 3) m hp A.β A.order p hu _ ((map_ne_zero_iff _ (commonResidue F A.E A.degree A.res).injective).mpr ha)
    l hl he
  refine ⟨q, hq, hqp, ?_⟩
  rw [hb, zpow_neg, zpow_natCast, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hq.ne_zero),
    mul_one]

include hψ hchar hp hs in
theorem normalization_at (w : ℕ) (hdiff : A.HasDifferent w) :
    ∃ (B : CubicParameter F m) (a : ResidueField F) (g : Group3 F), a ≠ 0 ∧ A.SameAt B g ∧
      B.IsSimple ψ ∧ B.HasDifferent w ∧ B.Normalized a ∧ B.embedAt g B.β = A.matrix := by
  let u := leadingUnit A.E A.pi A.uniformizer m A.β A.order
  have hu : residueMap A.E u ≠ 0 := by
    rw [Ne, residueMap_eq_zero_iff, mem_lattice]
    change ¬ ((1 : ℤ) : WithTop ℤ) ≤ ord A.E (A.β * (A.pi : A.E)^m)
    rw [ord_mul, A.order, ord_pow, ord_uniformizer A.E A.uniformizer]
    norm_cast
    simp
  let e := commonResidue F A.E A.degree A.res
  let a := e.symm (residueMap A.E u)
  have ha : a ≠ 0 := (map_ne_zero_iff _ e.symm.injective).mpr hu
  have he : A.β * (A.pi : A.E)^m - algebraMap F A.E (teichmuller F a : F) ∈ lattice A.E 1 := by
    rw [A.teich_base hchar]
    apply (residueMap_eq_zero_iff A.E (u - teichmuller A.E (e a))).mp
    rw [map_sub, residueMap_teichmuller, show e a = residueMap A.E u from e.apply_symm_apply _, sub_self]
  obtain ⟨q, hq, _, hn⟩ := A.choose_uniformizer hchar hp A.pi A.uniformizer a ha 1 (by omega) he
  obtain ⟨g, hl, hc, hh⟩ := A.basis_change q hq
  obtain ⟨ha', hs'⟩ := A.rebase_spec ψ q hq hs g hl hc hh
  refine ⟨A.rebase q hq g hh, a, g, ha, ha', hs', A.different_at ψ hψ hchar q hq w hdiff, hn, ?_⟩
  rw [embedAt_apply]
  exact hc A.β

include hψ hchar hp hs in
theorem initial_normalization (w : ℕ) (hdiff : A.HasDifferent w) :
    ∃ (B : CubicParameter F m) (a : ResidueField F), a ≠ 0 ∧ A.Same B ∧
      B.IsSimple ψ ∧ B.HasDifferent w ∧ B.Normalized a := by
  obtain ⟨B,a,g,ha,hAB,hs',hd,hn,_⟩ := A.normalization_at ψ hψ hchar hp hs w hdiff
  exact ⟨B,a,ha,⟨g,hAB⟩,hs',hd,hn⟩

variable (g : Group3 F) (hAD : A.SameAt D g)
  (a : ResidueField F) (ha : a ≠ 0) (hn : A.Normalized a)
  (l : ℤ) (hl : 0 < l)
  (hsub : InIwahoriPower F (l - m) (A.matrix - D.embedAt g D.β))

omit [CharZero F] in
include hAD hn hsub in
private theorem transfer_lead (p : D.E)
    (hpu : ord D.E p = 1)
    (hclose : InIwahoriPower F (l+1) (A.embed (A.pi : A.E) - D.embedAt g p)) :
    D.β * p^m - algebraMap F D.E (teichmuller F a : F) ∈ lattice D.E l := by
  have hP := (A.layer 1 (A.pi : A.E)).mpr
    ((mem_lattice A.E).mpr (ord_uniformizer A.E A.uniformizer).ge)
  have hQ := (hAD.layer 1 p).mpr ((mem_lattice D.E).mpr hpu.ge)
  have hB := (hAD.layer (-(m : ℤ)) D.β).mpr ((mem_lattice D.E).mpr D.order.ge)
  have h1 := IwahoriTraceDual.mul_mem F hsub (pow_mem F 1 _ hP m)
  have h2 := IwahoriTraceDual.mul_mem F hB (pow_sub_mem F 1 l _ _ hP hQ hclose m)
  rw [show l - (m:ℤ) + 1 * m = l by omega] at h1
  rw [show -(m:ℤ) + (l + 1 * m) = l by omega] at h2
  have he : A.matrix * A.embed (A.pi : A.E)^m =
      algebraMap F (Mat F) (teichmuller F a : F) := by
    change A.embed A.β * _ = _
    rw [← map_pow, ← map_mul, show A.β * (A.pi : A.E)^m = _ from hn, AlgHom.commutes]
  apply (hAD.layer l _).mp
  rw [map_sub, map_mul, map_pow, AlgHom.commutes, ← he]
  convert IwahoriUnits.neg_mem F (IwahoriUnits.add_mem F h1 h2) using 1
  noncomm_ring

include hchar hp hAD ha hn hl hsub in
theorem next_uniformizer :
    ∃ (q : ringOfIntegers D.E), (ValuativeRel.valuation D.E).IsUniformizer (q : D.E) ∧
      D.β * (q:D.E)^m = algebraMap F D.E (teichmuller F a : F) ∧
      InIwahoriPower F (l+1) (A.embed (A.pi : A.E) - D.embedAt g (q:D.E)) := by
  obtain ⟨p, hp', hclose⟩ := StrictLayerTransfer.transfer_order F A.E D.E A.degree A.res
    A.embed (D.embedAt g) A.layer hAD.layer m hp A.β D.β A.order D.order l hl hsub
    1 (A.pi:A.E) (ord_uniformizer A.E A.uniformizer)
  have hu : (ValuativeRel.valuation D.E).IsUniformizer p :=
    (ord_eq_one_iff_isUniformizer D.E p).mp hp'
  let p' : ringOfIntegers D.E := ⟨p, (mem_lattice_zero_iff D.E).mp
    (by rw [mem_lattice, hp']; simp)⟩
  have he := A.transfer_lead D g hAD a hn l hsub p hp' hclose
  obtain ⟨q, hq, hqp, hn'⟩ := D.choose_uniformizer hchar hp p' hu a ha l hl he
  have hc := (hAD.layer (l+1) _).mpr hqp
  rw [map_sub] at hc
  refine ⟨q, hq, hn', ?_⟩
  have hadd := IwahoriUnits.sub_mem F hclose hc
  change InIwahoriPower F (l+1) (_ - (D.embedAt g (q:D.E) - D.embedAt g p)) at hadd
  rwa [sub_sub_sub_cancel_right] at hadd

include hψ hchar hp hAD ha hn hl hsub in
/-- Rechoose the second chain basis, keeping both the parameter matrix
in the common order and the leading digit of the normalized parameter. -/
theorem normalize_change (hsD : D.IsSimple ψ) (w : ℕ) (hdiff : D.HasDifferent w) :
    ∃ (B : CubicParameter F m) (t : Group3 F), A.SameAt B t ∧ B.IsSimple ψ ∧
      B.HasDifferent w ∧ B.Normalized a ∧ B.embedAt t B.β = D.embedAt g D.β ∧
      InIwahoriPower F (l+1) (A.embed (A.pi : A.E) - B.embedAt t (B.pi : B.E)) := by
  obtain ⟨q, hq, he, hclose⟩ := A.next_uniformizer D hchar hp g hAD a ha hn l hl hsub
  obtain ⟨k, hi, hc, hh⟩ := D.basis_change q hq
  obtain ⟨hDB, hsB⟩ := D.rebase_spec ψ q hq hsD k hi hc hh
  let B := D.rebase q hq k hh
  have htransport (x : D.E) : B.embedAt (g * k) x = D.embedAt g x := by
    rw [embedAt_apply, embedAt_apply, ← hc, mul_inv_rev, Units.val_mul, Units.val_mul]
    change g.val * k.val * D.newEmb q hq x * ((k⁻¹).val * (g⁻¹).val) = _
    simp only [mul_assoc]
  refine ⟨B, g*k, hAD.trans hDB, hsB, D.different_at ψ hψ hchar q hq w hdiff,
    he, htransport D.β, ?_⟩
  change InIwahoriPower F (l+1) (_ - B.embedAt (g*k) (q : D.E))
  rwa [htransport]

end GL3LLC.CubicParameter
