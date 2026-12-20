import GL3LLC.AutomorphicTranslatedPhase
import GL3LLC.AutomorphicTestNorm

/-!
# The unit identity for automorphic self-twists

We first use a conjugator given by simple-character theory to bound
the error of explicit translation. We then apply the same-set theorem
to that translation. Only the normalization of H¹ is used here.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.CubicParameter

open GodementJacquet AutomorphicCubic IwahoriUnits Section17IwahoriPowers
open IwahoriDeterminantPhase CubicIwahoriBasis StationaryQuadraticConductor

variable {F V : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [AddCommGroup V] [Module ℂ V]
  {m : ℕ} (A : CubicParameter F m) (hp : ¬ 3 ∣ m) (b : ℕ) (hm : m = 4*b)
  (e : ℤ) (he : ord F (3:F) = (e:WithTop ℤ)) (hlt : 2*(b:ℤ) < 3*e)
  (N s : F) (hA : A.Depressed N s) (hs : s ∈ lattice F (-2*(b:ℤ)))
  (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1)
  (hchar : residueCharacteristic F = 3) (had : A.IsAdapted ψ)
  (ρ : Representation ℂ (Group3 F) V) (ξ : ContinuousQuasiChar A.E)
  (hmodel : A.Model ψ ρ ξ) (ν : LocalQuasiCharData F)
  (htw : Nonempty (Representation.Equiv ρ (twist F ρ ν.character)))
  (d : ℕ) (hν : ν.conductor = d+1) (hd0 : 0 < d) (hd : 3*d < m)
  (c : F) (hc : ord F c = ((-(d:ℤ):ℤ):WithTop ℤ)) (hlin : TwistCoefficient F ψ ν c)

local notation "L" => (m-3*d : ℕ)
local notation "R" => (min (3*(m-3*d)) (2*b+(m-3*d)) : ℕ)
local notation "C" => A.translation hp c

include hp hm he hlt hA hs hψ hchar had hmodel htw hν hd0 hd hc hlin

theorem self_twist_precision : 2*b ≤ R := by
  obtain ⟨g,_,hg⟩ := A.self_twist_shift ψ hψ hchar hp had ρ ξ hmodel ν htw b hm d hν
    hd0 hd c hc hlin
  exact le_min (A.shift_bound b hm e he hlt N s hA hs c d hc hd g hg) (by omega)

set_option maxHeartbeats 800000 in
/-- The conjugated field unit, its character ratio, and both depths.
The error estimate includes the extra j for a principal unit. -/
theorem translation_unit (j : ℕ) (hj : 0 < j) (y : A.Eˣ) (hy : y ∈ unitFiltration A.E j) :
    let X := C⁻¹ * A.unitEmb y * C
    let t := A.translate hp (-c) (y:A.E)
    t - (y:A.E) ∈ lattice A.E ((L:ℤ)+j) ∧
    InIwahoriPower F ((R:ℤ)+j) (X.val - A.embed t) ∧
    ∃ (hyH : A.unitEmb y ∈ A.H) (hX : X ∈ A.H),
      A.θ ⟨X,hX⟩ / A.θ ⟨A.unitEmb y,hyH⟩ = ν.character (normUnits F A.E y) := by
  have hr : 2*b ≤ R := A.self_twist_precision hp b hm e he hlt N s hA hs ψ hψ hchar had
    ρ ξ hmodel ν htw d hν hd0 hd c hc hlin
  have hL : 0 < (L:ℤ) := by omega
  have hC : algebraMap F A.E c ∈ lattice A.E ((L:ℤ)-m) := by
    rw [mem_lattice, A.shift_scalar_order c d hc, WithTop.coe_le_coe]
    omega
  have hg : C ∈ U F 1 (by decide) :=
    inIwahoriPower_antitone F (by omega) (A.translation_depth hp c _ hL hC)
  have hminus : ord F (-c) = ((-(d:ℤ):ℤ):WithTop ℤ) := by rwa [ord_neg]
  have ha := A.negative_shift_error b hm e he hlt N s hA hs (-c) d hminus hd
  have hclose : InIwahoriPower F (-2*(b:ℤ))
      ((C).val * A.matrix * (C⁻¹).val - (A.matrix + algebraMap F (Mat F) c)) := by
    refine inIwahoriPower_antitone F (show -2*(b:ℤ) ≤ (R:ℤ)-m by omega)
      (A.translation_error_depth hp N s hA c _ ?_)
    simpa only [translationDefect, map_neg, sub_neg_eq_add] using ha
  have hn := A.shift_normalizes hp b hm c (lattice_antitone A.E (by omega) hC) C hg hclose
  have ht := A.self_twist_normalizer ψ hψ hchar hp had ρ ξ hmodel ν htw b hm d hν hd c hc
    hlin C hg hn hclose
  have hi : InIwahoriPower F ((R:ℤ)-m)
      ((C⁻¹).val * A.matrix * ((C⁻¹)⁻¹).val - (A.matrix + algebraMap F (Mat F) (-c))) := by
    rw [translation_inv]
    refine A.translation_error_depth hp N s hA (-c) _ ?_
    rw [translationDefect, map_neg, ← sub_eq_add_neg]
    exact A.negative_shift_error b hm e he hlt N s hA hs c d hc hd
  have hCm : algebraMap F A.E (-c) ∈ lattice A.E ((L:ℤ)-m) := by
    rw [map_neg]
    exact neg_mem_lattice A.E hC
  have hdisp := A.translated_displacement hp (-c) L R hL hCm (by omega) C⁻¹
    ((U F 1 (by decide)).inv_mem hg) hi j _ (unit_displacement_mem A.E hj hy)
  rw [embedAt_apply, inv_inv] at hdisp
  have hyH := principal_mem_simple F A.E A.degree A.res A.pi A.uniformizer m y
    (unitFiltration_antitone A.E hj hy)
  have hX := (hn _).mp hyH
  refine ⟨hdisp.1,hdisp.2,hyH,hX,?_⟩
  have hv := ht _ hyH hX
  rw [det_embUnit] at hv
  rw [hv, mul_div_cancel_left]

set_option maxHeartbeats 850000 in
/-- Equation (boundary-15-7). The witness t is φ_c(y), and Y is
the error in the multiplicative factorization by t. -/
theorem self_twist_unit_identity (j : ℕ) (hj : 0 < j) (y : A.Eˣ)
    (hy : y ∈ unitFiltration A.E j) :
    ∃ (t : A.Eˣ) (Y : Mat F), (t:A.E) = A.translate hp (-c) (y:A.E) ∧
      t / y ∈ unitFiltration A.E (L+j) ∧
      InIwahoriPower F ((R:ℤ)+j) Y ∧
      (C⁻¹ * A.unitEmb y * C).val = A.embed (t:A.E) * (1+Y) ∧
      ν.character (normUnits F A.E y) = ξ (t/y) * ψ.character (A.matrix * Y).trace := by
  have hr := A.self_twist_precision hp b hm e he hlt N s hA hs ψ hψ hchar had
    ρ ξ hmodel ν htw d hν hd0 hd c hc hlin
  obtain ⟨ht,hD,hyH,hX,hθ⟩ := A.translation_unit hp b hm e he hlt N s hA hs ψ hψ hchar had
    ρ ξ hmodel ν htw d hν hd0 hd c hc hlin j hj y hy
  let X := C⁻¹ * A.unitEmb y * C
  let a := A.translate hp (-c) (y:A.E)
  have ha : a - 1 ∈ lattice A.E 1 := by
    rw [← sub_add_sub_cancel a (y:A.E) 1]
    exact add_mem_lattice A.E (lattice_antitone A.E (by omega) ht)
      (lattice_antitone A.E (by omega) (unit_displacement_mem A.E hj hy))
  let t := positiveUnitOfLattice A.E (by decide : 0 < (1:ℕ)) ⟨a-1,ha⟩
  have ht₁ : (t.val : A.E) = a := by
    change 1 + (a-1) = a
    ring
  have hty : t.val / y ∈ unitFiltration A.E (L+j) := by
    have heq : L+j = (L+j-1) + 1 := by omega
    rw [heq, mem_unitFiltration_succ_iff_sub_mem_lattice, Units.val_div_eq_div_val,
      ht₁, div_sub_one y.ne_zero, div_mem_lattice_iff A.E _ _ 0 _
        ((mem_unitGroup_iff_ord_eq_zero A.E y).mp (unitFiltration_le_unitGroup A.E j hy))]
    exact lattice_antitone A.E (by omega) ht
  let k := (A.unitEmb t.val)⁻¹ * X
  have htU := (IwahoriPlaneField.embUnit_mem_U_iff F A.E A.degree A.res A.pi A.uniformizer
    1 (by decide) t.val).mpr t.property
  have h0 := order_of_sub_one F (by decide : (0:ℤ) < 1)
    ((mem_U F _ _ _).mp ((U F 1 (by decide)).inv_mem htU))
  have hk : InIwahoriPower F ((R:ℤ)+j) (k.val - 1) := by
    change InIwahoriPower F _ (X.val - A.embed a) at hD
    rw [← ht₁] at hD
    change InIwahoriPower F _ (X.val - (A.unitEmb t.val).val) at hD
    unfold k
    rw [Units.val_mul]
    simpa only [zero_add, mul_sub, Units.inv_mul] using IwahoriTraceDual.mul_mem F h0 hD
  have hku : k ∈ U F ((m/2+1:ℕ):ℤ) (by omega) := inIwahoriPower_antitone F (by omega) hk
  have hkH := deep_le_simple F A.E A.degree A.res A.pi A.uniformizer m hku
  have htH := principal_mem_simple F A.E A.degree A.res A.pi A.uniformizer m t.val t.property
  have hmul : A.unitEmb t.val * k = X := mul_inv_cancel_left _ _
  refine ⟨t.val,k.val-1,ht₁,hty,hk,?_,?_⟩
  · rw [add_sub_cancel]
    exact congrArg Units.val hmul.symm
  rw [← hθ, map_div, hmodel.1 y (unitFiltration_antitone A.E hj hy), hmodel.1 t.val t.property,
    ← had.1 k hku, div_mul_eq_mul_div]
  congr 1
  rw [← map_mul]
  exact congrArg A.θ (Subtype.ext hmul.symm)

end GL3LLC.CubicParameter
