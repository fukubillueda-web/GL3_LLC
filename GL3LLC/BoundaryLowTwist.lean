import GL3LLC.BoundaryLinear
import GL3LLC.IwahoriDeterminantPhase

/-!
# Low-range twist comparison for boundary parameters

Write `Z` for the parameter difference and `H = (β + c)⁻¹ Z`. The
difference of the principal multipliers, taken as a quotient minus one,
is `-c H γ⁻¹`. The two trace phases reduce by cyclicity to the trace of
`c γ⁻¹ Z H`, which lies in the maximal ideal. The same identities cover
the tame coefficient zero.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.CubicParameter

open AutomorphicCubic CubicIwahoriBasis GodementJacquet Section17IwahoriPowers
open IwahoriDeterminantPhase IwahoriUnits CubicResidueData

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {m : ℕ} (A D : CubicParameter F m)
  (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1)
  (h : ℕ) (hm : m = 2*h) (hp : ¬ 3 ∣ m) (hs : A.IsSimple ψ)
  (g : Group3 F) (hAD : A.SameAt D g)
  (hc : InIwahoriPower F (-(h:ℤ)) (D.embedAt g D.β - A.matrix))
  (ν : LocalQuasiCharData F) (c : F) (hlin : TwistCoefficient F ψ ν c)
  (hlo : 3*(ν.conductor-1) < m)
  (x : A.Eˣ) (hx : (x:A.E) = A.β + algebraMap F A.E c)
  (x' : D.Eˣ) (hx' : (x':D.E) = D.β + algebraMap F D.E c)

include hlin in
private theorem low_coefficient :
    algebraMap F A.E c ∈ lattice A.E (-(3*((ν.conductor-1:ℕ):ℤ))) := by
  rcases hlin.1 with ⟨_,rfl⟩ | ⟨_,ho⟩
  · rw [map_zero]; exact zero_mem _
  · rw [mem_lattice, ord_algebraMap, ramification_three F A.E A.degree A.res, ho,
      ← WithTop.LinearOrderedAddCommGroup.coe_neg, ← WithTop.coe_nsmul,
      WithTop.coe_le_coe, nsmul_eq_mul]
    simp

include hlin hlo hx in
private theorem low_principal : x / A.paramUnit ∈ unitFiltration A.E 1 := by
  have hβ : A.β ≠ 0 := A.paramUnit.ne_zero
  apply (mem_unitFiltration_succ_iff_sub_mem_lattice A.E 0 _).mpr
  rw [Units.val_div_eq_div_val, hx, show (A.paramUnit:A.E) = A.β from rfl,
    div_sub_one hβ, add_sub_cancel_left, div_mem_lattice_iff A.E _ _ (-(m:ℤ)) _ A.beta_order]
  exact lattice_antitone A.E (by omega) (A.low_coefficient ψ ν c hlin)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem low_trace_identity (B C G H : Mat F) (hGC : G*C = 1) :
    (B * (-(c • (H*G)))).trace + c * H.trace = c * (G * (C-B) * H).trace := by
  rw [mul_neg, Matrix.mul_smul, Matrix.trace_neg, Matrix.trace_smul, smul_eq_mul,
    ← mul_assoc B H G, Matrix.trace_mul_comm (B*H) G, ← mul_assoc, mul_sub G,
    hGC, sub_mul, one_mul, Matrix.trace_sub]
  ring

include hs hAD in
private theorem principal_quotient (u : A.Eˣ) (v : D.Eˣ)
    (hu : u ∈ unitFiltration A.E 1) (hv : v ∈ unitFiltration D.E 1)
    (Y : Mat F) (he : ((A.unitEmb u)⁻¹ * (g * D.unitEmb v * g⁻¹)).val - 1 = Y)
    (hY : InIwahoriPower F ((m/2+1 : ℕ) : ℤ) Y) :
    D.PrincipalValue v hv / A.PrincipalValue u hu = ψ.character (A.matrix * Y).trace := by
  have huH := principal_mem_simple F A.E A.degree A.res A.pi A.uniformizer m _ hu
  have hvH := principal_mem_simple F D.E D.degree D.res D.pi D.uniformizer m _ hv
  have hv' := (hAD.2.1 _).mp hvH
  have hU : (A.unitEmb u)⁻¹ * (g * D.unitEmb v * g⁻¹) ∈
      U F ((m/2+1 : ℕ) : ℤ) (by omega) := by
    rw [mem_U, he]
    exact hY
  rw [PrincipalValue, PrincipalValue, hAD.2.2 _ hvH hv', div_eq_mul_inv, mul_comm,
    ← map_inv, ← map_mul, ← he]
  exact hs _ hU

include hx hx' in
private theorem low_quotient :
    ((A.unitEmb (x / A.paramUnit))⁻¹ * (g * D.unitEmb (x' / D.paramUnit) * g⁻¹)).val - 1 =
      -(c • (A.embed (x:A.E)⁻¹ * (D.embedAt g D.β - A.matrix) * D.embedAt g D.β⁻¹)) := by
  let T := A.embed (x:A.E)⁻¹
  let G := D.embedAt g D.β⁻¹
  have hu : ((A.unitEmb (x / A.paramUnit))⁻¹).val = T * A.matrix := by
    rw [← map_inv]
    change A.embed (↑((x / A.paramUnit)⁻¹) : A.E) = A.embed (x:A.E)⁻¹ * A.embed A.β
    rw [Units.val_inv_eq_inv_val, Units.val_div_eq_div_val, inv_div, div_eq_mul_inv, mul_comm,
      map_mul]
    rfl
  have hv : (g * D.unitEmb (x' / D.paramUnit) * g⁻¹).val = 1 + c • G := by
    have hβ : D.β ≠ 0 := D.paramUnit.ne_zero
    change g.val * D.embed (↑(x' / D.paramUnit) : D.E) * (g⁻¹).val = _
    rw [← D.embedAt_apply g, Units.val_div_eq_div_val, hx',
      show (D.paramUnit:D.E) = D.β from rfl, div_eq_mul_inv, add_mul, mul_inv_cancel₀ hβ,
      ← Algebra.smul_def, map_add, map_one, map_smul]
  have hCG : D.embedAt g D.β * G = 1 := by
    unfold G
    rw [← map_mul, mul_inv_cancel₀ (show D.β ≠ 0 from D.paramUnit.ne_zero),
      map_one]
  have ht : T * A.matrix + c • T = 1 := by
    have he : T * A.embed (x:A.E) = 1 := by
      unfold T
      rw [← map_mul, inv_mul_cancel₀ x.ne_zero, map_one]
    rw [hx, map_add, mul_add, AlgHom.commutes, ← Algebra.commutes, ← Algebra.smul_def] at he
    exact he
  rw [Units.val_mul, hu, hv]
  change T * A.matrix * (1 + c • G) - 1 =
    -(c • (T * (D.embedAt g D.β - A.matrix) * G))
  rw [mul_add, mul_one, Matrix.mul_smul, mul_sub, sub_mul,
    mul_assoc T (D.embedAt g D.β), hCG, mul_one, smul_sub, neg_sub,
    show T * A.matrix = 1 - c • T from eq_sub_of_add_eq ht]
  abel

include hx hx' in
private theorem low_norm_ratio :
    ((normUnits F D.E x' / normUnits F A.E x : Fˣ) : F) =
      (1 + A.embed (x:A.E)⁻¹ * (D.embedAt g D.β - A.matrix)).det := by
  have he : 1 + A.embed (x:A.E)⁻¹ * (D.embedAt g D.β - A.matrix) =
      A.embed (x:A.E)⁻¹ * D.embedAt g (x':D.E) := by
    have hsub : D.embedAt g D.β - A.matrix = D.embedAt g (x':D.E) - A.embed (x:A.E) := by
      rw [hx', hx, map_add, map_add, AlgHom.commutes, AlgHom.commutes, add_sub_add_right_eq_sub]
    rw [hsub, mul_sub, ← map_mul, inv_mul_cancel₀ x.ne_zero, map_one, add_sub_cancel]
  rw [Units.val_div_eq_div_val, div_eq_iff (normUnits F A.E x).ne_zero, coe_normUnits,
    coe_normUnits, norm_apply, norm_apply, he, Matrix.det_mul, D.embedAt_det g, det_emb,
    mul_comm _ (Algebra.norm F (x':D.E)), mul_assoc, ← map_mul, inv_mul_cancel₀ x.ne_zero,
    map_one, mul_one]

include hψ hm hp hs hAD hc hlin hlo hx hx' in
/-- The simple-character and determinant-twist multipliers cancel on
the low side of the cubic break. -/
theorem boundary_low_twist :
    ∃ hu : x / A.paramUnit ∈ unitFiltration A.E 1,
    ∃ hv : x' / D.paramUnit ∈ unitFiltration D.E 1,
      D.PrincipalValue (x' / D.paramUnit) hv * ν.character (normUnits F D.E x') =
      A.PrincipalValue (x / A.paramUnit) hu * ν.character (normUnits F A.E x) := by
  have hu := A.low_principal ψ ν c hlin hlo x hx
  have hv := D.low_principal ψ ν c hlin hlo x' hx'
  refine ⟨hu, hv, ?_⟩
  let Z := D.embedAt g D.β - A.matrix
  let G := D.embedAt g D.β⁻¹
  let H := A.embed (x:A.E)⁻¹ * Z
  let K := -(c • (H*G))
  have hG : InIwahoriPower F (m:ℤ) G := by
    apply (hAD.layer _ _).mpr
    rw [mem_lattice, ord_inv, D.beta_order, WithTop.LinearOrderedAddCommGroup.coe_neg, neg_neg]
  have hT : InIwahoriPower F (m:ℤ) (A.embed (x:A.E)⁻¹) := by
    have ho := shift_order F A.E A.degree A.res m hp A.β A.order ψ ν c hlin
    rw [CubicStationaryArithmetic.S, max_eq_left hlo.le, ← hx] at ho
    apply (A.layer _ _).mpr
    rw [mem_lattice, ord_inv, ho, neg_neg]
  have hH : InIwahoriPower F (h:ℤ) H := by
    simpa only [show (m:ℤ) + -(h:ℤ) = h by omega] using IwahoriTraceDual.mul_mem F hT hc
  have hC := (A.layer _ _).mpr (A.low_coefficient ψ ν c hlin)
  rw [AlgHom.commutes] at hC
  have hK : InIwahoriPower F ((m/2+1 : ℕ):ℤ) K := by
    have hprod := IwahoriTraceDual.mul_mem F hC (IwahoriTraceDual.mul_mem F hH hG)
    rw [← Algebra.smul_def] at hprod
    exact inIwahoriPower_antitone F (by omega) (IwahoriUnits.neg_mem F hprod)
  have hθ := A.principal_quotient D ψ hs g hAD _ _ hu hv K
    (A.low_quotient D g c x hx x' hx') hK
  have hν := det_phase_even F ψ ν c hlin h (by omega) H hH
    (normUnits F D.E x' / normUnits F A.E x) (A.low_norm_ratio D g c x hx x' hx')
  have hGC : G * D.embedAt g D.β = 1 := by
    unfold G
    rw [← map_mul, inv_mul_cancel₀ (show D.β ≠ 0 from D.paramUnit.ne_zero), map_one]
  have herr := IwahoriTraceDual.mul_mem F hC
    (IwahoriTraceDual.mul_mem F (IwahoriTraceDual.mul_mem F hG hc) hH)
  rw [← Algebra.smul_def] at herr
  have htr := IwahoriTraceDual.trace_mem F herr
  rw [Matrix.trace_smul, smul_eq_mul] at htr
  rw [← div_eq_one, mul_div_mul_comm, hθ, ← map_div, hν, ← ContinuousAddChar.map_add_eq_mul,
    show (A.matrix * K).trace + c * H.trace = c * (G * Z * H).trace from
      low_trace_identity c A.matrix (D.embedAt g D.β) G H hGC]
  exact (ψ.trivialOnLattice_iff _).mpr (by omega) _ htr

end GL3LLC.CubicParameter
