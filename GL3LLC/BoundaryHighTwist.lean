import GL3LLC.BoundaryLinear
import GL3LLC.StrictMatrixJets
import GL3LLC.IwahoriDeterminantPhase

/-!
# The scalar-dominated range of the boundary character identity

The quotient of the principal factors is also the quotient of the
shifted multiplication matrices, since their scalar denominators agree.
Writing it as `1 + H`, the simple character supplies the trace against
the original parameter, and the twist supplies the trace against the
scalar shift. Their sum is the trace of the parameter change.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.CubicParameter

open GodementJacquet AutomorphicCubic CubicIwahoriBasis Section17IwahoriPowers
open IwahoriUnits IwahoriDeterminantPhase

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {m : ℕ} (A D : CubicParameter F m)
  (ψ : LocalAddCharData F) (h : ℕ) (hm : m = 2*h) (hs : A.IsSimple ψ)
  (g : Group3 F) (hAD : A.SameAt D g)
  (hc : InIwahoriPower F (-(h : ℤ)) (D.embedAt g D.β - A.matrix))
  (htr : A.tr = 0)

include hs hAD in
/-- Transport the simple character along a matrix quotient in its linear range. -/
theorem boundary_theta_ratio
    (u : A.Eˣ) (hu : u ∈ unitFiltration A.E 1)
    (v : D.Eˣ) (hv : v ∈ unitFiltration D.E 1)
    (H : Mat F) (hdeep : InIwahoriPower F ((m/2+1 : ℕ) : ℤ) H)
    (hmul : A.embed (u : A.E) * (1 + H) = D.embedAt g (v : D.E)) :
    D.PrincipalValue v hv = A.PrincipalValue u hu * ψ.character (A.matrix * H).trace := by
  have huH := principal_mem_simple F A.E A.degree A.res A.pi A.uniformizer m u hu
  have hvH := principal_mem_simple F D.E D.degree D.res D.pi D.uniformizer m v hv
  have ht := (hAD.2.1 _).mp hvH
  let a := (A.unitEmb u)⁻¹ * (g * D.unitEmb v * g⁻¹)
  have he : a.val - 1 = H := by
    rw [embedAt_apply] at hmul
    change (A.unitEmb u).val * _ = (g * D.unitEmb v * g⁻¹).val at hmul
    rw [show a.val = ((A.unitEmb u)⁻¹).val * (g * D.unitEmb v * g⁻¹).val from rfl,
      ← hmul, ← mul_assoc, Units.inv_mul, one_mul, add_sub_cancel_left]
  have ha : a ∈ U F ((m/2+1 : ℕ) : ℤ) (by omega) := by
    rwa [mem_U, he]
  have haH := deep_le_simple F A.E A.degree A.res A.pi A.uniformizer m ha
  have hproduct : (⟨_, ht⟩ : A.H) = ⟨A.unitEmb u, huH⟩ * ⟨a, haH⟩ :=
    Subtype.ext (mul_inv_cancel_left _ _).symm
  refine (hAD.2.2 _ hvH ht).trans ?_
  rw [hproduct, map_mul, hs a ha, he]

/-- Taking determinants of a comparison between the shifted matrices. -/
theorem boundary_norm_quotient (x : A.Eˣ) (x' : D.Eˣ) (H : Mat F)
    (hmul : A.embed (x : A.E) * (1 + H) = D.embedAt g (x' : D.E)) :
    ((normUnits F D.E x' / normUnits F A.E x : Fˣ) : F) = (1 + H).det := by
  have he := congrArg Matrix.det hmul
  rw [Matrix.det_mul, D.embedAt_det, det_emb] at he
  rw [Units.val_div_eq_div_val, div_eq_iff (normUnits F A.E x).ne_zero, mul_comm]
  exact he.symm

variable (ν : LocalQuasiCharData F) (c : F) (hlin : TwistCoefficient F ψ ν c)
  (hhi : m < 3 * (ν.conductor-1))

include hlin hhi in
private theorem boundary_high_units (x : A.Eˣ) (hx : (x : A.E) = A.β + algebraMap F A.E c)
    (t : Fˣ) (ht : (t : F) = c) :
    x / A.scalarUnits t ∈ unitFiltration A.E 1 ∧
    ord A.E (x : A.E) = ((-((3 * (ν.conductor-1) : ℕ) : ℤ)) : WithTop ℤ) := by
  have hram := finrank_eq_ramificationIndex_mul_residueDegree F A.E
  rw [A.degree, A.res, mul_one] at hram
  have hco : ord F c = ((-((ν.conductor-1 : ℕ) : ℤ)) : WithTop ℤ) := by
    rcases hlin.1 with ⟨hd,_⟩ | ⟨_,ho⟩
    · omega
    · exact ho
  have hscalar := CubicTwistResidue.scalar_order F A.E hram.symm _ c hco
  have hlt : ord A.E (algebraMap F A.E c) < ord A.E A.β := by
    rw [hscalar, A.order]
    exact WithTop.coe_lt_coe.mpr (by dsimp only; omega)
  refine ⟨?_, ?_⟩
  · apply (mem_unitFiltration_succ_iff_sub_mem_lattice A.E 0 _).mpr
    have hc' : (A.scalarUnits t : A.E) = algebraMap F A.E c :=
      congrArg (algebraMap F A.E) ht
    have hn : algebraMap F A.E c ≠ 0 := hc' ▸ (A.scalarUnits t).ne_zero
    rw [Units.val_div_eq_div_val, hc', hx, add_div, div_self hn, add_sub_cancel_right,
      div_mem_lattice_iff A.E _ _ _ _ hscalar, mem_lattice, A.order]
    exact WithTop.coe_le_coe.mpr (by dsimp only; omega)
  · rw [hx, ord_add_eq_min A.E hlt.ne', min_eq_right hlt.le, hscalar]

private theorem boundary_scalar_quotient (e : A.E →ₐ[F] Mat F) (t : Fˣ) (x : A.Eˣ) :
    e ((x / A.scalarUnits t : A.Eˣ) : A.E) =
      algebraMap F (Mat F) ((t : F)⁻¹) * e (x : A.E) := by
  rw [Units.val_div_eq_div_val, div_eq_mul_inv, mul_comm]
  change e ((algebraMap F A.E (t : F))⁻¹ * (x : A.E)) = _
  rw [← map_inv₀, map_mul, AlgHom.commutes]

include hm hs hAD hc htr hlin hhi in
/-- The simple character and determinant twist combine to the trace
of the new parameter in the high range of the boundary formula. -/
theorem boundary_high_twist
    (x : A.Eˣ) (hx : (x : A.E) = A.β + algebraMap F A.E c)
    (x' : D.Eˣ) (hx' : (x' : D.E) = D.β + algebraMap F D.E c)
    (t : Fˣ) (ht : (t : F) = c) :
    let u := x / A.scalarUnits t
    let v := x' / D.scalarUnits t
    ∃ hu : u ∈ unitFiltration A.E 1, ∃ hv : v ∈ unitFiltration D.E 1,
    D.PrincipalValue v hv * ν.character (normUnits F D.E x') =
      ψ.character D.tr * (A.PrincipalValue u hu * ν.character (normUnits F A.E x)) := by
  obtain ⟨hu, hxo⟩ := A.boundary_high_units ψ ν c hlin hhi x hx t ht
  obtain ⟨hv, _⟩ := D.boundary_high_units ψ ν c hlin hhi x' hx' t ht
  refine ⟨hu, hv, ?_⟩
  let Z := D.embedAt g D.β - A.matrix
  let H := ((A.unitEmb x)⁻¹).val * Z
  have hH : InIwahoriPower F (((3 * (ν.conductor-1) : ℕ) : ℤ) + -(h : ℤ)) H :=
    IwahoriTraceDual.mul_mem F (embUnit_depth F A.E A.degree A.res A.pi A.uniformizer
      _ x hxo).2.1 hc
  have hZ : A.embed (x : A.E) * H = Z := by
    change (A.unitEmb x).val * (((A.unitEmb x)⁻¹).val * Z) = Z
    rw [← mul_assoc, Units.mul_inv, one_mul]
  have hmul : A.embed (x : A.E) * (1 + H) = D.embedAt g (x' : D.E) := by
    rw [mul_add, mul_one, hZ, hx, hx', map_add, map_add, AlgHom.commutes, AlgHom.commutes]
    change A.matrix + _ + (D.embedAt g D.β - A.matrix) = _
    abel
  have hmul' : A.embed ((x / A.scalarUnits t : A.Eˣ) : A.E) * (1 + H) =
      D.embedAt g ((x' / D.scalarUnits t : D.Eˣ) : D.E) := by
    rw [A.boundary_scalar_quotient, D.boundary_scalar_quotient, mul_assoc, hmul]
  have hθ := A.boundary_theta_ratio D ψ hs g hAD _ hu _ hv H
    (inIwahoriPower_antitone F (by omega) hH) hmul'
  have hν := det_phase F ψ ν c hlin (by omega) (by omega) (by omega) H hH _
    (A.boundary_norm_quotient D g x x' H hmul)
  rw [map_div] at hν
  have hν' := congrArg (· * ν.character (normUnits F A.E x)) hν
  rw [div_mul_cancel] at hν'
  have hphase : (A.matrix * H).trace + c * H.trace = D.tr := by
    rw [← trace_shift_mul F A.E A.degree A.res A.pi A.uniformizer A.β c x hx H]
    change (A.embed (x : A.E) * H).trace = _
    rw [hZ]
    unfold Z
    rw [Matrix.trace_sub, D.embedAt_trace, trace_emb, show Algebra.trace F A.E A.β = 0 from htr,
      sub_zero]
  rw [hθ, hν', ← hphase, ContinuousAddChar.map_add_eq_mul]
  ac_rfl

end GL3LLC.CubicParameter
