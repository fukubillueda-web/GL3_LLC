import GL3LLC.StrictCoordinates

/-!
# Transporting simple-character values across a parameter change

The two field units are compared in one matrix order. Their quotient
lies in the layer of depth `m`, where the simple character is linear.
Replacing the quotient minus one by the difference of the units costs
at least one extra layer, so it gives the same trace phase.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.CubicParameter

open AutomorphicCubic GodementJacquet Section17IwahoriPowers IwahoriUnits IwahoriPlaneField

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {m : ℕ} (A D : CubicParameter F m)
  (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1) (hm : 0 < m) (hs : A.IsSimple ψ)

include hψ hm hs in
private theorem theta_difference (s t : Group3 F) (hsH : s ∈ A.H) (htH : t ∈ A.H)
    (hsU : s ∈ U F 1 zero_lt_one) (hclose : InIwahoriPower F (m : ℤ) (t.val - s.val)) :
    A.θ ⟨t, htH⟩ = A.θ ⟨s, hsH⟩ * ψ.character (A.matrix * (t.val - s.val)).trace := by
  let a := s⁻¹ * t
  have hi := (mem_U F 1 zero_lt_one s⁻¹).mp ((U F 1 zero_lt_one).inv_mem hsU)
  have ha : a.val - 1 = (s⁻¹).val * (t.val - s.val) := by
    rw [mul_sub, Units.inv_mul]
    rfl
  have hdeep : a ∈ U F ((m/2+1 : ℕ) : ℤ) (by omega) := by
    rw [mem_U, ha]
    exact inIwahoriPower_antitone F (by omega)
      (IwahoriTraceDual.mul_mem F (order_of_sub_one F zero_lt_one hi) hclose)
  have haH : a ∈ A.H := deep_le_simple F A.E A.degree A.res A.pi A.uniformizer m hdeep
  have hproduct : (⟨t, htH⟩ : A.H) = ⟨s, hsH⟩ * ⟨a, haH⟩ :=
    Subtype.ext (mul_inv_cancel_left s t).symm
  have hB : InIwahoriPower F (-(m : ℤ)) A.matrix :=
    (A.layer _ _).mpr ((mem_lattice A.E).mpr A.order.ge)
  have herr := IwahoriTraceDual.mul_mem F hB (IwahoriTraceDual.mul_mem F hi hclose)
  rw [show -(m : ℤ) + (1 + m) = 1 by omega, sub_mul, one_mul, ← ha, mul_sub] at herr
  have htr := IwahoriTraceDual.trace_mem F herr
  rw [Matrix.trace_sub] at htr
  have hzero := (ψ.trivialOnLattice_iff 1).mpr (by omega) _ htr
  have he := ContinuousAddChar.map_add_eq_mul ψ.character
    ((A.matrix * (a.val - 1)).trace - (A.matrix * (t.val - s.val)).trace)
    (A.matrix * (t.val - s.val)).trace
  rw [sub_add_cancel, hzero, one_mul] at he
  rw [hproduct, map_mul, hs a hdeep, he]

include hψ hm hs in
/-- The comparison of principal values for two presentations of the same
simple character, expressed in the first presentation's coordinates. -/
theorem theta_transport (g : Group3 F) (hAD : A.SameAt D g)
    (j : ℕ) (hj : 0 < j) (u : A.Eˣ) (v : D.Eˣ)
    (hu : u ∈ unitFiltration A.E j) (hv : v ∈ unitFiltration D.E j)
    (hclose : InIwahoriPower F (m : ℤ)
      (D.embedAt g ((v : D.E) - 1) - A.embed ((u : A.E) - 1))) :
    D.PrincipalValue v (unitFiltration_antitone D.E hj hv) =
      A.PrincipalValue u (unitFiltration_antitone A.E hj hu) *
        ψ.character (A.matrix * (D.embedAt g ((v : D.E) - 1) -
          A.embed ((u : A.E) - 1))).trace := by
  have hu' := unitFiltration_antitone A.E hj hu
  have hv' := unitFiltration_antitone D.E hj hv
  have huH := principal_mem_simple F A.E A.degree A.res A.pi A.uniformizer m u hu'
  have hvH := principal_mem_simple F D.E D.degree D.res D.pi D.uniformizer m v hv'
  have huU : A.unitEmb u ∈ U F 1 zero_lt_one := by
    simpa only [Nat.cast_one] using
      (embUnit_mem_U_iff F A.E A.degree A.res A.pi A.uniformizer 1 zero_lt_one u).mpr hu'
  have he : D.embedAt g ((v : D.E) - 1) - A.embed ((u : A.E) - 1) =
      (g * D.unitEmb v * g⁻¹).val - (A.unitEmb u).val := by
    rw [map_sub, map_sub, map_one, map_one, sub_sub_sub_cancel_right, embedAt_apply]
    rfl
  rw [he] at hclose ⊢
  have ht := (hAD.2.1 _).mp hvH
  exact (hAD.2.2 _ hvH ht).trans (A.theta_difference ψ hψ hm hs _ _ huH ht huU hclose)

end GL3LLC.CubicParameter
