import GL3LLC.BoundaryHighTwist
import GL3LLC.BoundaryLowTwist

/-!
# Comparison of the full inducing characters at the boundary

The quotient of the shifted parameters by their dominant terms gives
the principal factors. In the low range the prescribed parameter value
introduces the trace of the new parameter. In the high range the scalar
restrictions agree and the trace comes from the principal comparison.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.CubicParameter

open AutomorphicCubic GodementJacquet Section17IwahoriPowers IwahoriDeterminantPhase

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {m : ℕ} (A D : CubicParameter F m)
  (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1)
  (h : ℕ) (hm : m = 2*h) (hp : ¬ 3 ∣ m) (hs : A.IsSimple ψ)
  (g : Group3 F) (hAD : A.SameAt D g)
  (hc : InIwahoriPower F (-(h : ℤ)) (D.embedAt g D.β - A.matrix)) (htr : A.tr = 0)
  (ξ : ContinuousQuasiChar A.E)
  (hξ : Agrees F A.E A.degree A.res A.pi A.uniformizer m A.θ ξ)
  (k χ : ContinuousQuasiChar D.E)
  (hχ : A.BoundaryValues D k ξ (ξ A.paramUnit * ψ.character D.tr) χ)
  (ν : LocalQuasiCharData F) (c : F) (hlin : TwistCoefficient F ψ ν c)

include hψ hm hp hs hAD hc htr hξ hχ hlin in
/-- The comparison in `lem:boundary-full-character`, including the tame twist. -/
theorem boundary_full_character (x' : D.Eˣ) (hx' : (x' : D.E) = D.β + algebraMap F D.E c) :
    ∃ (x : A.Eˣ) (v : D.Eˣ), (x : A.E) = A.β + algebraMap F A.E c ∧
      v ∈ unitFiltration D.E 1 ∧
      (v : D.E) = (if 3 * (ν.conductor - 1) < m then 1 + algebraMap F D.E c / D.β
        else 1 + D.β / algebraMap F D.E c) ∧
      χ x' * ν.character (normUnits F D.E x') =
        (ψ.character D.tr * k v) * (ξ x * ν.character (normUnits F A.E x)) := by
  have hx0 : A.β + algebraMap F A.E c ≠ 0 := by
    apply (ord_ne_top_iff A.E).mp
    rw [shift_order F A.E A.degree A.res m hp A.β A.order ψ ν c hlin]
    exact WithTop.coe_ne_top
  let x := Units.mk0 _ hx0
  have hx : (x : A.E) = A.β + algebraMap F A.E c := rfl
  have restore (p : A.Eˣ) (p' : D.Eˣ)
      (hu : x / p ∈ unitFiltration A.E 1) (hv : x' / p' ∈ unitFiltration D.E 1)
      (he : χ p' * (D.PrincipalValue (x' / p') hv * ν.character (normUnits F D.E x')) =
        ψ.character D.tr * ξ p *
          (A.PrincipalValue (x / p) hu * ν.character (normUnits F A.E x))) :
      χ x' * ν.character (normUnits F D.E x') =
        (ψ.character D.tr * k (x' / p')) * (ξ x * ν.character (normUnits F A.E x)) := by
    have hD : χ x' = D.PrincipalValue (x' / p') hv * k (x' / p') * χ p' := by
      rw [← D.principalProduct_apply k ⟨x' / p', hv⟩, ← hχ.1, ← map_mul, div_mul_cancel]
    have hA : ξ x = A.PrincipalValue (x / p) hu * ξ p := by
      rw [show A.PrincipalValue (x / p) hu = ξ (x / p) from (hξ _ hu).symm,
        ← map_mul, div_mul_cancel]
    rw [hD, hA]
    calc
      _ = k (x' / p') * (χ p' *
          (D.PrincipalValue (x' / p') hv * ν.character (normUnits F D.E x'))) := by ac_rfl
      _ = _ := by rw [he]; ac_rfl
  by_cases hlo : 3 * (ν.conductor - 1) < m
  · obtain ⟨hu, hv, he⟩ := A.boundary_low_twist D ψ hψ h hm hp hs g hAD hc
      ν c hlin hlo x hx x' hx'
    refine ⟨x, x' / D.paramUnit, hx, hv, ?_, restore _ _ hu hv ?_⟩
    · rw [if_pos hlo, Units.val_div_eq_div_val, hx', show (D.paramUnit : D.E) = D.β from rfl,
        add_div, div_self (show D.β ≠ 0 from D.paramUnit.ne_zero)]
    · rw [he, hχ.2.2, mul_comm (ξ A.paramUnit)]
  have hhi : m < 3 * (ν.conductor - 1) :=
    lt_of_le_of_ne (not_lt.mp hlo) (fun he => hp ⟨_, he⟩)
  have hc0 : c ≠ 0 := by
    rcases hlin.1 with ⟨hd, _⟩ | ⟨_, ho⟩
    · omega
    · apply (ord_ne_top_iff F).mp
      rw [ho]
      exact WithTop.coe_ne_top
  let t := Units.mk0 c hc0
  obtain ⟨hu, hv, he⟩ := A.boundary_high_twist D ψ h hm hs g hAD hc htr
    ν c hlin hhi x hx x' hx' t rfl
  refine ⟨x, x' / D.scalarUnits t, hx, hv, ?_, restore _ _ hu hv ?_⟩
  · rw [if_neg hlo, Units.val_div_eq_div_val, hx',
      show (D.scalarUnits t : D.E) = algebraMap F D.E c from rfl, add_div,
      div_self ((map_ne_zero_iff _ (algebraMap F D.E).injective).mpr hc0), add_comm]
  · rw [he, hχ.2.1]
    ac_rfl

end GL3LLC.CubicParameter
