import GL3LLC.MixedReduction

/-!
# High twists of the depressed automorphic model

At 2d > m the factor 1 + β/c is in the domain of the adapted
trace formula. The norm of the shifted parameter differs from c³
by a factor annihilated by the twisting character.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.CubicParameter

open GodementJacquet AutomorphicCubic IwahoriDeterminantPhase
open ArtinTraceCharacter CubicResidueData CubicStationaryArithmetic
open Section17Supercuspidal Section17ClassicalDepth

variable {F V : Type} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [AddCommGroup V] [Module ℂ V] {m : ℕ}
  (A : CubicParameter F m) (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1)
  (hchar : residueCharacteristic F = 3) (hp : ¬ 3 ∣ m)
  (s : F) (heq : A.Depressed A.N s)
  (hs : s = 0 ∨ ord F s = ((-((m/2:ℕ):ℤ):ℤ):WithTop ℤ))
  (had : A.IsAdapted ψ) (ρ : Representation ℂ (Group3 F) V)
  (ξ : ContinuousQuasiChar A.E) (hmod : A.Model ψ ρ ξ)
  (d : ℕ) (hd : m < 2*d) (t : Fˣ)
  (ht : ord F (t:F) = ((-(d:ℤ):ℤ):WithTop ℤ))
  (x : A.Eˣ) (hx : (x:A.E) = A.β + algebraMap F A.E (t:F))

omit [CharZero F] in
include hp heq hs hd ht hx in
theorem high_norm_ratio : normUnits F A.E x / t^3 ∈ unitFiltration F (d+1) := by
  rw [mem_unitFiltration_succ_iff_sub_mem_lattice, Units.val_div_eq_div_val, Units.val_pow_eq_pow_val]
  change Algebra.norm F (x:A.E) / (t:F)^3 - 1 ∈ _
  have ht2 : ord F ((t:F)^2) = ((-2*(d:ℤ) : ℤ):WithTop ℤ) := by
    rw [ord_pow, ht, ← WithTop.coe_nsmul, nsmul_eq_mul, WithTop.coe_eq_coe]
    push_cast
    ring
  have ht3 : ord F ((t:F)^3) = ((-3*(d:ℤ) : ℤ):WithTop ℤ) := by
    rw [ord_pow, ht, ← WithTop.coe_nsmul, nsmul_eq_mul, WithTop.coe_eq_coe]
    push_cast
    ring
  have hval : Algebra.norm F (x:A.E) / (t:F)^3 - 1 =
      A.N / (t:F)^3 + s / (t:F)^2 := by
    rw [hx, A.depressed_norm hp A.N s heq]
    field_simp
    ring
  rw [hval]
  apply add_mem_lattice F
  · have hN : ord F A.N = ((-(m:ℤ):ℤ):WithTop ℤ) := A.norm_order
    rw [div_mem_lattice_iff F _ _ _ _ ht3, mem_lattice, hN, WithTop.coe_le_coe]
    omega
  · rcases hs with rfl | hs
    · rw [zero_div]
      exact zero_mem _
    rw [div_mem_lattice_iff F _ _ _ _ ht2, mem_lattice, hs, WithTop.coe_le_coe]
    omega

include hψ hp heq hs had hd ht hx in
theorem high_character_value
    (hξ : Agrees F A.E A.degree A.res A.pi A.uniformizer m A.θ ξ) :
    ξ x = ξ (A.scalarUnits t) := by
  have hm : 0 < m := Nat.pos_of_ne_zero fun hz => hp (by simp [hz])
  have hval : ((x / A.scalarUnits t : A.Eˣ):A.E) - 1 = A.β / algebraMap F A.E (t:F) := by
    rw [Units.val_div_eq_div_val, hx]
    change (_ + _) / algebraMap F A.E (t:F) - 1 = _
    have hn : algebraMap F A.E (t:F) ≠ 0 := (A.scalarUnits t).ne_zero
    rw [add_div, div_self hn, add_sub_cancel_right]
  have hc : ord A.E (algebraMap F A.E (t:F)) = ((-3*(d:ℤ) : ℤ):WithTop ℤ) := by
    rw [ord_algebraMap, ht, ramification_three F A.E A.degree A.res, ← WithTop.coe_nsmul,
      nsmul_eq_mul, WithTop.coe_eq_coe]
    push_cast
    ring
  have hu : x / A.scalarUnits t ∈ unitFiltration A.E ((m+1)/2) := by
    apply unitFiltration_antitone A.E (show (m+1)/2 ≤ m/2+1 by omega)
    rw [mem_unitFiltration_succ_iff_sub_mem_lattice, hval,
      div_mem_lattice_iff A.E _ _ _ _ hc, mem_lattice, A.beta_order, WithTop.coe_le_coe]
    omega
  have he := A.adapted_linear ψ hm had ξ hξ _ hu
  rw [map_div, traceAddCharData_apply, hval, ← mul_div_assoc, ← pow_two,
    div_eq_mul_inv (A.β ^ 2), ← map_inv₀, mul_comm (A.β ^ 2), ← Algebra.smul_def, map_smul, smul_eq_mul,
    A.depressed_trace_sq hp A.N s heq] at he
  rw [← div_eq_one, he]
  apply (ψ.trivialOnLattice_iff 1).mpr (by omega)
  rw [show (t:F)⁻¹ * (-2*s) = -2*(s/(t:F)) by ring]
  have h2 : (-2:F) ∈ lattice F 0 := by
    rw [mem_lattice_zero_iff]
    exact neg_mem (ofNat_mem _ 2)
  have hz : s/(t:F) ∈ lattice F 1 := by
    rcases hs with rfl | hs
    · rw [zero_div]
      exact zero_mem _
    rw [div_mem_lattice_iff F _ _ _ _ ht, mem_lattice, hs, WithTop.coe_le_coe]
    omega
  exact mul_mem_lattice F h2 hz

include hψ hchar hp heq hs had hmod in
set_option maxHeartbeats 1000000 in
/-- Automorphic assertion of cyclic-equality-high. Any ordinary
linearizer can be used in this equality. -/
theorem high_automorphic_at (ν : LocalQuasiCharData F) (hhi : m < 2*(ν.conductor-1))
    (c : Fˣ) (hlin : TwistCoefficient F ψ ν (c:F)) :
    swanConductor F (twist F ρ ν.character) = 3*(ν.conductor-1) ∧
    ∀ (Γ : AdmissibleGamma F ν ψ) (z : ℂ),
      epsilon F (twist F ρ ν.character) ψ z =
        (ξ (A.scalarUnits c) : ℂ)⁻¹ * LocalWeil.lineEpsilon F ν ψ Γ z ^ 3 := by
  have hm : 0 < m := Nat.pos_of_ne_zero fun hz => hp (by simp [hz])
  have hc := (hlin.1.resolve_left (by rintro ⟨h,_⟩; omega)).2
  have hn : A.β + algebraMap F A.E (c:F) ≠ 0 := by
    apply (ord_ne_top_iff A.E).mp
    rw [shift_order F A.E A.degree A.res m hp A.β A.order ψ ν (c:F) hlin]
    exact WithTop.coe_ne_top
  let x := Units.mk0 _ hn
  have hx : (x:A.E) = A.β + algebraMap F A.E (c:F) := rfl
  obtain ⟨hag,I,η,hη,hi⟩ := hmod
  have hρ := adapted_supercuspidal F A.E A.degree A.res A.pi A.uniformizer m hm hp ψ hψ
    hchar A.β A.order ξ I η hη ρ hi
  obtain ⟨hsw,_,hhigh⟩ := automorphic_factors F A.E A.degree A.res A.pi A.uniformizer
    ψ hψ m hm A.β A.order ξ I η hη ρ hi hρ ν (c:F) hlin x hx hchar hp
  obtain ⟨u,hu,hv⟩ := hhigh (by omega)
  have he : u = c := Units.ext hu
  subst u
  have hnorm := ν.isConductor.trivial _ (unitFiltration_antitone F (by omega)
    (A.high_norm_ratio hp s heq hs _ hhi c hc x hx))
  have hval := A.high_character_value ψ hψ hp s heq hs had ξ _ hhi c hc x hx hag
  refine ⟨hsw.trans (max_eq_right (by omega)), fun Γ z => ?_⟩
  rw [hv Γ z, hval, A.depressed_trace hp A.N s heq, hnorm]
  simp

include hψ hchar hp heq hs had hmod in
theorem high_automorphic (ν : LocalQuasiCharData F) (hhi : m < 2*(ν.conductor-1)) :
    ∃ c : Fˣ, ord F (c:F) = ((-((ν.conductor-1:ℕ):ℤ)):WithTop ℤ) ∧
      TwistCoefficient F ψ ν (c:F) ∧
      swanConductor F (twist F ρ ν.character) = 3*(ν.conductor-1) ∧
      ∀ (Γ : AdmissibleGamma F ν ψ) (z : ℂ),
        epsilon F (twist F ρ ν.character) ψ z =
          (ξ (A.scalarUnits c) : ℂ)⁻¹ * LocalWeil.lineEpsilon F ν ψ Γ z ^ 3 := by
  obtain ⟨c,hlin⟩ := exists_twistCoefficient F hchar ψ hψ ν
  have hc := (hlin.1.resolve_left (by rintro ⟨h,_⟩; omega)).2
  let t := Units.mk0 c ((ord_ne_top_iff F).mp (by rw [hc]; simp))
  exact ⟨t,hc,hlin,A.high_automorphic_at ψ hψ hchar hp s heq hs had ρ ξ hmod ν hhi t hlin⟩

end GL3LLC.CubicParameter
