import GL3LLC.FourierTwist

/-!
# The determinant conductor in rank three

On a tame extension the determinant is obtained by restricting the
cyclic cubic inducing character to scalars. Multiplication of unit
depths by the ramification index bounds its Swan conductor there.
The positive cyclic break makes the resulting inequality strict.
-/

open LanglandsFirstMainLemma
open scoped LaurentSeries GL3LLC.CloseFields

namespace GL3LLC.LocalWeil

open CubicInductionConstant CubicResidueData

/-- The Swan conductor on base scalars, scaled by ramification,
is at most the original character's Swan conductor. -/
theorem scalar_swan_le (T M : Type) [Field T] [Field M]
    [ValuativeRel T] [TopologicalSpace T] [IsNonarchimedeanLocalField T]
    [ValuativeRel M] [TopologicalSpace M] [IsNonarchimedeanLocalField M]
    [Algebra T M] [ValuativeExtension T M] [Module.Finite T M]
    (ξ : LocalQuasiCharData M) (χ : LocalQuasiCharData T)
    (hχ : ∀ u : Tˣ, χ.character u = ξ.character (Units.map (algebraMap T M).toMonoidHom u)) :
    ramificationIndex T M * (χ.conductor - 1) ≤ ξ.conductor - 1 := by
  by_contra! hlt
  have hpos : 0 < χ.conductor - 1 := Nat.pos_of_ne_zero fun hz => by
    rw [hz, mul_zero] at hlt
    omega
  obtain ⟨u, hu, hne⟩ := χ.isConductor.exists_ne_one_of_lt
    (show χ.conductor - 1 < χ.conductor by omega)
  refine hne ((hχ u).trans (ξ.isConductor.trivial _ ?_))
  apply unitFiltration_antitone M (show ξ.conductor ≤ ramificationIndex T M *
    (χ.conductor - 1) by omega)
  have hj := Nat.mul_pos (ramificationIndex_pos T M) hpos
  rw [← Nat.sub_add_cancel hpos, mem_unitFiltration_succ_iff_sub_mem_lattice] at hu
  rw [← Nat.sub_add_cancel hj, mem_unitFiltration_succ_iff_sub_mem_lattice]
  change algebraMap T M (u : T) - 1 ∈ lattice M _
  rw [← map_one (algebraMap T M), ← map_sub, mem_lattice, ord_algebraMap, Nat.sub_add_cancel hj]
  rw [Nat.sub_add_cancel hpos, mem_lattice] at hu
  have hs := nsmul_le_nsmul_right hu (ramificationIndex T M)
  rwa [← WithTop.coe_nsmul, nsmul_eq_mul, ← Nat.cast_mul] at hs

variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] (hchar : residueCharacteristic F = 3)
  (V : FDRep ℂ (W F)) (hs : smooth F V) (hi : Irreducible F V)
  (hd : Module.finrank ℂ V = 3) (hp : ¬ 3 ∣ swan F V)
  (ω : ContinuousQuasiChar F) (hω : determinantCharacter V = lift F ω)

include hchar hs hi hd hp hω

/-- In the tame cyclic presentation the determinant pulls back to
the inducing character restricted to the base of the cubic extension. -/
theorem prime_det_lt :
    3 * ((canonicalLocalQuasiCharData F ω).conductor - 1) < swan F V := by
  letI : CharP (ResidueField F) 3 := by
    have h : ringChar (ResidueField F) = 3 := hchar
    exact h ▸ inferInstanceAs (CharP (ResidueField F) (ringChar (ResidueField F)))
  obtain ⟨ψ, hψ⟩ := exists_conductor_neg_one F
  have hw := irreducible_wild F V ψ hs hi
    (by rw [hd]; exact Nat.prime_three.coprime_iff_not_dvd.mpr hp) 1 (by rw [pow_one, hd, hchar])
  obtain ⟨T, _, _, _, _, _, _, _, _, M, _, _, _, _, _, _, _, _, ξ,
    ⟨k, hk⟩, hdeg, hres, ⟨i⟩, _, b, hb, _, _, hrel⟩ :=
    wild_cyclic_conductor F V hs hw hd ψ hψ
  have ht : ¬ 3 ∣ Module.finrank F T := by
    rw [hk]
    exact fun h => (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h)
  have hr : ramificationIndex T M = 3 := by
    rwa [finrank_eq_ramificationIndex_mul_residueDegree, hres, mul_one] at hdeg
  let ν := canonicalLocalQuasiCharData F ω
  let μ := canonicalLocalQuasiCharData T ν.character.compNorm
  have hμ (u : Tˣ) :
      μ.character u = ξ.character (Units.map (algebraMap T M).toMonoidHom u) := by
    obtain ⟨g, rfl⟩ := (reciprocity T).1 u
    have he := determinant_restrict_iso F T V _ i g
    rw [determinant_induced_of_odd T M (by rw [hdeg]; decide), hω, lift_apply,
      recMap_inclusion] at he
    exact he.symm
  have hsc := scalar_swan_le T M ξ μ hμ
  have hdepth : μ.conductor - 1 = ramificationIndex F T * (ν.conductor - 1) :=
    tame_pullback_swan F T hchar ht ν
  rw [hr, hdepth, mul_left_comm] at hsc
  apply Nat.lt_of_mul_lt_mul_left (a := ramificationIndex F T)
  rw [hrel]
  exact lt_of_le_of_lt hsc (Nat.lt_add_of_pos_right (by omega))

theorem prime_det_bound :
    3 * ((canonicalLocalQuasiCharData F ω).conductor - 1) ≤ swan F V :=
  (prime_det_lt F hchar V hs hi hd hp ω hω).le

end GL3LLC.LocalWeil

namespace GL3LLC.Fourier

open LocalWeil CubicInductionConstant WittPolar

variable {k : Type} [Field k] [Finite k] [CharP k 3]
  (m : ℕ) (hp : ¬ 3 ∣ m) (c : kˣ) (Γ : ContinuousQuasiChar k⸨X⸩) (hΓ : sw Γ = m)
  (ω : ContinuousQuasiChar k⸨X⸩) (hω : determinantCharacter (sigma m hp c Γ hΓ) = lift _ ω)

include hω

theorem sigma_det_lt : 3 * sw ω < m := by
  obtain ⟨hs, hi, hd, hw, _⟩ := basic_properties m hp c Γ hΓ
  have h := prime_det_lt _ (ringChar.eq _ 3) _ hs hi hd (by rwa [hw]) ω hω
  rw [hw] at h
  exact h

theorem sigma_det_bound : 3 * sw ω ≤ m := (sigma_det_lt m hp c Γ hΓ ω hω).le

end GL3LLC.Fourier
