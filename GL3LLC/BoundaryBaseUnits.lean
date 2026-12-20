import GL3LLC.BoundaryKappa

/-!
# Triviality of the correction on base units at the boundary

The different controls the relative error of the norm of a uniformizer
to depth `w`. The absolute difference from its cube has depth `w + 3`.
This gives the congruence at depth `3*w - m + 1` required for the base
unit polynomial comparison, including when `m = 2*w`.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.CubicParameter

open CubicResidueData LocalCorrectionCharacter ResidualCharThree ArtinTraceCharacter

variable {F : Type} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharP (ResidueField F) 3]
  {m : ℕ} (A : CubicParameter F m)
  (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1)
  (w : ℕ) (hdiff : A.HasDifferent w) (hmw : 2*w ≤ m)
  (a : ResidueField F) (k : ContinuousQuasiChar A.E)
  (hk : A.IsCorrection ψ hψ w a k)

local notation "p₃" => (ringChar.eq (ResidueField F) 3)

include hdiff in
private theorem norm_sub_cube (ρ : ringOfIntegers F)
    (hρ : (ρ : F) = Algebra.norm F (A.pi : A.E)) (N : ℕ) (hN : N ≤ w + 3) :
    algebraMap (ringOfIntegers F) (ringOfIntegers A.E) ρ - A.pi ^ 3 ∈
      IsLocalRing.maximalIdeal (ringOfIntegers A.E) ^ N := by
  obtain ⟨_, d, _, hd, _, _, he⟩ :=
    CubicDifferent.cubic_different_norm_depth F A.E A.degree A.res p₃ (by norm_num)
      A.pi A.uniformizer
  have hwd : d = (w : ℤ) + 2 := WithTop.coe_injective (hd.symm.trans hdiff)
  have hx : algebraMap F A.E (ρ : F) / (A.pi : A.E)^3 - 1 ∈ lattice A.E (d - 2) := by
    rw [mem_lattice, hρ]
    exact he
  have hy : (A.pi : A.E)^3 ∈ lattice A.E 3 := by
    rw [mem_lattice, ord_pow, ord_uniformizer A.E A.uniformizer]
    norm_num
  have h := mul_mem_lattice A.E hy hx
  rw [mul_sub, mul_div_cancel₀ _ (pow_ne_zero _ A.uniformizer.ne_zero), mul_one] at h
  apply (mem_maximalIdeal_pow_iff_mem_lattice A.E N _).mpr
  exact lattice_antitone A.E (by omega) h

include hdiff hmw hk

/-- The continuous cubic correction is trivial on all base field units. -/
theorem correction_base_unit (u : Fˣ) (hu : u ∈ unitGroup F) :
    k (Units.map (algebraMap F A.E).toMonoidHom u) = 1 := by
  letI := A.char_zero
  letI := A.residue_three p₃
  obtain ⟨e, he, h3F, h3E, _, _, _, ρ, hρ, W, D, hnrm, _, _, hn, hprec, hH, ho, rfl⟩ := hk
  let n := 3*w - m
  let N := n + 1
  let L := (N + 2) / 3
  have hN : 0 < N := Nat.succ_pos _
  have hNE : (N : ℤ) ≤ 3*e := hprec
  have hL : 0 < L := by unfold L; omega
  have hLe : (L : ℤ) ≤ e := by unfold L; omega
  have h3L : N ≤ 3*L := by unfold L; omega
  have hLi : ∀ i < L, 3*i < N := by unfold L; omega
  have hρE := A.norm_sub_cube w hdiff ρ hnrm N (by unfold N n; omega)
  let uF := unitGroupMulEquivRingOfIntegers F ⟨u, hu⟩
  let uE := Units.map (algebraMap (ringOfIntegers F) (ringOfIntegers A.E)).toMonoidHom uF
  let v := (unitGroupMulEquivRingOfIntegers A.E).symm uE
  obtain ⟨p, hp, hbase⟩ :=
    exists_ringPolynomial_congruent_to_unit F e he h3F L hL hLe ρ hρ uF
  have hp0 := ringPolynomial_coeff_zero_ne_zero_of_unit_congruent
    F e he h3F L hL hLe ρ hρ uF p hbase
  have hring := unitGroupCorrectionCharacter_eq_one_of_base_polynomial F A.E
    e (3*e) he (by omega) h3F h3E (ramification_three F A.E A.degree A.res)
    N L hN hNE hL hLe h3L hLi ρ hρ A.pi A.uniformizer
    (teichmuller_algebraMap_eq_of_residue_char_three F A.E A.res (by infer_instance)) hρE
    (absoluteTraceAddCharThreeUnits (ResidueField A.E) standardPsi0) _ n hn rfl
    hprec hH ho uF p hp hp0 hbase
  have heq : Units.map (algebraMap F A.E).toMonoidHom u = v.val := by
    apply Units.ext
    change (uE.val : A.E) = ((unitGroupMulEquivRingOfIntegers A.E v : ringOfIntegers A.E) : A.E)
    rw [show unitGroupMulEquivRingOfIntegers A.E v = uE from
      (unitGroupMulEquivRingOfIntegers A.E).apply_symm_apply uE]
  rw [heq]
  refine (correctionCharacterOnUnits_of_mem_unitGroup A.E (3*e) (by omega) h3E
    A.pi A.uniformizer (absoluteTraceAddCharThreeUnits (ResidueField A.E) standardPsi0)
      _ n hn hprec hH ho v).trans ?_
  simpa [unitGroupCorrectionCharacter, v, uE] using hring

/-- In particular the correction does not change the prescribed character
on principal units coming from the base field. -/
theorem correction_base_principal (u : Fˣ) (hu : u ∈ unitFiltration F 1) :
    k (Units.map (algebraMap F A.E).toMonoidHom u) = 1 :=
  A.correction_base_unit ψ hψ w hdiff hmw a k hk u (unitFiltration_le_unitGroup F 1 hu)

end GL3LLC.CubicParameter
