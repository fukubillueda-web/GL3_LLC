import LanglandsFirstMainLemma.Delta.FiniteDefinition
import LanglandsFirstMainLemma.Lamprecht.FiniteDuality

/-!
# Norm of the local finite Gauss sum

For a ramified character of exact conductor `m`, additive duality on the
quotient of integral elements modulo depth `m` gives Fourier inversion
at the identity unit. The transform vanishes off the unit classes, and
the remaining terms sum to the Gauss sum times its complex conjugate.
-/

open LanglandsFirstMainLemma
open scoped ComplexConjugate

namespace GL3LLC.Fourier

noncomputable section

variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  (χ : LocalQuasiCharData F) (ψ : LocalAddCharData F) (γ : AdmissibleGamma F χ ψ)

/-- Fourier inversion at the identity on a finite additive group. On the image
of the units the transform is a multiplicative translate of its value at one.
Outside that image a nontrivial stabilizer forces the transform to vanish. -/
private theorem inversion_at_one {A U : Type} [AddCommGroup A] [Fintype A]
    [Group U] [Fintype U] (j : U → A) (hj : Function.Injective j)
    (P : U → AddChar A ℂ) (hP : Function.Injective P)
    (hp : ∀ u v, P u (j v) = P (u * v) (j 1))
    (f : U →* ℂ) (hf : ∀ u, ‖f u‖ = 1)
    (hz : ∀ y ∉ Set.range j, ∃ v : U, f v ≠ 1 ∧ ∀ u, P (u * v) y = P u y) :
    ‖∑ u, P u (j 1) * (f u)⁻¹‖ ^ 2 = (Nat.card A : ℝ) := by
  classical
  let S : A → ℂ := fun y => ∑ u, P u y * (f u)⁻¹
  have h0 (v : U) : f v ≠ 0 := by
    intro h
    simpa [h] using hf v
  have htranslate (v : U) (x y : A) (h : ∀ u, P (u * v) x = P u y) :
      S y = S x * f v := by
    unfold S
    rw [← Equiv.sum_comp (Equiv.mulRight v) (fun u => P u x * (f u)⁻¹), Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro u _
    change _ = P (u * v) x * (f (u * v))⁻¹ * f v
    rw [h, map_mul, mul_inv, mul_assoc, mul_assoc,
      inv_mul_cancel₀ (h0 v), mul_one]
  have hvan (y : A) (hy : y ∉ Set.range j) : S y = 0 := by
    obtain ⟨v, hv, he⟩ := hz y hy
    by_contra h
    exact hv ((mul_eq_left₀ h).mp (htranslate v y y he).symm)
  have he : S (j 1) * conj (S (j 1)) = ∑ y, S y * P 1 (-y) := by
    conv_lhs =>
      arg 2
      unfold S
      rw [map_sum]
    rw [Finset.mul_sum]
    apply Fintype.sum_of_injective j hj
    · intro y hy
      rw [hvan y hy, zero_mul]
    intro v
    have hv := htranslate v (j 1) (j v) (fun u => (hp u v).symm)
    rw [hv, map_mul, ← Complex.inv_eq_conj ((P v).norm_apply (j 1)),
      ← Complex.inv_eq_conj (show ‖(f v)⁻¹‖ = 1 by rw [norm_inv, hf, inv_one]),
      inv_inv, AddChar.map_neg_eq_inv, hp 1 v, one_mul]
    ac_rfl
  have hi : ∑ y, S y * P 1 (-y) = (Fintype.card A : ℂ) := by
    unfold S
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm, Finset.sum_eq_single (1 : U)]
    · simp only [map_one, inv_one, mul_one, ← AddChar.map_add_eq_mul,
        add_neg_cancel, AddChar.map_zero_eq_one, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]
    · intro u _ hu
      have hn : P u / P 1 ≠ 1 := fun h => hu (hP (div_eq_one.mp h))
      calc
        _ = (∑ y, (P u / P 1) y) * (f u)⁻¹ := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro y _
          rw [AddChar.div_apply, mul_right_comm]
        _ = 0 := by rw [AddChar.sum_eq_zero_of_ne_one hn, zero_mul]
    · simp
  apply Complex.ofReal_injective
  change (↑(‖S (j 1)‖ ^ 2) : ℂ) = _
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, he, hi,
    Nat.card_eq_fintype_card, Complex.ofReal_natCast]

private abbrev UQ := UnitFiltrationQuotient F 0 χ.conductor (Nat.zero_le _)
private abbrev AQ := LatticeQuotient F 0 (χ.conductor : ℤ) (Int.natCast_nonneg _)
private abbrev umk := unitFiltrationQuotientMk F (Nat.zero_le χ.conductor)
private abbrev amk := latticeQuotientMk F (Int.natCast_nonneg χ.conductor)

private theorem integral_unit (u : unitFiltration F 0) :
    (u.val : F) ∈ lattice F 0 := by
  rw [mem_lattice, (mem_unitGroup_iff_ord_eq_zero F u.val).mp u.property]
  exact le_rfl

/-- The inclusion of units into the underlying additive quotient, with
indices allowing either factor of the perfect pairing. -/
private def includeUnits {i j : ℤ} (hij : i ≤ j) (hi : i = 0) (hj : j = χ.conductor) :
    UQ F χ → LatticeQuotient F i j hij :=
  unitFiltrationQuotientLift F (Nat.zero_le χ.conductor)
    (fun u => latticeQuotientMk F hij ⟨u.val, by rw [hi]; exact integral_unit F u⟩)
    (fun _ _ h => (latticeQuotientMk_eq_mk_iff_congruentAtDepth F hij).mpr (hj.symm ▸ h))

private theorem includeUnits_mk {i j : ℤ} (hij : i ≤ j) (hi : i = 0) (hj : j = χ.conductor)
    (u : unitFiltration F 0) :
    includeUnits F χ hij hi hj (umk F χ u) =
      latticeQuotientMk F hij ⟨u.val, by rw [hi]; exact integral_unit F u⟩ := by
  rw [includeUnits, umk, unitFiltrationQuotientLift_mk]

private theorem includeUnits_injective {i j : ℤ}
    (hij : i ≤ j) (hi : i = 0) (hj : j = χ.conductor) :
    Function.Injective (includeUnits F χ hij hi hj) := by
  intro x y h
  obtain ⟨u, rfl⟩ := unitFiltrationQuotientMk_surjective F (Nat.zero_le χ.conductor) x
  obtain ⟨v, rfl⟩ := unitFiltrationQuotientMk_surjective F (Nat.zero_le χ.conductor) y
  rw [includeUnits_mk, includeUnits_mk, latticeQuotientMk_eq_mk_iff_congruentAtDepth] at h
  rw [unitFiltrationQuotientMk_eq_mk_iff_congruentAtDepth]
  exact hj ▸ h

private abbrev unitIndex : UQ F χ → AQ F χ :=
  includeUnits F χ (Int.natCast_nonneg χ.conductor) rfl rfl

private def additivePhase : UQ F χ → AddChar (AQ F χ) ℂ :=
  (lamprechtPairingLeft F ψ (Int.natCast_nonneg χ.conductor) γ.val γ.property) ∘
    includeUnits F χ (sub_le_sub_left (Int.natCast_nonneg χ.conductor) (χ.conductor : ℤ))
      (sub_self _) (sub_zero _)

private theorem additivePhase_mk (u : unitFiltration F 0) (y : lattice F 0) :
    additivePhase F χ ψ γ (umk F χ u) (amk F χ y) =
      (ψ.character ((u.val : F) * (y : F) / (γ.val : F)) : ℂ) := by
  rw [additivePhase, Function.comp_apply, includeUnits_mk, amk,
    lamprechtPairingLeft_apply, lamprechtPairing_mk_mk]

private theorem additivePhase_injective : Function.Injective (additivePhase F χ ψ γ) :=
  (lamprechtPairingLeft_bijective F ψ (Int.natCast_nonneg χ.conductor)
    γ.val γ.property).injective.comp (includeUnits_injective F χ _ _ _)

private theorem additivePhase_unit (u v : unitFiltration F 0) :
    additivePhase F χ ψ γ (umk F χ u) (unitIndex F χ (umk F χ v)) =
      (ψ.character ((u.val : F) * (v.val : F) / (γ.val : F)) : ℂ) := by
  rw [unitIndex, includeUnits_mk, additivePhase_mk]

private theorem additivePhase_one (u : unitFiltration F 0) :
    additivePhase F χ ψ γ (umk F χ u) (unitIndex F χ 1) =
      (ψ.character ((u.val : F) / (γ.val : F)) : ℂ) := by
  simpa only [map_one, OneMemClass.coe_one, Units.val_one, mul_one] using
    additivePhase_unit F χ ψ γ u 1

private theorem additivePhase_mul (u v : UQ F χ) :
    additivePhase F χ ψ γ u (unitIndex F χ v) =
      additivePhase F χ ψ γ (u * v) (unitIndex F χ 1) := by
  obtain ⟨a, rfl⟩ := unitFiltrationQuotientMk_surjective F (Nat.zero_le χ.conductor) u
  obtain ⟨b, rfl⟩ := unitFiltrationQuotientMk_surjective F (Nat.zero_le χ.conductor) v
  rw [additivePhase_unit, ← unitFiltrationQuotientMk_mul, additivePhase_one]
  rfl

private def unitCharacter : UQ F χ →* ℂ := by
  let f : UQ F χ → ℂ := unitFiltrationQuotientLift F (Nat.zero_le χ.conductor)
    (fun u => (χ.character u.val : ℂ)) (by
      intro u v h
      have hχ := χ.isConductor.trivial _ ((div_mem_unitFiltration_iff_congruentAtDepth
        F χ.conductor u.val v.val u.property v.property).mpr h)
      rw [map_div, div_eq_one] at hχ
      rw [hχ])
  have hf (u : unitFiltration F 0) : f (umk F χ u) = (χ.character u.val : ℂ) := by
    unfold f
    rw [umk, unitFiltrationQuotientLift_mk]
  refine ⟨⟨f, ?_⟩, ?_⟩
  · simpa only [map_one, OneMemClass.coe_one, Units.val_one] using hf 1
  intro x y
  change f (x * y) = f x * f y
  obtain ⟨u, rfl⟩ := unitFiltrationQuotientMk_surjective F (Nat.zero_le χ.conductor) x
  obtain ⟨v, rfl⟩ := unitFiltrationQuotientMk_surjective F (Nat.zero_le χ.conductor) y
  rw [← unitFiltrationQuotientMk_mul, hf, hf, hf, Subgroup.coe_mul, map_mul, Units.val_mul]

private theorem unitCharacter_mk (u : unitFiltration F 0) :
    unitCharacter F χ (umk F χ u) = (χ.character u.val : ℂ) := by
  simp only [unitCharacter, MonoidHom.coe_mk, OneHom.coe_mk, umk,
    unitFiltrationQuotientLift_mk]

private theorem unitCharacter_norm (u : UQ F χ) : ‖unitCharacter F χ u‖ = 1 := by
  obtain ⟨v, rfl⟩ := unitFiltrationQuotientMk_surjective F (Nat.zero_le χ.conductor) u
  rw [unitCharacter_mk]
  exact quasiChar_norm_eq_one_of_mem_unitFiltration_zero χ v

private theorem nonunit_mem (y : lattice F 0)
    (hy : amk F χ y ∉ Set.range (unitIndex F χ)) : (y : F) ∈ lattice F 1 := by
  by_contra h
  have hzero : ord F (y : F) = 0 := by
    have hy0 := (mem_lattice F).mp y.property
    rw [mem_lattice] at h
    obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp
      (show ord F (y : F) ≠ ⊤ by intro he; exact h (he.symm ▸ le_top))
    rw [← hr, WithTop.coe_le_coe] at h hy0
    rw [← hr, show r = 0 by omega, WithTop.coe_zero]
  let u : Fˣ := Units.mk0 (y : F) ((ord_ne_top_iff F).mp (by simp [hzero]))
  let v : unitFiltration F 0 := ⟨u, (mem_unitGroup_iff_ord_eq_zero F u).mpr hzero⟩
  apply hy
  refine ⟨umk F χ v, ?_⟩
  rw [unitIndex, includeUnits_mk]
  rfl

private theorem sub_one_mem {d : ℕ} (u : Fˣ) (hu : u ∈ unitFiltration F d) :
    (u : F) - 1 ∈ lattice F (d : ℤ) := by
  cases d with
  | zero =>
      rw [Nat.cast_zero]
      exact sub_mem_lattice F (integral_unit F ⟨u, hu⟩) (by simp)
  | succ d => exact (mem_unitFiltration_succ_iff_sub_mem_lattice F d u).mp hu

/-- Exact conductor supplies the stabilizer on the nonunit frequencies,
including the conductor-one case where it is a residue unit. -/
private theorem nonunit_stabilizer (hχ : 0 < χ.conductor)
    (y : AQ F χ) (hy : y ∉ Set.range (unitIndex F χ)) :
    ∃ v : UQ F χ, unitCharacter F χ v ≠ 1 ∧
      ∀ u, additivePhase F χ ψ γ (u * v) y = additivePhase F χ ψ γ u y := by
  obtain ⟨z, rfl⟩ := latticeQuotientMk_surjective F (Int.natCast_nonneg χ.conductor) y
  have hz := nonunit_mem F χ z hy
  obtain ⟨v, hv, hne⟩ := χ.isConductor.exists_ne_one_of_lt
    (r := χ.conductor - 1) (by omega)
  let w : unitFiltration F 0 := ⟨v, unitFiltration_antitone F (Nat.zero_le _) hv⟩
  refine ⟨umk F χ w, ?_, ?_⟩
  · rw [unitCharacter_mk]
    exact fun h => hne (Units.ext h)
  intro u
  obtain ⟨a, rfl⟩ := unitFiltrationQuotientMk_surjective F (Nat.zero_le χ.conductor) u
  rw [umk, ← unitFiltrationQuotientMk_mul, additivePhase_mk, additivePhase_mk,
    Subgroup.coe_mul, Units.val_mul]
  apply congrArg Units.val
  suffices h : ψ.character ((a.val : F) * (w.val : F) * (z : F) / (γ.val : F) -
      (a.val : F) * (z : F) / (γ.val : F)) = 1 by
    exact div_eq_one.mp ((ψ.character.toAddChar.map_sub_eq_div
      ((a.val : F) * (w.val : F) * (z : F) / (γ.val : F))
      ((a.val : F) * (z : F) / (γ.val : F))).symm.trans h)
  rw [show (a.val : F) * (w.val : F) * (z : F) / (γ.val : F) -
      (a.val : F) * (z : F) / (γ.val : F) =
      ((a.val : F) * ((v : F) - 1) * (z : F)) / (γ.val : F) by
        change (a.val : F) * (v : F) * _ / _ - _ = _
        ring]
  apply (ψ.trivialOnLattice_iff (-ψ.conductor)).mpr le_rfl
  rw [div_mem_lattice_iff F _ _ _ _ γ.property]
  have he : (χ.conductor : ℤ) + ψ.conductor + -ψ.conductor =
      0 + ((χ.conductor - 1 : ℕ) : ℤ) + 1 := by omega
  rw [he]
  exact mul_mem_lattice F (mul_mem_lattice F (integral_unit F a) (sub_one_mem F v hv)) hz

private theorem summand_eq (u : UQ F χ) : finiteGaussSummand χ ψ γ u =
    additivePhase F χ ψ γ u (unitIndex F χ 1) * (unitCharacter F χ u)⁻¹ := by
  obtain ⟨v, rfl⟩ := unitFiltrationQuotientMk_surjective F (Nat.zero_le χ.conductor) u
  rw [finiteGaussSummand_mk, finiteGaussSummandRepresentative,
    additivePhase_one, unitCharacter_mk]

private theorem sum_terms :
    letI := unitFiltrationQuotientFintype F (Nat.zero_le χ.conductor)
    finiteGaussSum χ ψ γ =
      ∑ u : UQ F χ, additivePhase F χ ψ γ u (unitIndex F χ 1) * (unitCharacter F χ u)⁻¹ := by
  letI := unitFiltrationQuotientFintype F (Nat.zero_le χ.conductor)
  unfold finiteGaussSum
  exact Finset.sum_congr rfl fun u _ => summand_eq F χ ψ γ u

private theorem sum_norm (hχ : 0 < χ.conductor) :
    letI := unitFiltrationQuotientFintype F (Nat.zero_le χ.conductor)
    ‖∑ u : UQ F χ, additivePhase F χ ψ γ u (unitIndex F χ 1) * (unitCharacter F χ u)⁻¹‖ ^ 2 =
      (Nat.card (AQ F χ) : ℝ) := by
  letI := latticeQuotientFintype F (Int.natCast_nonneg χ.conductor)
  letI := unitFiltrationQuotientFintype F (Nat.zero_le χ.conductor)
  exact inversion_at_one (unitIndex F χ)
    (includeUnits_injective F χ (Int.natCast_nonneg χ.conductor) rfl rfl)
    (additivePhase F χ ψ γ) (additivePhase_injective F χ ψ γ) (additivePhase_mul F χ ψ γ)
    (unitCharacter F χ) (unitCharacter_norm F χ) (nonunit_stabilizer F χ ψ γ hχ)

/-- The squared norm of the primitive local Gauss sum is the cardinality
of the additive quotient at the multiplicative conductor. -/
theorem finiteGaussSum_norm_sq (hχ : 0 < χ.conductor) :
    ‖finiteGaussSum χ ψ γ‖ ^ 2 = (residueCard F : ℝ) ^ χ.conductor := by
  rw [sum_terms F χ ψ γ, sum_norm F χ ψ γ hχ]
  rw [AQ, latticeQuotient_card, sub_zero, Int.toNat_natCast, Nat.cast_pow]

end

end GL3LLC.Fourier
