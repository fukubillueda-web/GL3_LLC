import GL3LLC.ArtinBlocks

/-!
# Rank-one Weil factors and the inertia determinant

The Artin formula for one line determines both its conductor and its central
value. Reciprocity identifies inertia invariants with the whole line for
unramified characters and the zero subspace for positive conductor.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.Fourier

open LocalWeil FiniteGaloisRepresentations

noncomputable section

variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] (χ : LocalQuasiCharData F)

local notation "V" => lineRep (lift F χ.character)

theorem smooth_line : smooth F V := by
  obtain ⟨S, hS⟩ := smooth_lift F χ.character
  refine ⟨S, fun g hg => LinearMap.ext fun v => ?_⟩
  change (lift F χ.character g : ℂ) • v = v
  rw [hS g hg, Units.val_one, one_smul]

theorem irreducible_line : Irreducible F V := by
  refine ⟨fun U _ => ?_, by rw [lineRep_finrank]; decide⟩
  by_cases h : Module.finrank ℂ U = 0
  · exact Or.inl (Submodule.finrank_eq_zero.mp h)
  right
  apply Submodule.eq_top_of_finrank_eq
  have hu := U.finrank_le
  rw [lineRep_finrank] at hu ⊢
  omega

private theorem canonical_eq :
    canonicalLocalQuasiCharData F χ.character = χ := by
  obtain ⟨η, m, hm⟩ := χ
  have h : (canonicalLocalQuasiCharData F η).conductor = m :=
    (canonicalLocalQuasiCharData F η).isConductor.unique hm
  subst m
  rfl

/-- Rank-one specialization of the Artin law, for any admissible denominator. -/
theorem epsilon_line (ψ : LocalAddCharData F) (γ : AdmissibleGamma F χ ψ) (s : ℂ) :
    epsilon F V ψ s = lineEpsilon F χ ψ γ s := by
  let T : V ≃ₗ[ℂ] (Fin 1 → ℂ) := (LinearEquiv.funUnique (Fin 1) ℂ ℂ).symm
  have h := Full.artin_lines V (smooth_line F χ) T (fun _ => χ.character)
    (fun _ => 0) (by
      intro g v j
      rw [mul_zero, Complex.cpow_zero, mul_one]
      rfl) ψ s
  rw [h, Fintype.prod_unique, add_zero]
  have hh := Full.characterEps_eq χ.character ψ s
  rw [canonical_eq F χ] at hh
  exact hh γ

theorem line_central (ψ : LocalAddCharData F) (γ : AdmissibleGamma F χ ψ) :
    (central F V ψ : ℂ) = deltaFinite χ ψ γ := by
  rw [← epsilon_half, epsilon_line F χ ψ γ, lineEpsilon_half]

theorem line_artin : artinConductor F V = χ.conductor := by
  obtain ⟨ψ, _⟩ := CubicResidueData.exists_conductor_neg_one F
  obtain ⟨γ⟩ := AdmissibleGamma.exists_admissible (F := F) (χ := χ) (ψ := ψ)
  have h := epsilon_line F χ ψ γ
  simp only [epsilon, lineEpsilon, lineRep_finrank, Nat.cast_one, one_mul] at h
  have he := EpsilonPower.exponent_recovery F (central F V ψ).ne_zero h
  omega

/-- The line has a nonzero inertia invariant precisely at conductor zero. -/
theorem line_inertia_finrank :
    Module.finrank ℂ (inertiaFixed F V) = if χ.conductor = 0 then 1 else 0 := by
  split
  · rename_i hχ
    have htop : inertiaFixed F V = ⊤ := by
      apply top_unique
      intro v _ g hg
      have h : recMap F g ∈ unitFiltration F χ.conductor := by
        rw [hχ, unitFiltration_zero]
        exact recMap_mem_unitGroup_of_mem_inertia F g hg
      change (χ.character (recMap F g) : ℂ) • v = v
      rw [χ.isConductor.trivial _ h, Units.val_one, one_smul]
    rw [htop, finrank_top, lineRep_finrank]
  · rename_i hχ
    obtain ⟨u, hu, hne⟩ := χ.isConductor.exists_ne_one_of_lt (Nat.pos_of_ne_zero hχ)
    rw [unitFiltration_zero] at hu
    obtain ⟨g, rfl⟩ := (reciprocity F).1 u
    have hg := (mem_inertia_iff_recMap_mem_unitGroup F g).mpr hu
    apply Submodule.finrank_eq_zero.mpr
    apply bot_unique
    intro v hv
    rw [Submodule.mem_bot]
    let z : ℂ := v
    have h : (χ.character (recMap F g) : ℂ) * z = z := hv g hg
    by_contra hn
    exact hne (Units.ext (mul_right_cancel₀ (show z ≠ 0 from hn) (h.trans (one_mul _).symm)))

theorem line_swan : swan F V = χ.conductor - 1 := by
  rw [swan, line_artin, lineRep_finrank, line_inertia_finrank]
  split <;> omega

theorem line_inertia_det (g : W F) :
    LinearMap.det (-inertiaFixedAction F V g) =
      if χ.conductor = 0 then -(χ.character (recMap F g) : ℂ) else 1 := by
  have h : -inertiaFixedAction F V g =
      -(χ.character (recMap F g) : ℂ) • (LinearMap.id : Module.End ℂ (inertiaFixed F V)) := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    let z : ℂ := v.val
    exact (neg_mul (χ.character (recMap F g) : ℂ) z).symm
  rw [h, LinearMap.det_smul, LinearMap.det_id, mul_one, line_inertia_finrank]
  split <;> simp

end

end GL3LLC.Fourier
