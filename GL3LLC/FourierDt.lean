import GL3LLC.LaurentResidueCharacter

/-!
# The additive character for the differential `dt`

For a finite residue field and a nontrivial additive character the Laurent
residue gives a character of conductor zero. On the denominator prescribed
by the multiplicative conductor the Gauss summand reads a single coefficient.
-/

open LanglandsFirstMainLemma Filter Topology
open scoped LaurentSeries GL3LLC.CloseFields

namespace GL3LLC.Fourier

open HahnSeries CloseFields

noncomputable section

variable (k : Type) [Field k] [Finite k] (Ψ : FiniteAddChar k) (hΨ : Ψ ≠ 1)

/-- The Laurent variable viewed in the multiplicative group of the field. -/
def parameterUnit : k⸨X⸩ˣ := Units.mk0 (single (1 : ℤ) (1 : k)) (single_ne_zero one_ne_zero)

omit [Finite k] in
@[simp] theorem parameterUnit_val : (parameterUnit k : k⸨X⸩) = single 1 1 := rfl

@[simp] theorem parameterUnit_ord : ord k⸨X⸩ (parameterUnit k : k⸨X⸩) = 1 := by
  rw [parameterUnit_val, laurent_ord_monomial]
  rfl

private def dtChar : AddChar k⸨X⸩ ℂˣ where
  toFun x := ⟨Ψ (x.coeff (-1)), Ψ (-x.coeff (-1)),
    by rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one],
    by rw [← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one]⟩
  map_zero_eq_one' := by
    apply Units.ext
    change Ψ ((0 : k⸨X⸩).coeff (-1)) = 1
    rw [coeff_zero, AddChar.map_zero_eq_one]
  map_add_eq_mul' x y := by
    apply Units.ext
    change Ψ ((x+y).coeff (-1)) = Ψ (x.coeff (-1)) * Ψ (y.coeff (-1))
    rw [coeff_add, AddChar.map_add_eq_mul]

private theorem dtChar_trivial (x : k⸨X⸩) (hx : x ∈ lattice k⸨X⸩ 0) : dtChar k Ψ x = 1 := by
  apply Units.ext
  change Ψ (x.coeff (-1)) = 1
  rw [coeff_zero_of_mem_lattice k hx (show (-1 : ℤ) < 0 by decide), AddChar.map_zero_eq_one]

private theorem dtChar_continuous : Continuous (dtChar k Ψ) := by
  rw [continuous_iff_continuousAt]
  intro x
  have h : Tendsto (fun y => y - x) (𝓝 x) (𝓝 0) := by
    have hh : Continuous (fun y => y - x) := continuous_id.sub continuous_const
    simpa using hh.tendsto x
  apply tendsto_const_nhds.congr'
  filter_upwards [h ((lattice_isOpen k⸨X⸩ 0).mem_nhds (zero_mem _))] with y hy
  have he := dtChar_trivial k Ψ (y - x) hy
  rw [AddChar.map_sub_eq_div, div_eq_one] at he
  exact he.symm

/-- The additive character for the differential `dt`, evaluated on the residue
of `x dt`. -/
def psiDt : LocalAddCharData k⸨X⸩ where
  character := ⟨dtChar k Ψ, dtChar_continuous k Ψ⟩
  conductor := 0
  isConductor := by
    apply IsAdditiveConductor.of_boundary
    · rw [neg_zero]
      exact dtChar_trivial k Ψ
    · rw [neg_zero, zero_sub]
      intro hvan
      obtain ⟨a, ha⟩ := AddChar.ne_one_iff.mp hΨ
      have hx : single (-1 : ℤ) a ∈ lattice k⸨X⸩ (-1) := by
        apply (laurent_mem_lattice_iff k _ _).mpr
        exact fun _ hi => coeff_single_of_ne hi.ne
      have he : Ψ ((single (-1 : ℤ) a).coeff (-1)) = 1 := congrArg Units.val (hvan _ hx)
      rw [coeff_single_same] at he
      exact ha he

@[simp] theorem psiDt_conductor : (psiDt k Ψ hΨ).conductor = 0 := rfl

theorem psiDt_apply (x : k⸨X⸩) : ((psiDt k Ψ hΨ).character x : ℂ) = Ψ (x.coeff (-1)) := rfl

variable (χ : LocalQuasiCharData k⸨X⸩)

/-- The canonical denominator for the rank-one sum with the `dt` character. -/
def gammaDt : AdmissibleGamma k⸨X⸩ χ (psiDt k Ψ hΨ) :=
  ⟨parameterUnit k ^ χ.conductor, by
    rw [Units.val_pow_eq_pow_val, ord_pow, parameterUnit_ord, psiDt_conductor, add_zero]
    simp⟩

@[simp] theorem gammaDt_val :
    (gammaDt k Ψ hΨ χ : k⸨X⸩ˣ) = parameterUnit k ^ χ.conductor := rfl

theorem gammaDt_coe :
    ((gammaDt k Ψ hΨ χ : k⸨X⸩ˣ) : k⸨X⸩) = single (χ.conductor : ℤ) 1 := by
  rw [gammaDt_val, Units.val_pow_eq_pow_val, parameterUnit_val, single_pow]
  simp

/-- Taking the residue of `u dt / t^a` selects the coefficient at `a - 1`. -/
theorem finiteGaussSummand_dt (u : unitFiltration k⸨X⸩ 0) :
    finiteGaussSummand χ (psiDt k Ψ hΨ) (gammaDt k Ψ hΨ χ)
      (unitFiltrationQuotientMk k⸨X⸩ (Nat.zero_le χ.conductor) u) =
    Ψ ((u.val : k⸨X⸩).coeff ((χ.conductor : ℤ) - 1)) * (χ.character u.val : ℂ)⁻¹ := by
  rw [finiteGaussSummand_mk, finiteGaussSummandRepresentative, psiDt_apply, gammaDt_coe,
    div_eq_mul_inv, inv_single, inv_one, coeff_mul_single, mul_one]
  rw [show (-1 : ℤ) - -(χ.conductor : ℤ) = (χ.conductor : ℤ) - 1 by omega]

end

end GL3LLC.Fourier
