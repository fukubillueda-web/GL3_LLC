import GL3LLC.FourierRelativeBasis
import GL3LLC.FourierDeformation

/-!
# The relative norm on a cubic family of Laurent fields

Multiplication in the relative integral algebra specializes in the power
basis in every fiber. Its determinant therefore specializes to the actual
local-field norm. The norm of the source parameter becomes a unit after
inverting the base parameter, allowing every signed Laurent order.
-/

open LanglandsFirstMainLemma
open scoped LaurentSeries PowerSeries Polynomial GL3LLC.CloseFields GL3LLC.Fourier

namespace GL3LLC.Fourier
open HahnSeries LaurentEmbedding

noncomputable section

namespace RelativeBasis

/-- A ring homomorphism carrying a basis to a basis and respecting the scalar
map commutes with the determinants of multiplication. -/
theorem norm_map_of_basis {A B E H : Type} [CommRing A] [CommRing B]
    [CommRing E] [CommRing H] [Algebra A E] [Algebra B H]
    {ι : Type} [Fintype ι] (a : A →+* B) (e : E →+* H)
    (b : Module.Basis ι A E) (c : Module.Basis ι B H)
    (hs : ∀ x : A, e (algebraMap A E x) = algebraMap B H (a x))
    (hb : ∀ i, e (b i) = c i) (x : E) :
    a (Algebra.norm A x) = Algebra.norm B (e x) := by
  classical
  have hr (z : E) (i : ι) : a (b.repr z i) = c.repr (e z) i := by
    have he : e z = ∑ j, a (b.repr z j) • c j := by
      conv_lhs => rw [← b.sum_repr z]
      simp only [map_sum, Algebra.smul_def, map_mul, hs, hb]
    rw [he]
    exact (congrFun (c.repr_sum_self (fun j => a (b.repr z j))) i).symm
  rw [Algebra.norm_eq_matrix_det b, Algebra.norm_eq_matrix_det c, RingHom.map_det]
  congr 1
  ext i j
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, Algebra.leftMulMatrix_apply,
    Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
  change a (b.repr (x * b j) i) = c.repr (e x * c j) i
  rw [hr, map_mul, hb]

variable {R : Type} [CommRing R] (u : R⟦X⟧) (hu : IsUnit u)

/-- The integral norm, viewed in the punctured base ring. -/
def integralNorm : R⟦X⟧ →* R⸨X⸩ :=
  (ofPowerSeries ℤ R).toMonoidHom.comp
    ((Algebra.norm R⟦X⟧).comp (identify 3 (by decide) u).toMonoidHom)

theorem integralNorm_apply (p : R⟦X⟧) :
    integralNorm u p =
      (Algebra.norm R⟦X⟧ (identify 3 (by decide) u p) : R⸨X⸩) := rfl

include hu in
theorem integralNorm_X : IsUnit (integralNorm u PowerSeries.X) := by
  have hx : IsUnit ((PowerSeries.X : R⟦X⟧) : R⸨X⸩) := by
    rw [ofPowerSeries_X]
    exact isUnit_iff_exists_inv.mpr ⟨single (-1) 1, by simp⟩
  have he : integralNorm u PowerSeries.X ^ 3 * integralNorm u u =
      ((PowerSeries.X : R⟦X⟧) : R⸨X⸩) ^ 3 := by
    rw [integralNorm_apply, integralNorm_apply, ← map_pow, ← map_mul, ← map_pow,
      ← map_mul, ← structure_X, Algebra.norm_algebraMap_of_basis
        (powerBasis 3 (by decide) u hu).basis, map_pow]
    change _ ^ Fintype.card (Fin 3) = _
    rw [Fintype.card_fin]
  exact (isUnit_pow_iff (by decide : 3 ≠ 0)).mp
    (IsUnit.mul_iff.mp (he.symm ▸ hx.pow 3)).1

variable {L : Type} [Field L]

private theorem power_map (y : R →+* L) (p : R⟦X⟧) :
    WittLift.map y (p : R⸨X⸩) = (PowerSeries.map y p : L⸨X⸩) := by
  ext i
  rw [WittLift.map_coeff, PowerSeries.coeff_coe, PowerSeries.coeff_coe]
  split
  · exact map_zero y
  · exact (PowerSeries.coeff_map y _ p).symm

include hu in
theorem integralNorm_specialize (y : R →+* L) (t : L⸨X⸩)
    (ht : 0 < t.order) (h3 : t.order = 3)
    (hty : WittLift.map y ((PowerSeries.X ^ 3 * u : R⟦X⟧) : R⸨X⸩) = t)
    (p : R⟦X⟧) :
    WittLift.map y (integralNorm u p) =
      Algebra.norm L⸨X⸩ (Extension.identify t ht (WittLift.map y (p : R⸨X⸩))) := by
  let E := Branch 3 (by decide) u
  let A := identify 3 (by decide) u
  let B := Extension.identify t ht
  let a := (ofPowerSeries ℤ L).comp (PowerSeries.map y)
  let e : E →+* Extension t ht := B.toRingHom.comp (a.comp A.symm.toRingHom)
  let b : Module.Basis (Fin 3) R⟦X⟧ E := (powerBasis 3 (by decide) u hu).basis
  let σ : Fin t.order.toNat ≃ Fin 3 := finCongr (by rw [h3]; rfl)
  let c := (LaurentEmbedding.basis t ht B (Extension.algebraMap_apply t ht)).reindex σ
  have ht' : PowerSeries.map y (PowerSeries.X ^ 3 * u) = LaurentSupport.nonnegativePart t := by
    apply ofPowerSeries_injective (Γ := ℤ)
    rw [← power_map, hty, integral_parameter t ht]
  have he (x : R⟦X⟧) : e (A x) = B (a x) := by
    change B (a (A.symm (A x))) = _
    rw [A.symm_apply_apply]
  have hs (x : R⟦X⟧) : e (algebraMap R⟦X⟧ E x) = algebraMap L⸨X⸩ (Extension t ht) (a x) := by
    rw [structure_map, he, Extension.algebraMap_apply]
    unfold B a
    rw [RingHom.comp_apply, RingHom.comp_apply, embed_powerSeries, ← ht']
    exact congrArg (fun z : L⟦X⟧ => Extension.identify t ht (z : L⸨X⸩))
      (PowerSeries.map_subst (h := y) (hasSubst 3 (by decide) u) x)
  have hb (i : Fin 3) : e (b i) = c i := by
    have hbi : b i = (A PowerSeries.X)^i.val := (powerBasis 3 (by decide) u hu).basis_eq_pow i
    rw [hbi, map_pow, he, Module.Basis.reindex_apply, LaurentEmbedding.basis_apply]
    unfold a
    rw [RingHom.comp_apply, PowerSeries.map_X, ofPowerSeries_X, ← map_pow, single_pow,
      nsmul_eq_mul, mul_one, one_pow]
    rfl
  rw [integralNorm_apply, power_map, power_map]
  exact (norm_map_of_basis a e b c hs hb (A p)).trans (congrArg (Algebra.norm L⸨X⸩) (he p))

/-- The parameter, as a unit over an arbitrary coefficient ring. -/
private def parameterUnit (R : Type) [CommRing R] : R⸨X⸩ˣ :=
  ⟨single 1 1, single (-1) 1, by simp, by simp⟩

private theorem parameter_zpow (d : ℤ) :
    ((parameterUnit R ^ d : R⸨X⸩ˣ) : R⸨X⸩) = single d 1 := by
  cases d with
  | ofNat m =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, Units.val_pow_eq_pow_val]
    change (single (1 : ℤ) (1 : R)) ^ m = _
    rw [single_pow, nsmul_eq_mul, mul_one, one_pow]
  | negSucc m =>
    rw [zpow_negSucc, ← inv_pow, Units.val_pow_eq_pow_val]
    change (single (-1 : ℤ) (1 : R)) ^ (m+1) = _
    rw [single_pow, nsmul_eq_mul, mul_neg, mul_one, one_pow, Int.negSucc_eq, Nat.cast_succ]

variable [IsDomain R]

private theorem split_unit (G : R⸨X⸩ˣ) :
    ∃ (d : ℤ) (p : R⟦X⟧) (hp : IsUnit p),
      G = parameterUnit R ^ d * (hp.map (ofPowerSeries ℤ R)).unit := by
  let p := (G : R⸨X⸩).powerSeriesPart
  have hp : IsUnit p := by
    rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      LaurentSeries.powerSeriesPart_coeff, Nat.cast_zero, add_zero]
    exact (isUnit_iff_coeff_order _).mp G.isUnit
  refine ⟨(G : R⸨X⸩).order, p, hp, Units.ext ?_⟩
  rw [Units.val_mul, parameter_zpow, IsUnit.unit_spec]
  exact (LaurentSeries.single_order_mul_powerSeriesPart (G : R⸨X⸩)).symm

end RelativeBasis

namespace Deformation

open RelativeBasis

variable {k : Type} [Field k] [Finite k] [CharP k 3] (D : Deformation k)

private theorem T_factor :
    ∃ u : k[X]⟦X⟧, IsUnit u ∧ ((PowerSeries.X^3 * u : k[X]⟦X⟧) : k[X]⸨X⸩) = D.T := by
  refine ⟨D.T.powerSeriesPart, ?_, ?_⟩
  · rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      LaurentSeries.powerSeriesPart_coeff, Nat.cast_zero, add_zero, D.T_order]
    exact D.T_leading
  rw [map_mul, map_pow, ofPowerSeries_X, single_pow, nsmul_eq_mul, mul_one, one_pow]
  simpa only [D.T_order, Nat.cast_ofNat] using D.T.single_order_mul_powerSeriesPart

private theorem norm_integral {L : Type} [Field L] [Finite L] [CharP L 3] (y : k[X] →+* L)
    (u : k[X]⟦X⟧) (hu : IsUnit u) (ht : ((PowerSeries.X^3 * u : k[X]⟦X⟧) : k[X]⸨X⸩) = D.T)
    (p : k[X]⟦X⟧) (P : k[X]⸨X⸩ˣ) (hp : (P : k[X]⸨X⸩) = (p : k[X]⸨X⸩))
    (h : IsUnit (integralNorm u p)) :
    normUnits L⸨X⸩ (Extension (D.t y) (D.positive y)) (specializeUnit y P) =
      specializeUnit y h.unit := by
  apply Units.ext
  rw [coe_normUnits, norm_apply]
  change Algebra.norm L⸨X⸩ (Extension.identify (D.t y) (D.positive y)
    (WittLift.map y (P : k[X]⸨X⸩))) = WittLift.map y (integralNorm u p)
  rw [hp]
  exact (integralNorm_specialize u hu y (D.t y) (D.positive y) (D.degree y)
    (by rw [ht]; rfl) p).symm

/-- The norms in all the cubic fibers are the specializations of one
invertible Laurent series over the parameter line. -/
theorem relative_norm_units (G : k[X]⸨X⸩ˣ) :
    ∃ H : k[X]⸨X⸩ˣ, ∀ (L : Type) [Field L] [Finite L] [CharP L 3] (y : k[X] →+* L),
      normUnits L⸨X⸩ (Extension (D.t y) (D.positive y)) (specializeUnit y G) =
        specializeUnit y H := by
  obtain ⟨u, hu, ht⟩ := D.T_factor
  obtain ⟨d, p, hp, hG⟩ := RelativeBasis.split_unit G
  have hx := integralNorm_X u hu
  have hn := hp.map (integralNorm u)
  refine ⟨hx.unit ^ d * hn.unit, ?_⟩
  intro L _ _ _ y
  have h₁ := D.norm_integral y u hu ht PowerSeries.X (RelativeBasis.parameterUnit k[X])
    (ofPowerSeries_X.symm) hx
  have h₂ := D.norm_integral y u hu ht p (hp.map (ofPowerSeries ℤ k[X])).unit
    (IsUnit.unit_spec _) hn
  let N : L⸨X⸩ˣ →* L⸨X⸩ˣ := normUnits L⸨X⸩ (Extension (D.t y) (D.positive y))
  change N (specializeUnit y G) = _
  change N (specializeUnit y (RelativeBasis.parameterUnit k[X])) = _ at h₁
  change N (specializeUnit y (hp.map (ofPowerSeries ℤ k[X])).unit) = _ at h₂
  rw [hG, map_mul, map_zpow, map_mul N, map_zpow N, h₁, h₂, map_mul, map_zpow]

/-- Evaluation of every norm pullback, without a separability hypothesis. -/
theorem relative_norm (G : k[X]⸨X⸩ˣ) :
    ∃ H : k[X]⸨X⸩ˣ, ∀ (L : Type) [Field L] [Finite L] [CharP L 3]
      (y : k[X] →+* L) (ν : ContinuousQuasiChar L⸨X⸩),
      normLine (D.t y) (D.positive y) ν (specializeUnit y G) = ν (specializeUnit y H) := by
  obtain ⟨H, hH⟩ := D.relative_norm_units G
  exact ⟨H, fun L _ _ _ y ν => congrArg ν (hH L y)⟩

end Deformation
end
end GL3LLC.Fourier
