import GL3LLC.StationaryNormalizedCubicLocalConstant

/-!
# The strict correction at the twisted parameter

The manuscript correction extends to a continuous quasi-character. On
beta+c, removing either beta or the base scalar leaves the principal unit
that occurs in the normalized stationary calculation.
-/

open LanglandsFirstMainLemma Filter Topology
open scoped LaurentSeries

namespace GL3LLC.StrictCubicKappa

open LocalCorrectionCharacter ManuscriptCorrectionCharacter

variable (E : Type) [Field E] [CharZero E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E]

/-- Bundle the actual character, using its triviality on the next unit group. -/
noncomputable def continuousKappa
    (e : ℤ) (he : 0 < e) (h3 : ord E (3 : E) = (e : WithTop ℤ))
    (pi : ringOfIntegers E) (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
    (Psi : AddChar (ResidueField E) ℂˣ)
    (H : (ResidueField E)⸨X⸩)
    (n : ℕ) (hn : 0 < n) (hprec : ((n + 1 : ℕ) : ℤ) ≤ e)
    (hH : H ≠ 0) (hHord : H.order = -(n : ℤ)) : ContinuousQuasiChar E := by
  let k := kappaBeta E e he h3 pi hpi Psi H n hn hprec hH hHord
  refine ⟨k, ?_⟩
  apply continuous_of_continuousAt_one k
  change Tendsto k (𝓝 (1 : Eˣ)) (𝓝 (k 1))
  rw [map_one, tendsto_def]
  intro s hs
  apply (unitFiltration_hasBasis_nhds_one E).mem_iff.mpr
  refine ⟨n, trivial, ?_⟩
  intro u hu
  let v : unitGroup E := ⟨u, unitFiltration_le_unitGroup E (n + 1) hu⟩
  have hku : k u = 1 :=
    (correctionCharacterOnUnits_of_mem_unitGroup E e he h3 pi hpi Psi H n hn
      hprec hH hHord v).trans
        (unitGroupCorrectionCharacter_eq_one_of_mem_unitFiltration E e he h3 pi hpi
          Psi H n hn hprec hH hHord v hu)
  change k u ∈ s
  rw [hku]
  exact mem_of_mem_nhds hs

theorem normalizedBeta_val
    (pi : ringOfIntegers E) (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
    (a : ResidueField E) (ha : a ≠ 0) (m : ℕ) :
    (normalizedBetaUnit E pi hpi a ha (m : ℤ) : E) =
      (teichmuller E a : E) * (pi : E) ^ (-(m : ℤ)) := by
  simp [normalizedBetaUnit, teichmullerUnit, unitGroupUniformizerUnit]

variable (F : Type) [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Algebra F E] [ValuativeExtension F E]
  [Module.Finite F E] [Algebra.IsSeparable F E]

/-- The base restriction holds at the specified precision. The auxiliary
ramification index in the earlier construction is forced by ord_E(3). -/
theorem base_restriction
    (hdegree : Module.finrank F E = 3) (hres : residueDegree F E = 1)
    (hchar : residueCharacteristic F = 3)
    (e : ℤ) (he : 0 < e) (h3E : ord E (3 : E) = ((3 * e : ℤ) : WithTop ℤ))
    (w m : ℕ) (hlo : 2 * w < m) (hhi : m < 3 * w) (hprime : ¬ 3 ∣ m)
    (pi : ringOfIntegers E) (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
    (hderiv : ord E (Polynomial.aeval (pi : E)
      (Polynomial.derivative (minpoly F (pi : E)))) = (((w : ℤ) + 2) : WithTop ℤ))
    (Psi : AddChar (ResidueField E) ℂˣ) (H : (ResidueField E)⸨X⸩)
    (hprec : ((3 * w - m + 1 : ℕ) : ℤ) ≤ 3 * e)
    (hH : H ≠ 0) (hHord : H.order = -((3 * w - m : ℕ) : ℤ)) (x : Fˣ) :
    continuousKappa E (3 * e) (by omega) h3E pi hpi Psi H
      (3 * w - m) (by omega) hprec hH hHord
      (Units.map (algebraMap F E).toMonoidHom x) = 1 := by
  have hm : ¬ (3 : ℤ) ∣ (m : ℤ) := by exact_mod_cast hprime
  obtain ⟨e', he', h3', hp', hx⟩ :=
    kappaBeta_strict_base_restriction F E hdegree hres hchar (by norm_num)
      pi hpi ((w : ℤ) + 2) hderiv w m hlo hhi (by omega) Psi H hH hHord hm
  have hmul : 3 * e' = 3 * e := WithTop.coe_injective (h3'.symm.trans h3E)
  have h : e' = e := by omega
  subst e'
  exact hx x

omit [CharZero E] [IsNonarchimedeanLocalField E] [CharZero F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [ValuativeExtension F E] [Module.Finite F E] [Algebra.IsSeparable F E] in
theorem on_twisted_parameter
    (k : ContinuousQuasiChar E) (b x : Eˣ) (c : Fˣ)
    (hk : k b = 1) (hkF : k (Units.map (algebraMap F E).toMonoidHom c) = 1)
    (hx : (x : E) = (b : E) + algebraMap F E (c : F))
    (m d : ℕ) (u : (ringOfIntegers E)ˣ)
    (hu : ((u : ringOfIntegers E) : E) =
      if 3 * d < m then 1 + algebraMap F E (c : F) / (b : E)
      else 1 + (b : E) / algebraMap F E (c : F)) :
    k x = k (((unitGroupMulEquivRingOfIntegers E).symm u : unitGroup E) : Eˣ) := by
  let v : Eˣ := ((unitGroupMulEquivRingOfIntegers E).symm u : unitGroup E)
  have hv : (v : E) = ((u : ringOfIntegers E) : E) := rfl
  rw [← hv] at hu
  split at hu
  · have h : x = b * v := by
      apply Units.ext
      rw [Units.val_mul, hx, hu]
      field_simp
    rw [h, map_mul, hk, one_mul]
  · let C := Units.map (algebraMap F E).toMonoidHom c
    have hC : (C : E) = algebraMap F E (c : F) := rfl
    have h : x = C * v := by
      apply Units.ext
      rw [Units.val_mul, hx, hu, ← hC]
      field_simp
      ring
    rw [h, map_mul, show k C = 1 from hkF, one_mul]

end GL3LLC.StrictCubicKappa
