import GL3LLC.CubicDifferent
import GL3LLC.CorrectionFieldJets
import Mathlib.Tactic

open LanglandsFirstMainLemma

namespace GL3LLC.MixedStrictStability

/-!  The manuscript compares two parameter fields inside a common Iwahori
order.  The current library has no type for that ambient order.  The lemmas
below therefore isolate the field/valuation part in one valued field.  This
is the strongest statement that does not silently identify two fields. -/

section Valuation

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

theorem congruentAtDepth_nat_pow_of_unit
    (u : K) (l : ℤ) (hu : ord K u = 0)
    (h : CongruentAtDepth l u 1) :
    ∀ n : ℕ, CongruentAtDepth l (u ^ n) 1 := by
  intro n
  induction n with
  | zero =>
      simp [CongruentAtDepth]
  | succ n ih =>
      have hm := CongruentAtDepth.mul
        (a := u) (b := 1) (x := u ^ n) (y := 1)
        (ha := by simpa [hu])
        (hy := by simp)
        h ih
      simpa [pow_succ, mul_comm, mul_left_comm, mul_assoc] using hm

theorem congruentAtDepth_zpow_of_unit
    (u : K) (l : ℤ) (hu : ord K u = 0)
    (h : CongruentAtDepth l u 1) :
    ∀ v : ℤ, CongruentAtDepth l (u ^ v) 1 := by
  intro v
  cases v with
  | ofNat n =>
      convert congruentAtDepth_nat_pow_of_unit K u l hu h n using 1 <;>
        simp [zpow_natCast]
  | negSucc n =>
      have hinv : CongruentAtDepth l u⁻¹ 1 :=
        by simpa using (CongruentAtDepth.inv hu (by simp) h)
      have huinv : ord K u⁻¹ = 0 := by
        rw [ord_inv, hu]
        simp
      rw [zpow_negSucc]
      simpa [inv_pow] using
        (congruentAtDepth_nat_pow_of_unit K u⁻¹ l huinv hinv (n + 1))

theorem compatible_uniformizer_ratio_close
    (pi pi' : K) (l : ℤ)
    (hpi : ord K pi = (1 : WithTop ℤ))
    (hclose : CongruentAtDepth (l + 1) pi' pi) :
    CongruentAtDepth l (pi' / pi) 1 := by
  have hdivord :
      (-1 : ℤ) ≤ ord K pi⁻¹ := by
    rw [ord_inv, hpi]
    norm_num
  have hdiv := CongruentAtDepth.mul_right_shift
    (r := (-1 : ℤ)) (s := l + 1) pi⁻¹ hdivord hclose
  have hpi0 : pi ≠ 0 := (ord_ne_top_iff K).mp (by simp [hpi])
  simpa [div_eq_mul_inv, hpi0, add_assoc, add_comm, add_left_comm] using hdiv

/- If two uniformizers differ at depth `l+1`, every integer power differs
at the telescoping depth `l+v`.  The negative powers are handled by inversion,
so this is the positive/negative telescoping assertion used in the manuscript. -/
theorem compatible_uniformizer_zpow_close
    (pi pi' : K) (l : ℤ)
    (hpi : ord K pi = (1 : WithTop ℤ))
    (hpi' : ord K pi' = (1 : WithTop ℤ))
    (hclose : CongruentAtDepth (l + 1) pi' pi) :
    ∀ v : ℤ, CongruentAtDepth (v + l) (pi' ^ v) (pi ^ v) := by
  have hpi0 : pi ≠ 0 := (ord_ne_top_iff K).mp (by simp [hpi])
  have hpi'0 : pi' ≠ 0 := (ord_ne_top_iff K).mp (by simp [hpi'])
  have hu := compatible_uniformizer_ratio_close K pi pi' l hpi hclose
  have hu0 : ord K (pi' / pi) = 0 := by
    rw [ord_div, hpi', hpi]
    simp
  intro v
  have huv := congruentAtDepth_zpow_of_unit K (pi' / pi) l hu0 hu v
  have hpiv : ord K (pi ^ v) = (v : WithTop ℤ) := by
    rw [ord_zpow, hpi]
    cases v with
    | ofNat n => simp
    | negSucc n =>
        rw [negSucc_zsmul]
        simp [Int.negSucc_eq]
  have hpiv_le : (v : WithTop ℤ) ≤ ord K (pi ^ v) := by
    rw [hpiv]
  have hshift := CongruentAtDepth.mul_left_shift
    (r := v) (s := l) (pi ^ v) hpiv_le huv
  have hfactor : pi' = (pi' / pi) * pi := by
    field_simp
  have hp : pi' ^ v = ((pi' / pi) * pi) ^ v := congrArg (fun x => x ^ v) hfactor
  rw [hp]
  rw [mul_zpow]
  simpa [mul_comm] using hshift

/-- The root-correction step is algebraic once the principal root exists.
The existence and principalness of `c` are intentionally hypotheses: the
current field library has no Hensel/root-correction theorem for this step. -/
theorem root_corrected_parameter
    (a beta' tau c : K) (m : ℕ)
    (ha : a ≠ 0) (htau : tau ≠ 0)
    (hroot : c ^ m = beta' * tau ^ m / a) :
    a * (tau / c) ^ (-(m : ℤ)) = beta' := by
  rw [zpow_neg, zpow_natCast]
  rw [div_pow, inv_div, hroot]
  field_simp [ha, htau]

/-- A principal root correction changes a uniformizer only one depth deeper
than the depth of the root. -/
theorem root_corrected_uniformizer_close
    (tau c : K) (l : ℤ)
    (htau : ord K tau = (1 : WithTop ℤ))
    (hc : ord K c = 0)
    (hroot : CongruentAtDepth l c 1) :
    CongruentAtDepth (l + 1) (tau / c) tau := by
  have htc := CongruentAtDepth.inv hc (by simp) hroot
  have htau' : (1 : WithTop ℤ) ≤ ord K tau := by
    rw [htau]
  have h := CongruentAtDepth.mul_left_shift
    (r := (1 : ℤ)) (s := l) tau htau' htc
  simpa [CongruentAtDepth, sub_eq_add_neg, div_eq_mul_inv,
    mul_comm, mul_left_comm, mul_assoc, add_comm, add_left_comm, add_assoc] using h

end Valuation

section NormQuotient

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

private theorem congruentAtDepth_mul_of_units
    (r s : ℤ) (a b : K)
    (ha : ord K a = 0) (hb : ord K b = 0)
    (hha : CongruentAtDepth r a 1)
    (hhb : CongruentAtDepth s b 1) :
    CongruentAtDepth (min r s) (a * b) 1 := by
  have ha' : CongruentAtDepth (min r s) a 1 :=
    hha.mono (min_le_left _ _)
  have hb' : CongruentAtDepth (min r s) b 1 :=
    hhb.mono (min_le_right _ _)
  have h := CongruentAtDepth.mul
    (a := a) (b := 1) (x := b) (y := 1)
    (ha := by simpa [ha]) (hy := by simp) ha' hb'
  simpa using h

/-- Norm-quotient depth in the form actually needed for parameter change.
If `q=N(pi)/pi^3` and `q'=N(pi')/(pi')^3` are both known to be one modulo
`p^w`, then the quotient of norms is one modulo `p^(min(l,w))` whenever
`pi'/pi` is one modulo `p^l`.  The factorization is an algebraic input, not
the target character identity. -/
theorem norm_quotient_depth_of_factorization
    (pi pi' q q' npi npi' : K) (l w : ℤ)
    (hpi : ord K pi = (1 : WithTop ℤ))
    (hpi' : ord K pi' = (1 : WithTop ℤ))
    (hclose : CongruentAtDepth (l + 1) pi' pi)
    (hq : CongruentAtDepth w q 1)
    (hq' : CongruentAtDepth w q' 1)
    (hq0 : ord K q = 0) (hq'0 : ord K q' = 0)
    (hfactor : npi' / npi = (q' / q) * (pi' / pi) ^ (3 : ℤ)) :
    CongruentAtDepth (min l w) (npi' / npi) 1 := by
  have hu := compatible_uniformizer_ratio_close K pi pi' l hpi hclose
  have hu3 : CongruentAtDepth l ((pi' / pi) ^ (3 : ℤ)) 1 := by
    simpa using
      (congruentAtDepth_zpow_of_unit K (pi' / pi) l
        (by rw [ord_div, hpi', hpi]; simp) hu 3)
  have hu3' : CongruentAtDepth (min l w) ((pi' / pi) ^ (3 : ℤ)) 1 :=
    hu3.mono (min_le_left _ _)
  have hqinv : CongruentAtDepth w q⁻¹ 1 :=
    by simpa using (CongruentAtDepth.inv hq0 (by simp) hq)
  have hratio : CongruentAtDepth w (q' * q⁻¹) 1 :=
    by simpa using (congruentAtDepth_mul_of_units K w w q' q⁻¹ hq'0
      (by rw [ord_inv, hq0]; simp) hq' hqinv
    )
  have hprod := congruentAtDepth_mul_of_units K (min l w) (min l w)
    (q' * q⁻¹) ((pi' / pi) ^ (3 : ℤ))
    (by rw [ord_mul, hq'0, ord_inv, hq0]; simp)
    (by
      rw [ord_zpow, ord_div, hpi', hpi]
      change (3 : ℕ) • (0 : WithTop ℤ) = 0
      simp)
    (hratio.mono (min_le_right _ _)) hu3'
  rw [hfactor]
  simpa [div_eq_mul_inv, mul_assoc] using hprod

end NormQuotient

section Jets

open GL3LLC.CorrectionJets

variable (K : Type*) [Field K] [CharZero K]
  [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- Equality of the finite additive characters forces equality of the finite
jet coefficients.  The hypothesis compares only the scaled Teichmuller
coordinates; it does not assume equality of the correction characters. -/
theorem teichScaledCoefficient_three_eq_of_character_agreement
    (Psi : FiniteAddChar (ResidueField K)) (hPsi : Psi ≠ 1)
    (psi : LocalAddCharData K)
    (e i : ℤ) (he : 0 < e)
    (h3 : ord K (3 : K) = (e : WithTop ℤ))
    (s t : K)
    (hs : ord K s = ((-i : ℤ) : WithTop ℤ))
    (ht : ord K t = ((-i : ℤ) : WithTop ℤ))
    (hdepth : -psi.conductor <= e - i)
    (hchar : ∀ z : ResidueField K,
      psi.character (teichmuller K z * s) =
        psi.character (teichmuller K z * t)) :
    teichScaledCoefficient_three K Psi hPsi psi e i he h3 s hs hdepth =
      teichScaledCoefficient_three K Psi hPsi psi e i he h3 t ht hdepth := by
  apply teichScaledCoefficient_three_unique K Psi hPsi psi
    e i he h3 s hs hdepth
    (teichScaledCoefficient_three K Psi hPsi psi e i he h3 t ht hdepth)
  intro z
  have hs' := teichScaledCoefficient_three_spec K Psi hPsi psi
    e i he h3 s hs hdepth z
  have ht' := teichScaledCoefficient_three_spec K Psi hPsi psi
    e i he h3 t ht hdepth z
  calc
    Psi (teichScaledCoefficient_three K Psi hPsi psi e i he h3 t ht hdepth * z) =
        (psi.character (teichmuller K z * t) : Complex) := ht'
    _ = (psi.character (teichmuller K z * s) : Complex) := by
      rw [hchar z]

end Jets

end GL3LLC.MixedStrictStability
