import GL3LLC.LocalSkewReduction
import GL3LLC.LocalUnramExtension

/-!
# The unramified torus after truncation

Reduction identifies the unit quotient with the units of the truncated
ring. The matrix of multiplication has the field trace and norm, in the
same coordinates used by the Fourier and determinant characters.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.LocalUnram.Skew

noncomputable section
open DVR
open scoped Matrix Classical

variable (F L : Type) [Field F] [Field L]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra F L] [ValuativeExtension F L] [Module.Finite F L] [IsGalois F L]
  (M : ℕ) (g : L ≃ₐ[F] L) (hdeg : Module.finrank F L = 3)
  (hres : residueDegree F L = 3) (he : ramificationIndex F L = 1) (hg : g ≠ 1)

local notation "O" => ringOfIntegers
local notation "ι" => algebraMap (ringOfIntegers F) (ringOfIntegers L)
local notation "σ₀" => galoisIntegerEquiv F L g
local notation "σ₁" => sigma F L M g

local notation "D₀" => integral F L g hdeg hres hg
local notation "D₁" => frame F L M g hdeg hres he hg
local notation "ι₁" => baseMap F L M he


open LocalWeil ArtinTraceCharacter

def residue (hm : 0 < M) : R L M →+* ResidueField L :=
  Ideal.Quotient.factor (Ideal.pow_le_self hm.ne')

@[simp] theorem residue_red (hm : 0 < M) (x : O L) :
    residue L M hm (red L M x) = residueMap L x := rfl

theorem isUnit_iff (hm : 0 < M) (x : R L M) : IsUnit x ↔ residue L M hm x ≠ 0 := by
  constructor
  · intro h
    exact (h.map (residue L M hm)).ne_zero
  obtain ⟨x,rfl⟩ := CloseFields.reduce_surjective L M x
  intro h
  exact ((IsLocalRing.residue_ne_zero_iff_isUnit x).mp h).map (red L M)

theorem liftUnit_exists (hm : 0 < M) (x : (R L M)ˣ) :
    ∃ u : (O L)ˣ, red L M u = x.val := by
  let a := lift L M x.val
  have ha : IsUnit a := by
    apply (IsLocalRing.residue_ne_zero_iff_isUnit a).mp
    change residueMap L a ≠ 0
    rw [← residue_red L M hm,show red L M a = x.val from red_lift L M _]
    exact (isUnit_iff L M hm _).mp x.isUnit
  exact ⟨ha.unit,red_lift L M _⟩

def liftUnit (hm : 0 < M) (x : (R L M)ˣ) := (liftUnit_exists L M hm x).choose

theorem red_unit (hm : 0 < M) (x : (R L M)ˣ) : red L M (liftUnit L M hm x) = x.val :=
  (liftUnit_exists L M hm x).choose_spec

variable (χ : LocalQuasiCharData L)
local notation "m₀" => LocalQuasiCharData.conductor χ

theorem rep_mk (t : Torus L χ) :
    unitFiltrationQuotientMk L (Nat.zero_le m₀) (Top.representative L χ t) = t :=
  (unitFiltrationQuotientMk_surjective L (Nat.zero_le m₀) t).choose_spec

def torusHom : Torus L χ →* (R L m₀)ˣ where
  toFun t := Units.map (red L m₀).toMonoidHom
    (unitGroupMulEquivRingOfIntegers L (Top.representative L χ t))
  map_one' := by
    apply Units.ext
    change Top.coordinate L χ 1 = 1
    have he := Top.coordinate_mk L χ 1
    rw [map_one] at he
    exact he.trans (map_one (red L m₀))
  map_mul' t u := Units.ext (Top.coordinate_mul L χ t u)

theorem torusHom_injective : Function.Injective (torusHom L χ) := by
  intro t u he
  have h := congrArg Units.val he
  rw [← rep_mk L χ t, ← rep_mk L χ u, unitFiltrationQuotientMk_eq_mk_iff_congruentAtDepth]
  let a : O L := unitGroupMulEquivRingOfIntegers L (Top.representative L χ t)
  let b : O L := unitGroupMulEquivRingOfIntegers L (Top.representative L χ u)
  have hv : red L m₀ a = red L m₀ b := h
  exact (red_eq L m₀ a b).mp hv

def torus (hm : 0 < m₀) : Torus L χ ≃* (R L m₀)ˣ :=
  MulEquiv.ofBijective (torusHom L χ) ⟨torusHom_injective L χ, by
    intro x
    obtain ⟨u,hu⟩ := liftUnit_exists L m₀ hm x
    refine ⟨unitFiltrationQuotientMk L (Nat.zero_le m₀)
      ((unitGroupMulEquivRingOfIntegers L).symm u),Units.ext ?_⟩
    change Top.coordinate L χ (unitFiltrationQuotientMk _ _ _) = _
    rw [Top.coordinate_mk,MulEquiv.apply_symm_apply,hu]⟩

theorem torus_val (hm : 0 < m₀) (t : Torus L χ) :
    (torus L χ hm t).val = Top.coordinate L χ t := rfl

theorem torus_mk (hm : 0 < m₀) (u : unitFiltration L 0) :
    (torus L χ hm (unitFiltrationQuotientMk L (Nat.zero_le m₀) u)).val =
      red L m₀ (unitGroupMulEquivRingOfIntegers L u) :=
  Top.coordinate_mk L χ u

theorem mult_trace (u : O L) :
    ((D₁).mult (red L M u)).trace = red F M (integralTrace F L u) := by
  apply (D₁).inj
  rw [← Frame.trace, Frame.split_mult]
  change (diag σ₁ (red L M u)).trace = ι₁ (red F M (integralTrace F L u))
  rw [base_red,trace_form F L g hdeg hg,map_add,map_add]
  simp [diag,Matrix.trace,Fin.sum_univ_succ,sigma_red,add_assoc]
  rfl

theorem mult_det (u : O L) :
    ((D₁).mult (red L M u)).det = red F M (integralNorm F L u) := by
  apply (D₁).inj
  rw [← Frame.det, Frame.split_mult]
  change (diag σ₁ (red L M u)).det = ι₁ (red F M (integralNorm F L u))
  rw [base_red,norm_form F L g hdeg hg,map_mul,map_mul]
  simp [diag,Matrix.det_fin_three,sigma_red]
  rfl

variable (π : Fˣ) (hπ : ord F (π:F) = 1) (ψ : LocalAddCharData F) (hψ : ψ.conductor = 0)

theorem matrix_phase (X : GM F M) :
    matrixPhase F M π ψ 0 X = (Top.additive F M π ψ X.val.trace:ℂ) := by
  rw [matrixPhase,pow_zero,one_mul]
  rfl

local notation "Dₜ" => frame F L (LocalQuasiCharData.conductor χ) g hdeg hres he hg

theorem torus_phase (hm : 0 < m₀) (t : Torus L χ) :
    matrixPhase F m₀ π ψ 0 ((Dₜ).embed (torus L χ hm t)) =
      torusPhase L χ (traceAddCharData F L ψ) (denominator F L he π hπ χ ψ hψ) t := by
  let u := Top.representative L χ t
  let x := (unitGroupMulEquivRingOfIntegers L u : O L)
  rw [matrix_phase]
  change (Top.additive F m₀ π ψ ((Dₜ).mult (red L m₀ x)).trace:ℂ) =
    ((traceAddCharData F L ψ).character ((x:L) / ((baseUnit F L π ^ m₀:Lˣ):L)):ℂ)
  rw [mult_trace,Top.additive_red F m₀ π hπ ψ hψ,coe_integralTrace,traceAddCharData_apply,
    Units.val_pow_eq_pow_val]
  change (ψ.character (Algebra.trace F L (x:L) / (π:F)^m₀):ℂ) =
    (ψ.character (Algebra.trace F L ((x:L) / (algebraMap F L (π:F))^m₀)):ℂ)
  rw [← map_pow,div_eq_mul_inv,div_eq_mul_inv,← map_inv₀,mul_comm _ (algebraMap F L _),
    ← Algebra.smul_def,map_smul,smul_eq_mul,mul_comm]

end
end GL3LLC.LocalUnram.Skew

