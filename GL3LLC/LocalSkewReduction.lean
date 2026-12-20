import GL3LLC.LocalSkewIntegral

/-!
# Descent and conjugate coordinates modulo powers of the maximal ideal

An integral element of trace one descends all fixed elements after
truncation. The argument also works when the residue characteristic is three.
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


include hdeg hg in
theorem trace_form (a : O L) :
    ι (integralTrace F L a) = a + σ₀ a + σ₀ (σ₀ a) := by
  have h2 : g*g ≠ 1 := by
    intro h
    have h3 := order F L g hdeg
    rw [pow_succ,pow_two,h,one_mul] at h3
    contradiction
  have h1 : g ≠ g*g := fun e => hg (mul_left_cancel (e.symm.trans (mul_one _).symm))
  apply Subtype.ext
  change algebraMap F L (integralTrace F L a:F) = (a:L) + g (a:L) + g (g (a:L))
  rw [coe_integralTrace, ← trace_apply, trace_eq_sum_automorphisms,enum F L g hdeg hg]
  simp [hg.symm,h2.symm,h1,AlgEquiv.mul_apply,add_assoc]

include hdeg hg in
theorem norm_form (a : O L) :
    ι (integralNorm F L a) = a * σ₀ a * σ₀ (σ₀ a) := by
  have h2 : g*g ≠ 1 := by
    intro h
    have h3 := order F L g hdeg
    rw [pow_succ,pow_two,h,one_mul] at h3
    contradiction
  have h1 : g ≠ g*g := fun e => hg (mul_left_cancel (e.symm.trans (mul_one _).symm))
  apply Subtype.ext
  change algebraMap F L (integralNorm F L a:F) = (a:L) * g (a:L) * g (g (a:L))
  rw [coe_integralNorm,norm_apply,Algebra.norm_eq_prod_automorphisms,enum F L g hdeg hg]
  simp [hg.symm,h2.symm,h1,AlgEquiv.mul_apply,mul_assoc]

omit [Module.Finite F L] [IsGalois F L] in
theorem ideal_map (he : ramificationIndex F L = 1) (x : O F)
    (hx : x ∈ IsLocalRing.maximalIdeal (O F) ^ M) :
    ι x ∈ IsLocalRing.maximalIdeal (O L) ^ M := by
  rw [LocalCorrectionCharacter.mem_maximalIdeal_pow_iff_mem_lattice, mem_lattice]
  change _ ≤ ord L (algebraMap F L (x:F))
  rw [ord_algebraMap,he,one_nsmul]
  exact (mem_lattice F).mp
    ((LocalCorrectionCharacter.mem_maximalIdeal_pow_iff_mem_lattice F M x).mp hx)

def baseMap : R F M →+* R L M :=
  Ideal.Quotient.lift _ ((red L M).comp ι)
    (fun x hx => Ideal.Quotient.eq_zero_iff_mem.mpr (ideal_map F L M he x hx))

omit [Module.Finite F L] [IsGalois F L] in
theorem base_red (x : O F) : baseMap F L M he (red F M x) = red L M (ι x) :=
  Ideal.Quotient.lift_mk _ _ _

omit [Module.Finite F L] [IsGalois F L] in
theorem base_injective : Function.Injective (baseMap F L M he) := by
  intro x y h
  obtain ⟨x,rfl⟩ := CloseFields.reduce_surjective F M x
  obtain ⟨y,rfl⟩ := CloseFields.reduce_surjective F M y
  change baseMap F L M he (red F M x) = baseMap F L M he (red F M y) at h
  rw [base_red,base_red,red_eq] at h
  change algebraMap F L (x:F) - algebraMap F L (y:F) ∈ _ at h
  rw [← map_sub,mem_lattice,ord_algebraMap,he,one_nsmul] at h
  exact (red_eq F M x y).mpr ((mem_lattice F).mpr h)

omit [IsGalois F L] in
theorem base_fixed (x : R F M) : σ₁ (baseMap F L M he x) = baseMap F L M he x := by
  obtain ⟨x,rfl⟩ := CloseFields.reduce_surjective F M x
  change σ₁ (baseMap F L M he (red F M x)) = _
  rw [base_red,sigma_red]
  exact congrArg (red L M) (Subtype.ext (g.commutes (x:F)))

include hdeg in
theorem cube₁ (x : R L M) : σ₁ (σ₁ (σ₁ x)) = x := by
  obtain ⟨x,rfl⟩ := CloseFields.reduce_surjective L M x
  change σ₁ (σ₁ (σ₁ (red L M x))) = red L M x
  rw [sigma_red,sigma_red,sigma_red]
  exact congrArg (red L M) (cube₀ F L g hdeg x)

include hdeg hres hg in
theorem base_descent (x : R L M) (hx : σ₁ x = x) : ∃ a, baseMap F L M he a = x := by
  obtain ⟨w,hw⟩ := trace_one F L M g hdeg hres he hg
  change w + σ₁ w + σ₁ (σ₁ w) = 1 at hw
  refine ⟨red F M (integralTrace F L (lift L M (x*w))), ?_⟩
  rw [base_red,trace_form F L g hdeg hg, map_add,map_add]
  change red L M (lift L M (x*w)) + red L M (integralAction F L g (lift L M (x*w))) +
    red L M (integralAction F L g (integralAction F L g (lift L M (x*w)))) = x
  rw [← sigma_red,← sigma_red,← sigma_red,red_lift,map_mul,map_mul,hx,hx,← mul_add,← mul_add,hw,mul_one]

def frame : Frame (R F M) (R L M) where
  i := baseMap F L M he
  inj := base_injective F L M he
  σ := σ₁
  cube := cube₁ F L M g hdeg
  fixed := base_fixed F L M g he
  desc := base_descent F L M g hdeg hres he hg
  V := Units.map (red L M).mapMatrix.toMonoidHom (integral F L g hdeg hres hg).V
  rows := by
    let Y := (integral F L g hdeg hres hg).V.val
    change (σ₁).toRingHom.mapMatrix ((red L M).mapMatrix Y) = cycle _ * (red L M).mapMatrix Y
    have h := congrArg (red L M).mapMatrix (integral F L g hdeg hres hg).rows
    rw [map_mul] at h
    have hp : (red L M).mapMatrix (cycle (O L)) = cycle (R L M) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [cycle]
    rw [hp] at h
    refine Eq.trans ?_ h
    ext i j
    exact sigma_red F L M g _

local notation "D₀" => integral F L g hdeg hres hg
local notation "D₁" => frame F L M g hdeg hres he hg
local notation "ι₁" => baseMap F L M he


theorem reduce_split (X : Matrix3 (O F)) :
    (D₁).split ((red F M).mapMatrix X) = (red L M).mapMatrix ((D₀).split X) := by
  have h : (D₁).i.mapMatrix ((red F M).mapMatrix X) =
      (red L M).mapMatrix ((D₀).i.mapMatrix X) :=
    Matrix.ext fun i j => base_red F L M he _
  rw [Frame.split_eq,Frame.split_eq,map_mul,map_mul,h]
  rfl

theorem reduce_mult (x : O L) :
    (D₁).mult (red L M x) = (red F M).mapMatrix ((D₀).mult x) := by
  apply (D₁).injective
  rw [reduce_split,Frame.split_mult, Frame.split_mult]
  change diag σ₁ (red L M x) = (red L M).mapMatrix (diag σ₀ x)
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diag,sigma_red] <;> rfl

theorem reduce_cross (x y : O L) :
    (D₁).cross (red L M x) (red L M y) = (red F M).mapMatrix ((D₀).cross x y) := by
  apply (D₁).injective
  rw [reduce_split,Frame.split_cross,Frame.split_cross]
  change off σ₁ (red L M x) (red L M y) = (red L M).mapMatrix (off σ₀ x y)
  ext i j
  fin_cases i <;> fin_cases j <;> simp [off,sigma_red] <;> rfl

end
end GL3LLC.LocalUnram.Skew

