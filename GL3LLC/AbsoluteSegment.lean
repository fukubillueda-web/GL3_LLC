import GL3LLC.FullCorrespondence

/-!
# The modulus segment for the determinant character

The prescribed ordering puts |·| first. The reverse ordered
principal series contains the constant functions because the
three characters cancel the half-modulus on the Borel.
-/

open LanglandsFirstMainLemma Filter Topology

namespace GL3LLC.Full

open GodementJacquet

noncomputable section

variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

def absolute : ContinuousQuasiChar F := by
  let f : Fˣ →* ℂˣ :=
    { toFun := fun x => Units.mk0 (residueCard F : ℂ) (residue_ne_zero F) ^ (-unitOrder F x)
      map_one' := by
        have h : unitOrder F 1 = 0 :=
          WithTop.coe_eq_zero.mp (by rw [← ord_coe_eq_unitOrder,Units.val_one,ord_one])
        rw [h,neg_zero,zpow_zero]
      map_mul' := by
        intro x y
        have h : unitOrder F (x*y) = unitOrder F x + unitOrder F y := by
          apply WithTop.coe_injective
          rw [WithTop.coe_add,← ord_coe_eq_unitOrder,← ord_coe_eq_unitOrder,
            ← ord_coe_eq_unitOrder,Units.val_mul,ord_mul]
        rw [h,neg_add,zpow_add] }
  refine ⟨f,continuous_of_continuousAt_one f ?_⟩
  change Tendsto f (𝓝 1) (𝓝 (f 1))
  rw [map_one]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [(unitFiltration_isOpen F 0).mem_nhds (one_mem _)] with x hx
  have h : unitOrder F x = 0 := WithTop.coe_eq_zero.mp (by
    rw [← ord_coe_eq_unitOrder]; exact (mem_unitFiltration_zero F x).mp hx)
  change 1 = Units.mk0 (residueCard F : ℂ) (residue_ne_zero F) ^ (-unitOrder F x)
  rw [h,neg_zero,zpow_zero]

theorem absolute_apply (x : Fˣ) :
    (absolute F x : ℂ) = (residueCard F : ℂ) ^ (-unitOrder F x) :=
  Units.val_zpow_eq_zpow_val _ _

theorem absolute_recMap (g : LocalWeil.W F) :
    (absolute F (LocalWeil.recMap F g) : ℂ) = modulus F g := absolute_apply F _

theorem halfBorel_absolute (d : Fˣ × Fˣ × Fˣ) :
    halfBorel d = (absolute F d.1 : ℂ) * ((absolute F)⁻¹ d.2.2 : ℂ) := by
  rw [halfBorel,show (absolute F)⁻¹ d.2.2 = (absolute F d.2.2)⁻¹ from rfl,
    Units.val_inv_eq_inv_val,
    absolute_apply,absolute_apply,Complex.cpow_add _ _ (residue_ne_zero F),
    ← Int.cast_neg,Complex.cpow_intCast,Complex.cpow_intCast,zpow_neg,zpow_neg,inv_inv]

theorem constant_covariance (d : Fˣ × Fˣ × Fˣ) :
    chars (absolute F)⁻¹ 1 (absolute F) d 1 = 1 := by
  simp only [chars,LinearMap.smul_apply, LinearMap.id_apply,smul_eq_mul,mul_one,
    halfBorel_absolute]
  change (((absolute F d.1 * (absolute F d.2.2)⁻¹ * (absolute F d.1)⁻¹ *
    1 * absolute F d.2.2 : ℂˣ) : ℂ)) = 1
  rw [mul_one,mul_right_comm (absolute F d.1), mul_inv_cancel, one_mul, inv_mul_cancel, Units.val_one]

def constantSection : indSpace borel (chars (absolute F)⁻¹ 1 (absolute F)) :=
  ⟨fun _ => 1,fun d _ _ _ => (constant_covariance F d).symm,⊤,isOpen_univ,fun _ _ _ => rfl⟩

theorem constantSection_ne : constantSection F ≠ 0 :=
  fun h => one_ne_zero (congrArg (fun f : indSpace borel (chars (absolute F)⁻¹ 1 (absolute F)) =>
    f.val 1) h)

theorem constantSection_fixed (g : Group3 F) :
    indRep borel (chars (absolute F)⁻¹ 1 (absolute F)) g (constantSection F) = constantSection F :=
  rfl

theorem exponent_line (χ : ContinuousQuasiChar F) (π : Fˣ) :
    ABlock.exponent (.line χ 0 : ABlock F) π =
      -Real.log ‖(χ π : ℂ)‖ / Real.log (residueCard F : ℝ) := by
  have h : ABlock.Scalar (.line χ 0 : ABlock F) χ := (pow_one χ).symm
  rw [ABlock.exponent,h.omega_eq]
  simp [Block.dim]

theorem ordered_absolute (π : Fˣ) (hπ : ord F (π : F) = 1) :
    Ordered π [.line (absolute F) 0, .line 1 0, .line (absolute F)⁻¹ 0] := by
  have ho : unitOrder F π = 1 := WithTop.coe_injective (by
    rw [← ord_coe_eq_unitOrder,hπ,WithTop.coe_one])
  have hq : 1 < (residueCard F : ℝ) := by exact_mod_cast one_lt_residueCard F
  have hlog := (Real.log_pos hq).ne'
  have hν : (absolute F π : ℂ) = (residueCard F : ℂ)⁻¹ := by
    rw [absolute_apply,ho,zpow_neg,zpow_one]
  simp [Ordered,exponent_line,hν,
    norm_inv,Real.log_inv,div_self hlog,neg_div]


end
end GL3LLC.Full
