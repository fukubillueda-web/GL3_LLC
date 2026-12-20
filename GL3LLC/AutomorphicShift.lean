import GL3LLC.IwahoriDeterminantPhase
import GL3LLC.CubicIwahoriBasis
import GL3LLC.ClassicalGodementJacquet

/-!
# The shifted cubic multiplier in the automorphic test function

In the adapted basis, multiplication by `β + c` shifts the Iwahori
filtration by its field order. Its determinant is the norm and its
trace phase splits into the original phase and the determinant twist.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.AutomorphicCubic

open Section17IwahoriPowers IwahoriDeterminantPhase CubicIwahoriBasis
open CubicStationaryArithmetic GodementJacquet

variable (F E : Type) [Field F] [Field E]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [ValuativeExtension F E] [Module.Finite F E]
  (hdeg : Module.finrank F E = 3) (hres : residueDegree F E = 1)
  (pi : ringOfIntegers E) (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))

/-- Multiplication by a nonzero field element in the adapted basis. -/
noncomputable def embUnit : Eˣ →* Group3 F :=
  Units.map (emb F E hdeg hres pi hpi).toMonoidHom

@[simp]
theorem embUnit_val (x : Eˣ) :
    (embUnit F E hdeg hres pi hpi x).val = emb F E hdeg hres pi hpi (x : E) := rfl

@[simp]
theorem det_embUnit (x : Eˣ) :
    Matrix.GeneralLinearGroup.det (embUnit F E hdeg hres pi hpi x) = normUnits F E x :=
  Units.ext (det_emb F E hdeg hres pi hpi (x : E))

include hdeg hres in
/-- The scalar shift cannot cancel a term whose order is prime to three. -/
theorem shift_order (m : ℕ) (hprime : ¬ 3 ∣ m) (beta : E)
    (hbeta : ord E beta = ((-(m : ℤ)) : WithTop ℤ))
    (psi : LocalAddCharData F) (nu : LocalQuasiCharData F) (c : F)
    (hc : TwistCoefficient F psi nu c) :
    ord E (beta + algebraMap F E c) = ((-(S m (nu.conductor - 1) : ℤ)) : WithTop ℤ) := by
  rcases hc.1 with ⟨hd, rfl⟩ | ⟨_, hord⟩
  · simpa only [map_zero, add_zero, S, hd, mul_zero, Nat.max_zero] using hbeta
  · have hram := finrank_eq_ramificationIndex_mul_residueDegree F E
    rw [hdeg, hres, mul_one] at hram
    exact StationaryActualDenominatorCompletion.actualStationaryXnu_order F E m _
      hprime hram.symm beta c hbeta hord

/-- The two depth bounds for the Fourier support, together with the
valuation of the determinant. -/
theorem embUnit_depth (s : ℕ) (x : Eˣ)
    (hx : ord E (x : E) = ((-(s : ℤ)) : WithTop ℤ)) :
    let b := embUnit F E hdeg hres pi hpi x
    InIwahoriPower F (-(s : ℤ)) b.val ∧ InIwahoriPower F (s : ℤ) (b⁻¹).val ∧
      ord F b.val.det = ((-(s : ℤ)) : WithTop ℤ) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [embUnit_val, emb_mem_iff, mem_lattice, hx]
    simp
  · rw [← map_inv, embUnit_val, emb_mem_iff, mem_lattice, Units.val_inv_eq_inv_val,
      ord_inv, hx]
    simp
  · rw [embUnit_val, det_emb]
    change ord F (LanglandsFirstMainLemma.norm F E (x : E)) = _
    rw [ord_norm, hres, one_nsmul, hx]

theorem trace_shift (beta : E) (c : F) (x : Eˣ) (hx : (x : E) = beta + algebraMap F E c) :
    (embUnit F E hdeg hres pi hpi x).val.trace = Algebra.trace F E beta + 3 * c := by
  rw [embUnit_val, trace_emb, hx, map_add, Algebra.trace_algebraMap, hdeg, nsmul_eq_mul]
  norm_num

theorem trace_shift_mul (beta : E) (c : F) (x : Eˣ)
    (hx : (x : E) = beta + algebraMap F E c) (X : Mat F) :
    ((embUnit F E hdeg hres pi hpi x).val * X).trace =
      (emb F E hdeg hres pi hpi beta * X).trace + c * X.trace := by
  rw [embUnit_val, hx, map_add, add_mul, Matrix.trace_add, AlgHom.commutes,
    ← Algebra.smul_def, Matrix.trace_smul, smul_eq_mul]

end GL3LLC.AutomorphicCubic
