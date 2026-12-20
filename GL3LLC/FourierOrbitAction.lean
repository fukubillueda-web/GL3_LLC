import GL3LLC.FourierBranchRank
import GL3LLC.FourierResidueBlock
import GL3LLC.FourierPolynomialStalk
import GL3LLC.FourierBlockTrace

open LanglandsFirstMainLemma
open scoped Polynomial LaurentSeries GL3LLC.CloseFields

namespace GL3LLC.Fourier.Stationary
open LocalWeil CubicInductionConstant Invariants PolynomialStalk LaurentEmbedding
noncomputable section

variable {k : Type} [Field k] [Finite k] {p : ℕ} [Fact p.Prime] [CharP k p]
  (ψ : FiniteAddChar (ZMod p)) (hψ : ψ ≠ 1)

/-- The two Weil elements needed to evaluate a determinant line at −1. -/
inductive Test | frobenius | inertia

/-- The return map on one geometric fiber and the action of a fixed
inertia element on the entire induced orbit. -/
structure Orbit (d : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V] where
  ret : V ≃ₗ[ℂ] V
  inert : (Fin d → V) ≃ₗ[ℂ] (Fin d → V)

namespace Orbit

variable {d : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (A : Orbit d V)

def block (z : ℂˣ) : Test → ActionBlock
  | .frobenius => .ofEnd (ResidueBlock.cyc d ((z : ℂ) • A.ret.toLinearMap))
  | .inertia => .ofEnd A.inert.toLinearMap

theorem invertible (hd : 0 < d) (z : ℂˣ) (t : Test) : (A.block z t).det ≠ 0 := by
  cases t with
  | inertia =>
    change LinearMap.det A.inert.toLinearMap ≠ 0
    simpa only [LinearEquiv.coe_det] using (LinearEquiv.det A.inert).ne_zero
  | frobenius =>
    apply ResidueBlock.det_cyc_ne_zero d hd
    rw [LinearMap.det_smul]
    refine mul_ne_zero (pow_ne_zero _ z.ne_zero) ?_
    simpa only [LinearEquiv.coe_det] using (LinearEquiv.det A.ret).ne_zero

theorem frobenius_ratio (hd : 0 < d) (z w : ℂˣ) :
    (A.block z .frobenius).det / (A.block w .frobenius).det =
      ((z:ℂ) / (w:ℂ)) ^ Module.finrank ℂ V := by
  apply ResidueBlock.det_cyc_ratio d hd
  simpa only [LinearEquiv.coe_det] using (LinearEquiv.det A.ret).ne_zero

end Orbit

abbrev Place (f : k[X]) := {P // P ∈ criticalFactors (Polynomial.derivative f)}

namespace Place

variable {f : k[X]} (P : Place f)

omit [Finite k] in
theorem positive : 0 < P.val.natDegree := (criticalFactors_spec P.property).2.1.natDegree_pos

local instance irred : Fact (Irreducible P.val) := ⟨(criticalFactors_spec P.property).2.1⟩
local instance finiteResidue : Finite (AdjoinRoot P.val) :=
  let e := (AdjoinRoot.powerBasis (criticalFactors_spec P.property).2.1.ne_zero).basis.equivFun
  Finite.of_injective e e.injective
local instance residueChar : CharP (AdjoinRoot P.val) p :=
  CharP.of_ringHom_of_ne_zero (algebraMap k (AdjoinRoot P.val)) p (Nat.Prime.ne_zero Fact.out)

abbrev generic : WeilObject (AdjoinRoot P.val)⸨X⸩ :=
  let h := (critical_order_adjoinRoot f P.val P.property).2.2.2.2
  branchInd _ h.1 h.2.1

abbrev special : WeilObject (AdjoinRoot P.val)⸨X⸩ := trivialObject (AdjoinRoot P.val)

include hψ in
theorem rank_difference :
    Module.finrank ℂ (FT ψ (generic P)) = Module.finrank ℂ (FT ψ (special P)) +
      criticalMultiplicity (Polynomial.derivative f) P.val := by
  have h := (critical_order_adjoinRoot f P.val P.property).2.2.2.2
  rw [generic,branchInd_rank ψ hψ _ h.1 h.2.1,h.2.2,Int.toNat_natCast]

structure Terms where
  perm : Orbit P.val.natDegree (FT ψ (generic P))
  const : Orbit P.val.natDegree (FT ψ (special P))

def value (χ : LocalQuasiCharData k⸨X⸩) := (RayLine.extend χ.character).trace P.val

theorem value_ratio (χ η : LocalQuasiCharData k⸨X⸩) :
    value P χ / value P η =
      (χ.character (parameterUnit k) / η.character (parameterUnit k)) ^ P.val.natDegree /
        (χ.character (polynomialUnit P.val) / η.character (polynomialUnit P.val)) := by
  unfold value
  rw [RayLine.cycle_formula _ _ (criticalFactors_spec P.property).1,
      RayLine.cycle_formula _ _ (criticalFactors_spec P.property).1, div_div_div_comm, div_pow]
  rfl

variable {ψ} {P : Place f} (A : Terms ψ P) (χ η : LocalQuasiCharData k⸨X⸩)

def numerator (t : Test) := A.perm.block (value P χ) t
def denominator (t : Test) := A.const.block (value P χ) t

def factor (t : Test) : ℂˣ :=
  Units.mk0 (numerator A χ t).det (A.perm.invertible P.positive _ _) /
    Units.mk0 (denominator A χ t).det (A.const.invertible P.positive _ _)

theorem inertia : factor A χ .inertia = factor A η .inertia := rfl

include hψ in
theorem factor_ratio :
    factor A χ .frobenius / factor A η .frobenius =
      (value P χ / value P η) ^ criticalMultiplicity (Polynomial.derivative f) P.val := by
  unfold factor
  rw [div_div_div_comm]
  apply Units.ext
  simp only [Units.val_div_eq_div_val, Units.val_mk0, numerator, denominator, Units.val_pow_eq_pow_val,
    Orbit.frobenius_ratio _ P.positive, rank_difference ψ hψ P, pow_add]
  exact mul_div_cancel_left₀ _ (pow_ne_zero _ (div_ne_zero (value P χ).ne_zero (value P η).ne_zero))

end Place

include hψ in
theorem product_ratio {f : k[X]} (B : ∀ P : Place f, Place.Terms ψ P)
    (χ η : LocalQuasiCharData k⸨X⸩) :
    (∏ P, Place.factor (B P) χ .frobenius) / (∏ P, Place.factor (B P) η .frobenius) =
      criticalProduct (χ.character / η.character).toMonoidHom (Polynomial.derivative f) := by
  rw [← Finset.prod_div_distrib, criticalProduct, ← Finset.prod_coe_sort (criticalFactors (Polynomial.derivative f))]
  apply Finset.prod_congr rfl
  intro P _
  rw [Place.factor_ratio hψ, Place.value_ratio]
  rfl

end
end GL3LLC.Fourier.Stationary
