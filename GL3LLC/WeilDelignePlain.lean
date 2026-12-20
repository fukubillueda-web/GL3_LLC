import GL3LLC.WeilDeligneFactors
import GL3LLC.RankTwoClasses

/-!
# Irreducible Weil representations with zero monodromy

After an unramified twist the representation has finite image. This
gives semisimplicity at every Weil element and therefore at geometric
Frobenius. Trivial monodromy leaves all inertia invariants in the
kernel and gives an empty determinant on the quotient.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.Full

open CategoryTheory LocalWeil

noncomputable section

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

section Plain

variable (V : FDRep ℂ (W F)) (hV : smooth F V) (hi : LocalWeil.Irreducible F V)

include hV hi in
theorem semisimple_of_irreducible (g : W F) : Module.End.IsSemisimple (V.ρ g) := by
  obtain ⟨φ, _, _, hfin⟩ := exists_finite_unramified_twist F V hV hi
  let U := MonomialInduction.twist V φ
  obtain ⟨i, j, hij, he⟩ := hfin.exists_lt_map_eq_of_forall_mem
    (f := fun i : ℕ => U.ρ (g ^ i)) (fun i => Set.mem_range_self (g ^ i) (f := U.ρ))
  have hpow : U.ρ g ^ (j - i) = 1 := by
    apply ((Group.isUnit (g ^ i)).map U.ρ).mul_right_inj.mp
    rw [← map_pow, ← map_mul, pow_mul_pow_sub _ hij.le, mul_one]
    exact he.symm
  have hu : Module.End.IsSemisimple (U.ρ g) := by
    have hn : ((j - i : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (Nat.sub_pos_of_lt hij).ne'
    apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero
      (Polynomial.separable_X_pow_sub_C (1 : ℂ) hn one_ne_zero).squarefree
    simp [hpow]
  have hs := Parameter.semisimple_smul hu (φ g)⁻¹
  change Module.End.IsSemisimple ((↑((φ g)⁻¹) : ℂ) • ((φ g : ℂ) • V.ρ g)) at hs
  rwa [Units.val_inv_eq_inv_val, inv_smul_smul₀ (φ g).ne_zero] at hs

/-- The parameter with underlying irreducible Weil representation V. -/
def plain : Parameter F where
  rep := V
  sm := hV
  ss := by
    obtain ⟨Φ, hΦ⟩ := geometric_exists F
    exact ⟨Φ, hΦ, semisimple_of_irreducible V hV hi Φ⟩
  N := 0
  nil := ⟨1, pow_one _⟩
  cov := by simp

theorem plain_inertiaKernel : (plain V hV hi).inertiaKernel = ⊤ :=
  Submodule.eq_top_iff'.mpr fun _ => rfl

theorem plain_standardL (Φ : W F) (s : ℂ) :
    (plain V hV hi).standardL Φ s = standardL F V Φ s := by
  let T := LinearEquiv.ofTop _ (plain_inertiaKernel V hV hi)
  rw [Parameter.standardL, standardL, ← LinearMap.det_conj _ T]
  rfl

theorem plain_eps (Φ : W F) (ψ : LocalAddCharData F) (s : ℂ) :
    (plain V hV hi).eps Φ ψ s = epsilon F V ψ s := by
  letI : Subsingleton ((inertiaFixed F V) ⧸ (plain V hV hi).inertiaKernel) :=
    Submodule.Quotient.subsingleton_iff.mpr (plain_inertiaKernel V hV hi)
  rw [Parameter.eps, Parameter.correction, LinearMap.det_eq_one_of_subsingleton, mul_one]
  rfl

theorem plain_iso (U : FDRep ℂ (W F)) (hU : smooth F U) (hj : LocalWeil.Irreducible F U)
    (i : V ≅ U) : (plain V hV hi).Isomorphic (plain U hU hj) := by
  refine ⟨FDRep.isoToLinearEquiv i, ?_, fun _ => map_zero _⟩
  intro g v
  change FDRep.isoToLinearEquiv i (V.ρ g v) = U.ρ g (FDRep.isoToLinearEquiv i v)
  rw [FDRep.Iso.conj_ρ i]
  simp

theorem plain_twist (ν : ContinuousQuasiChar F) :
    (plain V hV hi).twist ν = plain (MonomialInduction.twist V (lift F ν))
      (smooth_twist F V ν hV) (CubicWeil.irreducible_twist F V (lift F ν) hi) := rfl

end Plain

/-- An irreducible two-dimensional Weil class with monodromy zero. -/
def ofTwo (r : RankTwo.WeilClass F) : Parameter F :=
  plain r.out.rep r.out.sm r.out.irr

@[simp] theorem ofTwo_dim (r : RankTwo.WeilClass F) : (ofTwo r).dim = 2 :=
  r.out.dim

theorem ofTwo_twist (r : RankTwo.WeilClass F) (ν : ContinuousQuasiChar F) :
    ((ofTwo r).twist ν).Isomorphic (ofTwo (r.twist ν)) := by
  have he : (r.out.twist ν).cls = (r.twist ν).out.cls := by
    rw [RankTwo.Weil.cls_twist, show r.out.cls = r from Quotient.out_eq r]
    exact (Quotient.out_eq _).symm
  obtain ⟨i⟩ := (RankTwo.Weil.cls_eq_iff _ _).mp he
  exact plain_iso (r.out.twist ν).rep (r.out.twist ν).sm (r.out.twist ν).irr _ _ _ i

theorem ofTwo_det (r : RankTwo.WeilClass F) : (ofTwo r).det = r.det :=
  congrArg RankTwo.WeilClass.det (show r.out.cls = r from Quotient.out_eq r)

theorem ofTwo_eps (r : RankTwo.WeilClass F) (Φ : W F) (ψ : LocalAddCharData F) (s : ℂ) :
    (ofTwo r).eps Φ ψ s = r.eps ψ s := by
  rw [ofTwo, plain_eps, ← RankTwo.Weil.eps_cls, show r.out.cls = r from Quotient.out_eq r]

theorem ofTwo_standardL (r : RankTwo.WeilClass F) (Φ : W F) (s : ℂ) :
    (ofTwo r).standardL Φ s = r.standardL Φ s := by
  rw [ofTwo, plain_standardL, ← RankTwo.Weil.standardL_cls, show r.out.cls = r from Quotient.out_eq r]

/-- An irreducible three-dimensional Weil class with monodromy zero. -/
def ofThree (r : RankThree.WeilClass F) : Parameter F :=
  plain r.out.rep r.out.sm r.out.irr

@[simp] theorem ofThree_dim (r : RankThree.WeilClass F) : (ofThree r).dim = 3 :=
  r.out.dim

theorem ofThree_twist (r : RankThree.WeilClass F) (ν : ContinuousQuasiChar F) :
    ((ofThree r).twist ν).Isomorphic (ofThree (r.twist ν)) := by
  have he : (r.out.twist ν).cls = (r.twist ν).out.cls := by
    rw [RankThree.Weil.cls_twist, show r.out.cls = r from Quotient.out_eq r]
    exact (Quotient.out_eq _).symm
  obtain ⟨i⟩ := (RankThree.Weil.cls_eq_iff _ _).mp he
  exact plain_iso (r.out.twist ν).rep (r.out.twist ν).sm (r.out.twist ν).irr _ _ _ i

theorem ofThree_det (r : RankThree.WeilClass F) : (ofThree r).det = r.det :=
  congrArg RankThree.WeilClass.det (show r.out.cls = r from Quotient.out_eq r)

theorem ofThree_eps (r : RankThree.WeilClass F) (Φ : W F) (ψ : LocalAddCharData F) (s : ℂ) :
    (ofThree r).eps Φ ψ s = r.eps ψ s := by
  rw [ofThree, plain_eps, ← RankThree.Weil.eps_cls, show r.out.cls = r from Quotient.out_eq r]

theorem ofThree_standardL (r : RankThree.WeilClass F) (Φ : W F) (s : ℂ) :
    (ofThree r).standardL Φ s = r.standardL Φ s := by
  rw [ofThree, plain_standardL, ← RankThree.Weil.standardL_cls, show r.out.cls = r from Quotient.out_eq r]

end
end GL3LLC.Full
