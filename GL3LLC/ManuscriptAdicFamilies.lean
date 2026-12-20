import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.Analysis.Complex.Cardinality
import Mathlib.Topology.Algebra.Module.Cardinality
import GL3LLC.ManuscriptAudit

/-!
# Proposition 11.5 over an arbitrary auxiliary prime

The Fourier representations and the character families are the original ones.
Here the continuity, fields of definition, lattices, and cohomology are indexed
by the chosen comparison ι : ℂ ≃+* PadicAlgCl ℓ for any prime ℓ distinct from 3.
Only the coefficient-dependent definitions and arguments are specialized anew.
The cited geometric inputs below are the uniform versions of the same references
used for the original auxiliary prime. No determinant-family conclusion or
underived coefficient-change is assumed.
-/

open LanglandsFirstMainLemma
open scoped LaurentSeries Polynomial GL3LLC.CloseFields GL3LLC.Fourier TensorProduct
namespace GL3LLC.Fourier.Geometry.Adic
open AffineEtale LocalWeil MonomialInduction CubicInductionConstant WittPolar
open LaurentConstants CubicResidueData
noncomputable section

open Cardinal in
open scoped Cardinal in
/-- The comparison is available for every prime. No choice of a comparison
is required as an extra classical input. -/
theorem comparison_exists (p : ℕ) [Fact p.Prime] : Nonempty (ℂ ≃+* PadicAlgCl p) := by
  have h : #(ℚ_[p]) = 𝔠 := by
    apply le_antisymm
    · unfold Padic CauSeq.Completion.Cauchy
      apply mk_quotient_le.trans
      apply (mk_subtype_le _).trans_eq
      rw [← power_def, mk_nat, Cardinal.mkRat, aleph0_power_aleph0]
    exact continuum_le_cardinal_of_nontriviallyNormedField _
  have h' : #(PadicAlgCl p) = 𝔠 := by
    apply le_antisymm
    · exact (Algebra.IsAlgebraic.cardinalMk_le_max ℚ_[p] (PadicAlgCl p)).trans
        (max_le h.le aleph0_lt_continuum.le)
    rw [← h]
    exact mk_le_of_injective (algebraMap ℚ_[p] (PadicAlgCl p)).injective
  exact IsAlgClosed.ringEquiv_of_equiv_of_charZero
    (by rw [mk_complex]; exact aleph0_lt_continuum) (Cardinal.eq.mp (mk_complex.trans h'.symm))

variable {ℓ : ℕ} [Fact ℓ.Prime] [Fact (ℓ ≠ 3)]
variable {ι : ℂ ≃+* PadicAlgCl ℓ}
section
variable {k K : Type} [Field k] [Field K] [Finite K]

structure Sheaf (ι : ℂ ≃+* PadicAlgCl ℓ) (k : Type) [Field k] [Fact (ℓ ≠ 3)] where
  n : ℕ
  α : ℂˣ
  ρ : Loop (genericPoint (Torus k)) →* Matrix (Fin n) (Fin n) ℂ
  continuous : ∀ i j, Continuous (fun g => ι (ρ g i j))
  rational : ∃ L : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ),
    FiniteDimensional ℚ_[ℓ] L ∧ ∀ g i j, ι (ρ g i j) ∈ L

def Sheaf.expand (H : Sheaf ι k) (o : Source) (A : Family k) : Prop :=
  ∀ (K : Type) [Field K] [Finite K] [CharP K 3] (y : k[X] →+* K) (g : W K⸨X⸩),
    Germ.tr (A K y) g = (((H.α ^ LaurentConstants.constDegree (y.comp Polynomial.C)) ^
      unitOrder K⸨X⸩ (recMap K⸨X⸩ g) : ℂˣ) : ℂ) * Matrix.trace (H.ρ (atGerm o y g))

def Realized (ι : ℂ ≃+* PadicAlgCl ℓ) (o : Source) (A : Family k) : Prop :=
  ∃ H : Sheaf ι k, H.expand o A

def Both (ι : ℂ ≃+* PadicAlgCl ℓ) (A B : Family k) : Prop :=
  ∃ H : Sheaf ι k, H.expand .zero A ∧ H.expand .infinity B

def Sheaf.tensor (H : Sheaf ι k) (L : Line k) : Sheaf ι k where
  n := H.n
  α := H.α * L.α
  ρ :=
    { toFun := fun g => (L.χ g : ℂ) • H.ρ g
      map_one' := by simp
      map_mul' := by
        intro g h
        rw [map_mul,map_mul,Units.val_mul,smul_mul_assoc,mul_smul_comm,smul_smul] }
  continuous := by
    intro i j
    simp only [MonoidHom.coe_mk,OneHom.coe_mk,Matrix.smul_apply,smul_eq_mul,map_mul]
    exact (L.lc.comp (fun a => ι (a:ℂ))).continuous.mul (H.continuous i j)
  rational := by
    obtain ⟨E,hE,h⟩ := H.rational
    let s := (fun a : ℂˣ => ι (a:ℂ)) '' Set.range L.χ
    let M := IntermediateField.adjoin ℚ_[ℓ] s
    haveI : Finite s := L.finite.image _
    haveI : FiniteDimensional ℚ_[ℓ] M := IntermediateField.finiteDimensional_adjoin
      fun a _ => (Algebra.IsAlgebraic.isAlgebraic a).isIntegral
    refine ⟨E ⊔ M, IntermediateField.finiteDimensional_sup E M, ?_⟩
    intro g i j
    simp only [MonoidHom.coe_mk,OneHom.coe_mk,Matrix.smul_apply,smul_eq_mul,map_mul]
    apply mul_mem
    · apply (le_sup_right : M ≤ E ⊔ M)
      exact IntermediateField.subset_adjoin _ s ⟨_,Set.mem_range_self g,rfl⟩
    · exact (le_sup_left : E ≤ E ⊔ M) (h g i j)

theorem Sheaf.expand_tensor (H : Sheaf ι k) (L : Line k) {o : Source} {A : Family k}
    {f : Fourier.Family k} (h : H.expand o A) (hl : L.realizes o f) :
    (H.tensor L).expand o (twistFamily A f) := by
  intro K _ _ _ y g
  rw [twistFamily,Germ.tr_tensor,h K y g,← hl K y g]
  have he (u) : Matrix.trace ((H.tensor L).ρ u) = (L.χ u : ℂ) * Matrix.trace (H.ρ u) :=
    Matrix.trace_smul (L.χ u : ℂ) (H.ρ u)
  rw [he]
  simp only [Line.value,tensor,mul_pow,mul_zpow,Units.val_mul]
  ac_rfl

/-- A continuous arithmetic line with an independent Frobenius scalar. -/
structure DetLine (ι : ℂ ≃+* PadicAlgCl ℓ) (k : Type) [Field k] [Fact (ℓ ≠ 3)] where
  α : ℂˣ
  χ : Loop (genericPoint (Torus k)) →* ℂˣ
  continuous : Continuous fun g => ι (χ g : ℂ)
  rational : ∃ L : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ),
    FiniteDimensional ℚ_[ℓ] L ∧ ∀ g, ι (χ g : ℂ) ∈ L

def DetLine.value (L : DetLine ι k) (o : Source) (y : k[X] →+* K) (g : W K⸨X⸩) : ℂˣ :=
  (L.α ^ constDegree (y.comp Polynomial.C)) ^ unitOrder K⸨X⸩ (recMap K⸨X⸩ g) *
    L.χ (atGerm o y g)

/-- The determinant character has the original matrix field of definition. -/
def Sheaf.determinant (H : Sheaf ι k) : DetLine ι k where
  α := H.α ^ H.n
  χ := (Matrix.detMonoidHom.comp H.ρ).toHomUnits
  continuous := by
    change Continuous fun g => ι (H.ρ g).det
    simp only [RingEquiv.map_det]
    exact (continuous_matrix H.continuous).matrix_det
  rational := by
    obtain ⟨L, hL, h⟩ := H.rational
    refine ⟨L, hL, fun g => ?_⟩
    let M : Matrix (Fin H.n) (Fin H.n) L := Matrix.of fun i j => ⟨ι (H.ρ g i j), h g i j⟩
    change ι (H.ρ g).det ∈ L
    rw [RingEquiv.map_det, show ι.mapMatrix (H.ρ g) = L.val.mapMatrix M from rfl,
      ← AlgHom.map_det]
    exact M.det.property

@[simp] theorem Sheaf.determinant_apply (H : Sheaf ι k) (γ : Loop (genericPoint (Torus k))) :
    (H.determinant.χ γ : ℂ) = (H.ρ γ).det := rfl

/-- Trace of the whole local action, with its constant twist. -/
def Sheaf.trace (H : Sheaf ι k) (o : Source) (y : k[X] →+* K) (g : W K⸨X⸩) : ℂ :=
  (((H.α ^ LaurentConstants.constDegree (y.comp Polynomial.C)) ^
    unitOrder K⸨X⸩ (recMap K⸨X⸩ g) : ℂˣ) : ℂ) * Matrix.trace (H.ρ (atGerm o y g))

section Comparison

variable (H : Sheaf ι k) (o : Source) (y : k[X] →+* K) (g : W K⸨X⸩)

private theorem atGerm_pow (m : ℕ) : atGerm o y (g ^ m) = atGerm o y g ^ m := by
  rw [atGerm, atGerm, Subgroup.coe_pow, map_pow, map_pow]

private def constScalar (a : ℂˣ) : W K⸨X⸩ →* ℂˣ where
  toFun g := a ^ Full.degree K⸨X⸩ g
  map_one' := by rw [Full.degree_one, zpow_zero]
  map_mul' g h := by rw [Full.degree_mul, zpow_add]

private def localMatrix : Matrix (Fin H.n) (Fin H.n) ℂ :=
  (constScalar (H.α ^ constDegree (y.comp Polynomial.C)) g : ℂ) • H.ρ (atGerm o y g)

private theorem localMatrix_trace_pow (m : ℕ) :
    Matrix.trace (localMatrix H o y g ^ m) = H.trace o y (g ^ m) := by
  rw [localMatrix, smul_pow, Matrix.trace_smul, smul_eq_mul, ← map_pow, ← atGerm_pow,
    ← Units.val_pow_eq_pow_val, ← map_pow]
  rfl

private theorem localMatrix_det :
    (localMatrix H o y g).det = (H.determinant.value o y g : ℂ) := by
  let d := constDegree (y.comp Polynomial.C)
  let z := Full.degree K⸨X⸩ g
  have he : (((H.α ^ d) ^ z : ℂˣ) ^ H.n) = ((H.α ^ H.n) ^ d : ℂˣ) ^ z := by
    rw [pow_right_comm H.α H.n d, ← zpow_natCast ((H.α ^ d) ^ z) H.n,
      ← zpow_natCast (H.α ^ d) H.n, ← zpow_mul, ← zpow_mul, mul_comm z]
  rw [localMatrix, Matrix.det_smul, Fintype.card_fin, ← Units.val_pow_eq_pow_val,
    DetLine.value, Units.val_mul, Sheaf.determinant_apply]
  exact congrArg (fun u : ℂˣ => (u : ℂ) * (H.ρ (atGerm o y g)).det) he

/-- A trace expansion at a puncture determines the determinant line on
the entire local Weil group. -/
theorem Sheaf.expand_det [CharP K 3] {o : Source} {A : Family k} (h : H.expand o A)
    (y : k[X] →+* K) (g : W K⸨X⸩) :
    Germ.det (A K y) g = H.determinant.value o y g := by
  apply Units.ext
  rw [← localMatrix_det]
  apply Germ.det_of_trace_powers
  intro m
  rw [localMatrix_trace_pow]
  exact h K y (g ^ m)

end Comparison

namespace DetLine

/-- A finite arithmetic character defines a determinant line. -/
def ofLine (ι : ℂ ≃+* PadicAlgCl ℓ) (M : Line k) : DetLine ι k where
  α := M.α
  χ := M.χ
  continuous := (M.lc.comp (fun z => ι (z : ℂ))).continuous
  rational := by
    let s := (fun z : ℂˣ => ι (z : ℂ)) '' Set.range M.χ
    haveI : Finite s := M.finite.image _
    refine ⟨IntermediateField.adjoin ℚ_[ℓ] s, ?_, fun g =>
      IntermediateField.subset_adjoin _ s ⟨_,Set.mem_range_self g,rfl⟩⟩
    exact IntermediateField.finiteDimensional_adjoin
      fun z _ => (Algebra.IsAlgebraic.isAlgebraic z).isIntegral

theorem ofLine_value (ι : ℂ ≃+* PadicAlgCl ℓ) (M : Line k) (o : Source)
    (y : k[X] →+* K) (g : W K⸨X⸩) :
    (ofLine ι M).value o y g = M.value o y g := rfl

def mul (L M : DetLine ι k) : DetLine ι k where
  α := L.α * M.α
  χ := L.χ * M.χ
  continuous := by
    simp only [MonoidHom.mul_apply, Units.val_mul, map_mul]
    exact L.continuous.mul M.continuous
  rational := by
    obtain ⟨E,hE,h⟩ := L.rational
    obtain ⟨F,hF,h'⟩ := M.rational
    refine ⟨E ⊔ F, IntermediateField.finiteDimensional_sup E F, fun g => ?_⟩
    rw [MonoidHom.mul_apply, Units.val_mul, map_mul]
    exact mul_mem ((le_sup_left : E ≤ E ⊔ F) (h g)) ((le_sup_right : F ≤ E ⊔ F) (h' g))

theorem mul_value (L M : DetLine ι k) (o : Source) (y : k[X] →+* K) (g : W K⸨X⸩) :
    (L.mul M).value o y g = L.value o y g * M.value o y g := by
  simp only [value, mul, mul_pow, mul_zpow, MonoidHom.mul_apply]
  exact mul_mul_mul_comm _ _ _ _

def inv (L : DetLine ι k) : DetLine ι k where
  α := L.α⁻¹
  χ := L.χ⁻¹
  continuous := by
    simp only [MonoidHom.inv_apply, Units.val_inv_eq_inv_val, map_inv₀]
    exact L.continuous.inv₀ fun g => (map_ne_zero ι).mpr (L.χ g).ne_zero
  rational := by
    obtain ⟨E,hE,h⟩ := L.rational
    refine ⟨E,hE,fun g => ?_⟩
    rw [MonoidHom.inv_apply, Units.val_inv_eq_inv_val, map_inv₀]
    exact inv_mem (h g)

theorem inv_value (L : DetLine ι k) (o : Source) (y : k[X] →+* K) (g : W K⸨X⸩) :
    L.inv.value o y g = (L.value o y g)⁻¹ := by
  simp only [value, inv, inv_pow, inv_zpow, MonoidHom.inv_apply, mul_inv]

def realizes (L : DetLine ι k) (o : Source) (f : Fourier.Family k) : Prop :=
  ∀ (K : Type) [Field K] [Finite K] [CharP K 3] (y : k[X] →+* K) (g : W K⸨X⸩),
    L.value o y g = f K y (recMap K⸨X⸩ g)

end DetLine
end

section
section Restriction

variable {R : Type} [CommRing R] {x y : Point R}

private theorem trace_transport {n : ℕ} (ρ : Loop x →* Matrix (Fin n) (Fin n) ℂ)
    (p q : AffineEtale.Path x y) (g : Loop y) :
    Matrix.trace (ρ (Loop.transport p g)) = Matrix.trace (ρ (Loop.transport q g)) := by
  let h : Loop x := p.trans q.symm
  have eq : Loop.transport q g = h * Loop.transport p g * h⁻¹ := by
    apply AffineEtale.Path.ext
    intro A b
    simp only [Loop.mul_app, Loop.inv_app, h, Loop.transport, MulEquiv.coe_mk, Equiv.coe_fn_mk,
      AffineEtale.Path.trans, AffineEtale.Path.symm, Equiv.trans_apply, Equiv.apply_symm_apply,
      Equiv.symm_trans_apply, Equiv.symm_symm]
  rw [eq, map_mul, Matrix.trace_mul_comm (ρ _), ← map_mul, ← mul_assoc, inv_mul_cancel, one_mul]

variable [IsDomain R] {F E : Type} [Field F] [Field E]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [ValuativeExtension F E] [Module.Finite F E] [Algebra.IsSeparable F E]

private theorem trace_inclusion {n : ℕ} (ρ : Loop x →* Matrix (Fin n) (Fin n) ℂ)
    (u : R →+* F) (v : R →+* E)
    (h : ∀ r, v r = algebraMap F E (u r)) (g : W E) :
    Matrix.trace (ρ (Loop.transport (path_exists x (geometricPoint v)).some
      (galoisLoop v g.val))) =
      Matrix.trace (ρ (Loop.transport (path_exists x (geometricPoint u)).some
        (galoisLoop u (inclusion F E g).val))) := by
  let e : (geometricPoint v).Ω ≃ₐ[R] (geometricPoint u).Ω :=
    { (closureEquiv F E).toRingEquiv with
      commutes' := by
        intro r
        change closureEquiv F E (algebraMap E (AlgebraicClosure E) (v r)) =
          algebraMap F (AlgebraicClosure F) (u r)
        rw [h r, ← IsScalarTower.algebraMap_apply, AlgEquiv.commutes] }
  let p := AffineEtale.Path.ofEquiv e
  have hp : Loop.transport p (galoisLoop u (inclusion F E g).val) = galoisLoop v g.val := by
    apply AffineEtale.Path.ext
    intro A b
    apply (p.app A).injective
    change p.app A ((p.app A).symm _) = _
    rw [Equiv.apply_symm_apply]
    apply AlgHom.ext
    intro s
    exact inclusion_apply F E g (b s)
  rw [← hp, Loop.transport_trans]
  exact trace_transport ρ _ _ _

end Restriction

variable {k K : Type} [Field k] [Field K]

private theorem puncture_comp (f : k →+* K) (y : k[X] →+* k) (r : Torus k) :
    puncture (f.comp y) .zero r = WittLift.map f (puncture y .zero r) := by
  have hp : WittLift.map f (parameterUnit k) = (parameterUnit K : K⸨X⸩) := by
    rw [parameterUnit_val, LaurentConstants.map_single, map_one, parameterUnit_val]
  induction r using LaurentPolynomial.induction_on' with
  | add p q ih₁ ih₂ => rw [map_add, map_add, map_add, ih₁, ih₂]
  | C_mul_T n b =>
    simp only [puncture, map_mul, LaurentPolynomial.eval₂_C, RingHom.comp_apply,
      HahnSeries.C_apply, LaurentConstants.map_single, LaurentPolynomial.eval₂_T, Units.val_zpow_eq_zpow_val,
      map_zpow₀, hp]

private theorem degree_id : constDegree (RingHom.id k) = 1 := by
  change constDegree (algebraMap k k) = 1
  rw [constDegree_algebraMap, Module.finrank_self]

variable [Finite k] [Finite K]

private theorem order_inclusion (f : k →+* K) (g : W (Extension f)) :
    unitOrder k⸨X⸩ (recMap k⸨X⸩ (inclusion k⸨X⸩ (Extension f) g)) =
      (constDegree f : ℤ) * unitOrder (Extension f) (recMap (Extension f) g) := by
  apply WithTop.coe_eq_coe.mp
  rw [← ord_coe_eq_unitOrder, recMap_inclusion, coe_normUnits, norm_apply,
    ord_norm, Extension.residue, ord_coe_eq_unitOrder, ← WithTop.coe_nsmul, nsmul_eq_mul]

variable [CharP k 3]

theorem compatible_spread (T : Fixed k) (h : Realized ι .zero (spread T)) :
    Compatible T := by
  obtain ⟨H,hH⟩ := h
  intro K _ _ _ f g
  let y := Polynomial.evalRingHom (0 : k)
  have hy : y.comp Polynomial.C = RingHom.id k := by ext; exact Polynomial.eval_C
  have hf : (f.comp y).comp Polynomial.C = f := by
    rw [RingHom.comp_assoc, hy, RingHom.comp_id]
  have h₁ := hH K (f.comp y) g
  have h₂ := hH k y (inclusion k⸨X⸩ (Extension f) g)
  rw [spread, hf] at h₁
  rw [spread, hy, degree_id, pow_one, order_inclusion, zpow_mul, zpow_natCast] at h₂
  rw [h₁, h₂]
  apply congrArg (_ * ·)
  exact trace_inclusion (E := Extension f) H.ρ (puncture y .zero)
    (puncture (f.comp y) .zero) (puncture_comp f y) (show W (Extension f) from g)

end

section
variable {k K : Type} [Field k] [Field K] [Finite K]
variable [Finite k] [CharP k 3] [CharP K 3]

omit [Finite k] [CharP k 3] in
theorem Sheaf.expand_rank (H : Sheaf ι k) {o : Source} {A : Family k}
    (h : H.expand o A) (y : k[X] →+* K) : Germ.rank (A K y) = H.n := by
  have he := h K y 1
  have ho : unitOrder K⸨X⸩ 1 = 0 := by
    apply WithTop.coe_eq_coe.mp
    rw [← ord_coe_eq_unitOrder,Units.val_one,ord_one,WithTop.coe_zero]
  have h1 : atGerm o y 1 = 1 := by
    unfold atGerm
    change Loop.transport _ (galoisLoop _ 1) = _
    rw [map_one,map_one]
  rw [Germ.tr_one,h1,map_one,map_one,ho,zpow_zero,Units.val_one,one_mul,
    Matrix.trace_one,Fintype.card_fin] at he
  exact_mod_cast he

namespace ClassicalInput
/-- Geometric generic stalk of R¹p! with kernel ψ(b/t), on the
specified trait of the target torus. Laumon §§1.2, 2.3. -/
axiom compact {k K : Type} [Field k] [Finite k] [CharP k 3] [Field K] [Finite K] [CharP K 3]
    (H : Sheaf ι k) (o : Source) (y : k[X] →+* K) :
  FDRep ℂ (W K⸨X⸩)

/-- Deligne–Laumon 1981, 2.1.1 and 2.1.2 and proper base change.
Here the base is A¹ × Gm, the compactification P¹ and the boundary
the two disjoint sections. The conductor is constructible, so it
suffices to test it at points with finite residue field. -/
axiom compact_lisse {k : Type} [Field k] [Finite k] [CharP k 3]
    (H : Sheaf ι k) (A B : Family k)
    (h₀ : H.expand .zero A) (hi : H.expand .infinity B)
    (d : ℕ) (h : ∀ (K : Type) [Field K] [Finite K] [CharP K 3] (y : k[X] →+* K)
      (s : Kˣ), conductor (A K y) (B K y) s = d) :
    ∃ J : Sheaf ι k,
      ∀ (K : Type) [Field K] [Finite K] [CharP K 3] (y : k[X] →+* K)
        (o : Source) (g : W K⸨X⸩),
        J.trace o y g = LinearMap.trace ℂ _ ((compact H o y).ρ g)

/-- Laumon 2.3.3.1(iii), 2.4.2.2–3 and 2.4.3(i),(iii), in the
Grothendieck group. Only the two rational punctures occur. -/
axiom stationary (H : Sheaf ι k) (y : k[X] →+* K) (A B : Germ K)
    (h₀ : ∀ g, Germ.tr A g = H.trace .zero y g)
    (hi : ∀ g, Germ.tr B g = H.trace .infinity y g) (g : W K⸨X⸩) :
    LinearMap.trace ℂ _ ((compact H .zero y).ρ g) = Germ.tr (stationaryGerm A B) g

/-- Laumon 2.3.1.3(ii). When every slope at infinity exceeds
one the dual origin is lisse. Its semisimplification is unramified. -/
axiom regular_origin (H : Sheaf ι k) (y : k[X] →+* K) (B : Germ K)
    (hi : ∀ g, Germ.tr B g = H.trace .infinity y g)
    (h : ∀ b ∈ B, b.rank < b.ram) :
    ∃ L : Germ K, Germ.ram L = 0 ∧
      ∀ g, LinearMap.trace ℂ _ ((compact H .infinity y).ρ g) = Germ.tr L g

/-- Direct image of a line along b = c X^r. Finite étale direct
image is lisse, and its restriction to each Laurent field is
induction from the corresponding finite extension. At infinity
the parameters on both curves are the reciprocal coordinates.
Stacks 03PK, 03QP, 0959, 03QT. -/
axiom finite_image (ι : ℂ ≃+* PadicAlgCl ℓ) {k : Type} [Field k] [Finite k] [CharP k 3]
    (r : ℕ) (hr : 0 < r) (hp : ¬3 ∣ r) (c : kˣ) (L : Line k)
    (f g : Fourier.Family k) (h₀ : L.realizes .zero f) (hi : L.realizes .infinity g) :
    ∃ H : Sheaf ι k, ∀ (K : Type) [Field K] [Finite K] [CharP K 3]
        (y : k[X] →+* K) (w : W K⸨X⸩),
      let b := Units.map (y.comp Polynomial.C).toMonoidHom c
      H.trace .zero y w = LinearMap.trace ℂ _ ((directImage r hr hp b (f K y)).ρ w) ∧
      H.trace .infinity y w = LinearMap.trace ℂ _ ((directImage r hr hp b⁻¹ (g K y)).ρ w)

end ClassicalInput
open ClassicalInput LaurentEmbedding.Extension

theorem compact_family (A B : Family k) (hAB : Both ι A B)
    (d : ℕ) (h : ∀ (K : Type) [Field K] [Finite K] [CharP K 3] (y : k[X] →+* K)
      (s : Kˣ), conductor (A K y) (B K y) s = d) :
    ∃ J : Sheaf ι k,
      J.expand .zero (fun K _ _ _ y => stationaryGerm (A K y) (B K y)) ∧
      ((∀ (K : Type) [Field K] [Finite K] [CharP K 3] (y : k[X] →+* K),
          ∀ b ∈ B K y, b.rank < b.ram) →
        ∃ C : Family k, J.expand .infinity C ∧
          ∀ (K : Type) [Field K] [Finite K] [CharP K 3] (y : k[X] →+* K), Germ.ram (C K y) = 0) := by
  obtain ⟨H,h₀,hi⟩ := hAB
  obtain ⟨J,hJ⟩ := compact_lisse H A B h₀ hi d h
  refine ⟨J,?_,?_⟩
  · intro K _ _ _ y g
    exact ((hJ K y .zero g).trans
      (stationary H y _ _ (h₀ K y) (hi K y) g)).symm
  intro hh
  have hC (K : Type) [Field K] [Finite K] [CharP K 3] (y : k[X] →+* K) :=
    regular_origin H y _ (hi K y) (hh K y)
  choose C hC₁ hC₂ using hC
  exact ⟨C,fun K _ _ _ y g => ((hJ K y .infinity g).trans (hC₂ K y g)).symm,hC₁⟩

variable (ι)

theorem source_family (D : Deformation k) :
    ∃ T : Fixed k, (∀ (K : Type) [Field K] [Finite K] [CharP K 3] (f : k →+* K),
       Germ.rank (T K f) = r D.m ∧ Germ.ram (T K f) = 0) ∧
      Both ι (spread T) (fun _ _ _ _ y => [sourcePiece D y]) := by
  obtain ⟨L,τ,hτ,h₀,hi⟩ := source_line D
  have aux (K : Type) [Field K] [Finite K] [CharP K 3] (f : k →+* K) :=
    tame_directImage (r D.m) (r_pos D.m D.hp) (r_prime_to_three D.m D.hp)
      (Units.map f.toMonoidHom D.c) (baseChange f τ) (baseChange_tame f τ hτ)
  choose T ht hw he using aux
  obtain ⟨H,hH⟩ := finite_image ι _ (r_pos _ D.hp) (r_prime_to_three _ D.hp) D.c L _ _ h₀ hi
  refine ⟨T,fun K _ _ _ f => ⟨ht K f,hw K f⟩,H,?_,?_⟩
  · intro K _ _ _ y g
    exact (he K _ g).trans (hH K y g).1.symm
  · intro K _ _ _ y g
    have h := (hH K y g).2
    rw [directImage_eq_input D.m D.hp D.hpos] at h
    dsimp only [Germ.tr,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    rw [add_zero]
    exact h.symm

variable (D : Deformation k) (y : k[X] →+* K)

theorem first_family :
    ∃ (T : Fixed k) (B : Family k),
      TameFixed T (r D.m) ∧ Compatible T ∧ Tame B ∧ Both ι (firstZero D T) B := by
  obtain ⟨T,hT,hAB⟩ := source_family ι D
  have ht : Compatible T := by
    obtain ⟨H,h₀,_⟩ := hAB
    exact compatible_spread T (ι := ι) ⟨H,h₀⟩
  obtain ⟨H,h₀,hi⟩ := compact_family _ _ hAB (r D.m + (r D.m + D.m)) (by
    intro K _ _ _ y s
    obtain ⟨ht,hw⟩ := hT K (y.comp Polynomial.C)
    exact first_conductor D y _ ht hw s)
  obtain ⟨C,hC,hc⟩ := hi (by
    intro K _ _ _ y b hb
    obtain rfl := List.mem_singleton.mp hb
    exact source_high D y)
  refine ⟨fixedFirst T,twistFamily C (fun K _ _ _ _ => qInv K),?_,ht.fromZero.gaussian,?_,
    H.tensor _,?_,H.expand_tensor _ hC (gaussian_line _)⟩
  · intro K _ _ _ f
    obtain ⟨ht,hw⟩ := hT K f
    obtain ⟨ht',hw'⟩ := Germ.zero_spec (T K f)
    rw [ht,hw,add_zero] at ht'
    rw [hw] at hw'
    rw [fixedFirst,Germ.rank_tensor,Germ.ram_tensor_tame _ hw',ht']
    simp only [qInv,(inverse_Q K).choose_spec.2,mul_zero,and_self]
  · intro K _ _ _ y
    rw [twistFamily,Germ.ram_tensor_tame _ (hc K y),qInv,(inverse_Q K).choose_spec.2,mul_zero]
  · intro K _ _ _ y g
    have he := H.expand_tensor _ h₀ (gaussian_line .zero) K y g
    rw [twistFamily,first_stationary] at he
    exact he

variable (ν : ContinuousQuasiChar k⸨X⸩)

variable (T : Fixed k) (ht : TameFixed T (r D.m))

theorem twisted_family :
    ∃ (T : Fixed k) (C : Family k), TameFixed T (r D.m) ∧ Compatible T ∧ Tame C ∧
      Both ι (secondInput D ν T) C := by
  obtain ⟨T,B,ht,hr,hb,H,h₀,hi⟩ := first_family ι D
  obtain ⟨N,τ,hτ,hz,hn⟩ := extension_line .zero ν
  change N.realizes .infinity (constantFamily τ) at hn
  refine ⟨T,twistFamily B (constantFamily τ),ht,hr,?_,H.tensor N,H.expand_tensor N h₀ hz,
    H.expand_tensor N hi hn⟩
  intro K _ _ _ y
  have hw : sw τ = 0 :=
    Nat.sub_eq_zero_of_le (((canonicalLocalQuasiCharData _ τ).trivialOnUnitFiltration_iff 1).mp hτ)
  rw [twistFamily,Germ.ram_tensor_tame _ (hb K y),constantFamily,baseChange_sw,hw,mul_zero]

include ht in
theorem second_conductor (C : Family k) (hc : Tame C)
    (hAC : Both ι (secondInput D ν T) C) (s : Kˣ) :
    conductor (secondInput D ν T K y) (C K y) s = secondRank D ν + (D.m + D.m) := by
  obtain ⟨H,h₀,hi⟩ := hAC
  obtain ⟨hr,hw⟩ := second_input_spec D ν y T ht
  have hrc := (H.expand_rank hi y).trans ((H.expand_rank h₀ y).symm.trans hr)
  rw [conductor,hr,hw,Germ.ram_tensor_tame _ (hc K y),kernel_sw,mul_one,hrc]
  rfl

theorem second_family :
    ∃ (T : Fixed k) (J : Sheaf ι k), TameFixed T (r D.m) ∧ Compatible T ∧
      Realized ι .zero (secondInput D ν T) ∧
      J.expand .zero (secondOutput D ν T) ∧ J.n = secondRank D ν := by
  obtain ⟨T,C,ht,hr,hc,hAC⟩ := twisted_family ι D ν
  obtain ⟨J,hJ,_⟩ := compact_family _ _ hAC (secondRank D ν + (D.m + D.m))
    (fun _ _ _ _ y => second_conductor ι D y ν T ht C hc hAC)
  have he : J.expand .zero (secondOutput D ν T) := by
    intro K _ _ _ y g
    have h := hJ K y g
    dsimp only at h
    rw [stationaryGerm,Germ.no_high _ (hc K y),List.nil_append] at h
    exact h
  obtain ⟨H,h₀,_⟩ := hAC
  have y := Deformation.origin k
  exact ⟨T,J,ht,hr,⟨H,h₀⟩,he,(J.expand_rank he y).symm.trans (second_output_spec D ν y T ht).1⟩

theorem remove_fixed (T : Fixed k) (ht : Compatible T) (H : Sheaf ι k)
    (P : ∀ (K : Type) [Field K] [Finite K] [CharP K 3], (k[X] →+* K) → Piece K)
    (h : H.expand .zero (fun K _ _ _ y => P K y :: spread T K y))
    (f : Fourier.Family k)
    (hf : ∀ (K : Type) [Field K] [Finite K] [CharP K 3] (y : k[X] →+* K) (g : W K⸨X⸩),
      Piece.det g (P K y) = f K y (recMap K⸨X⸩ g)) :
    ∃ L : DetLine ι k, L.realizes .zero f := by
  obtain ⟨M,hM⟩ := ht.line
  refine ⟨H.determinant.mul (DetLine.ofLine ι M).inv,?_⟩
  intro K _ _ _ y g
  rw [DetLine.mul_value,DetLine.inv_value,DetLine.ofLine_value,← H.expand_det h y g,
    Germ.det_cons,hM K y g,hf K y g,mul_inv_cancel_right]

theorem first_determinant :
    ∃ L : DetLine ι k, L.realizes .zero D.determinantFamily := by
  obtain ⟨T,_,_,ht,_,H,h,_⟩ := first_family ι D
  apply remove_fixed (ι := ι) T ht H (fun _ _ _ _ y => sigmaPiece D y) h
  intro K _ _ _ y g
  change determinantCharacter (D.fiber y).rep g = _
  rw [(D.fiber y).det_spec,lift_apply]
  rfl

theorem second_determinant :
    ∃ L : DetLine ι k, L.realizes .zero (secondCharacters D ν) := by
  obtain ⟨T,J,_,ht,_,h,_⟩ := second_family ι D ν
  apply remove_fixed (ι := ι) _ (ht.tensor ν).fromZero J
    (fun _ _ _ _ y => (twistedPiece D ν y).fromZero) h
  intro K _ _ _ y g
  exact Piece.fromZero_det _ _ _ rfl

theorem determinant_families :
    ∃ L M : DetLine ι k, L.realizes .zero D.determinantFamily ∧
      M.realizes .zero (secondCharacters D ν) ∧
      ∀ (K : Type) [Field K] [Finite K] [CharP K 3] (y : k[X] →+* K),
        (sigmaPiece D y).rank = 3 ∧ (sigmaPiece D y).ram = D.m ∧
        (twistedPiece D ν y).ram = D.S ν ∧
        (twistedPiece D ν y).fromZero.rank = 3 + D.S ν ∧
        sw (D.determinantFamily K y) ≤ D.m / 3 ∧
        QuasiCharTrivialOnUnitFiltration K⸨X⸩ (secondCharacters D ν K y) 1 := by
  obtain ⟨L,hL⟩ := first_determinant ι D
  obtain ⟨M,hM⟩ := second_determinant ι D ν
  refine ⟨L,M,hL,hM,?_⟩
  intro K _ _ _ y
  refine ⟨sigma_rank D y,sigma_ram D y,twisted_ram D ν y,(twisted_transform D ν y).1,
    ?_,secondLine_tame _ _⟩
  change sw (D.fiber y).det ≤ _
  have h := sigma_det_lt _ _ _ _ (D.sw_inducing y) _ (D.fiber y).det_spec
  omega

end

namespace CoefficientStalk

open GL3LLC.Fourier.Geometry.CoefficientStalk MinimalComplex
variable {k K : Type} [Field k] [Finite k] [CharP k 3] [Field K] [Finite K] [CharP K 3]

private abbrev StalkPoint (k : Type) [Field k] := GL3LLC.Fourier.Geometry.CoefficientStalk.Point k

variable {O R : Type} [CommRing O] [CommRing R] {n : ℕ}

private theorem mapMatrixScalar (r : O →+* R) (x : O) (M : Matrix (Fin n) (Fin n) O) :
    r.mapMatrix (x • M) = r x • r.mapMatrix M := by
  ext i j
  exact map_mul r x (M i j)

/-- A stable lattice in a chosen basis, over the ring of integers of
a finite coefficient extension containing the kernel values. The
constant Weil scalar in `H` is omitted on the geometric fiber. -/
structure Lattice (H : Sheaf ι k) where
  E : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ)
  fin : FiniteDimensional ℚ_[ℓ] E
  O : Subring ℂ
  integers : ∀ x : ℂ, x ∈ O ↔ ι x ∈ E ∧ ‖ι x‖ ≤ 1
  roots : ∀ z : ℂ, z ^ 3 = 1 → z ∈ O
  ρ : Loop (genericPoint (Torus k)) →* Matrix (Fin H.n) (Fin H.n) O
  basis : (Matrix (Fin H.n) (Fin H.n) ℂ)ˣ
  action : ∀ g, O.subtype.mapMatrix (ρ g) = basis.val * H.ρ g * basis.inv

/-- Stable lattice theorem for the étale fundamental group of the
geometrically connected scheme A¹ × Gm over a finite field.
Dan Dore, Weil Sheaves, Stanford Weil II seminar, Lecture 19,
Proposition 1.1.9, p. 3,
https://math.stanford.edu/~conrad/Weil2seminar/Notes/L19.pdf .
The continuous representation is defined over a finite extension
of ℚ_ℓ (`Sheaf.continuous`, `Sheaf.rational`). Take this extension
large enough to contain μ₃. An invariant lattice gives integral
matrices after one change of basis. -/
axiom stable_lattice {k : Type} [Field k] [Finite k] [CharP k 3]
    (H : Sheaf ι k) : Nonempty (Lattice H)

variable {H : Sheaf ι k} (A : Lattice H)

omit [Finite k] [CharP k 3] in
theorem Lattice.three : IsUnit (3 : A.O) := by
  have h : ¬ ℓ ∣ 3 := fun h => (Fact.out : ℓ ≠ 3)
    (((Nat.dvd_prime (by decide : Nat.Prime 3)).mp h).resolve_left (Fact.out : ℓ.Prime).ne_one)
  have hu : ‖(3 : PadicAlgCl ℓ)‖ = 1 := by
    have hh : ‖((3:ℕ) : ℚ_[ℓ])‖ = 1 := Padic.norm_natCast_eq_one_iff.mpr ((Fact.out : ℓ.Prime).coprime_iff_not_dvd.mpr h)
    rw [← PadicAlgCl.norm_extends ℓ] at hh
    simpa only [map_natCast,Nat.cast_ofNat,map_ofNat] using hh
  have hm : (3:ℂ)⁻¹ ∈ A.O := by
    rw [A.integers, map_inv₀, map_ofNat, norm_inv, hu, inv_one]
    exact ⟨A.E.inv_mem (by norm_num), le_rfl⟩
  exact isUnit_iff_exists_inv.mpr ⟨⟨_,hm⟩,Subtype.ext (by
    change A.O.subtype 3 * (3:ℂ)⁻¹ = 1
    rw [map_ofNat, mul_inv_cancel₀ (by norm_num)])⟩

/-- Integral action at infinity of the tensor with AS(s b). -/
def wildAction (y : k[X] →+* K) (s : K) :
    wildInertia K⸨X⸩ →* Matrix (Fin H.n) (Fin H.n) A.O where
  toFun g := (⟨_,A.roots _ (kernel_cube s (wildMap K⸨X⸩ g))⟩ : A.O) •
    A.ρ (atGerm .infinity y (wildMap K⸨X⸩ g))
  map_one' := by
    have he : atGerm .infinity y (wildMap K⸨X⸩ 1) = 1 := by
      rw [map_one,atGerm,Subgroup.coe_one,map_one,map_one]
    rw [he,map_one A.ρ]
    convert one_smul A.O (1 : Matrix (Fin H.n) (Fin H.n) A.O) using 2
    apply Subtype.ext
    simp
  map_mul' g h := by
    have he : atGerm .infinity y (wildMap K⸨X⸩ (g*h)) =
        atGerm .infinity y (wildMap K⸨X⸩ g) * atGerm .infinity y (wildMap K⸨X⸩ h) := by
      simp only [atGerm,map_mul,Subgroup.coe_mul]
    rw [he,map_mul A.ρ,smul_mul_assoc,mul_smul_comm,smul_smul]
    congr 1
    apply Subtype.ext
    simp

omit [Finite k] [CharP k 3] in
theorem wildAction_trace (y : k[X] →+* K) (s : K) (B : Family k)
    (hi : H.expand .infinity B) (g : wildInertia K⸨X⸩) :
    Germ.tr ((B K y).map (Piece.tensor (affineKernel s))) (wildMap K⸨X⸩ g) =
      (A.O.subtype.mapMatrix (wildAction A y s g)).trace := by
  have he : unitOrder K⸨X⸩ (recMap K⸨X⸩ (wildMap K⸨X⸩ g)) = 0 := by
    apply WithTop.coe_eq_coe.mp
    rw [← ord_coe_eq_unitOrder,WithTop.coe_zero]
    exact (mem_unitGroup_iff_ord_eq_zero _ _).mp
      (recMap_mem_unitGroup_of_mem_inertia _ _ g.val.property)
  rw [Germ.tr_tensor,hi,he,zpow_zero,Units.val_one,one_mul]
  simp only [wildAction,MonoidHom.coe_mk,OneHom.coe_mk,mapMatrixScalar,Matrix.trace_smul,
    A.action,Matrix.trace_mul_cycle _ _ A.basis.inv,Units.inv_val,one_mul]
  rfl

namespace CompactSupport

/-!
The coefficient theorem here is for the global projection along
Gm. Takeuchi, IMRN 2023, Prop. 3.4 (p. 14642) treats the local (0,∞) functor. All the geometric
inputs below apply to any lattice on A¹ × Gm, with the AS kernel
on Gm times the affine dual line. The projection compactifies by
P¹ with two disjoint boundary sections. The tensor is lisse finite
free, with 3 invertible since the coefficient ring receives A.O.

References are to the page numbering of the individual exposés
https://www.normalesup.org/~forgogozo/SGA4/17/17.pdf and
https://www.normalesup.org/~forgogozo/SGA4/18/18.pdf .
-/

/-- SGA 4 III XVII 5.1.9(iii), p. 56, 5.2.6 and 5.2.8, p. 63.
The geometric stalk of Rⁱp! is the compact cohomology of the
geometric Gm fiber with the reduction of the lattice tensored with
AS(s b). The same fiber computes the stalk after parameter pullback. -/
axiom Hc {k : Type} [Field k] [Finite k] [CharP k 3] {H : Sheaf ι k}
    (A : Lattice H) (x : StalkPoint k) {R : Type} [CommRing R] [Finite R]
    (r : A.O →+* R) (i : ℕ) : ModuleCat.{0} R

/-- SGA 4 III XVII 5.3.6, p. 66. With finite coefficients and
compactifiable projection of finite presentation, the direct image of
a constructible complex has constructible cohomology. Use its support
stratum through the specified point. -/
axiom support {k : Type} [Field k] [Finite k] [CharP k 3] {H : Sheaf ι k}
    (A : Lattice H) {R : Type} [CommRing R] [Finite R] (r : A.O →+* R)
    (i : ℕ) (x : StalkPoint k) (h : ¬ Subsingleton (Hc A x r i)) :
    ∃ Z : Set (StalkPoint k), IsLocallyClosed Z ∧ x ∈ Z ∧
      ∀ z ∈ Z, ¬ Subsingleton (Hc A z r i)

/-- SGA 4 III XVII 5.1.9 and 6.1.2–3, pp. 56, 97.
Sections of a lisse sheaf on the connected nonproper geometric Gm
with proper support are zero. -/
axiom sections {k : Type} [Field k] [Finite k] [CharP k 3] {H : Sheaf ι k}
    (A : Lattice H) (x : StalkPoint k) {R : Type} [Field R] [Finite R]
    (r : A.O →+* R) : Subsingleton (Hc A x r 0)

/-- SGA 4 III XVIII 3.2.5 and (3.2.6.2), pp. 77–78, in dimension
one, with a finite coefficient field of characteristic invertible on
the smooth compactifiable curve. Duality identifies top compact
cohomology with geometric coinvariants up to a Tate twist. Forget
Frobenius and restrict the resulting quotient to wild inertia at ∞.
Supply the character equation for AS(s b) in b⁻¹ coordinates and
check the given integral action against the tensor product. -/
axiom top {k K : Type} [Field k] [Finite k] [CharP k 3] [Field K] [Finite K] [CharP K 3]
    {H : Sheaf ι k} (A : Lattice H) (y : k[X] →+* K) (s : K)
    (χ : ContinuousQuasiChar K⸨X⸩)
    (hχ : IsCharacter (last 0 (HahnSeries.single (-1) s)) χ)
    (ρ : wildInertia K⸨X⸩ →* Matrix (Fin H.n) (Fin H.n) A.O)
    (hρ : ∀ g, A.O.subtype.mapMatrix (ρ g) =
      (χ (recMap K⸨X⸩ (wildMap K⸨X⸩ g)) : ℂ) •
        A.O.subtype.mapMatrix (A.ρ (atGerm .infinity y (wildMap K⸨X⸩ g))))
    {R : Type} [Field R] [Finite R] (r : A.O →+* R) :
    ∃ φ : (Fin H.n → R) →ₗ[R] Hc A (point y s) r 2, Function.Surjective φ ∧
      ∀ g x, φ ((r.mapMatrix (ρ g)).mulVec x) = φ x

/-- The cohomology identifications of a free representative before
and after *derived* scalar extension. No assertion of freeness,
vanishing or underived change for cohomology is included. -/
structure Presentation (x : StalkPoint k) {R : Type} [CommRing R] [Finite R] (r : A.O →+* R) where
  P : Window R
  stalk : P.cohom 1 ≃ₗ[R] Hc A x r 1
  derived : ∀ (S : Type) [CommRing S] [Finite S] [Algebra R S] (i : ℕ), i ≤ 2 →
    P.changed S i ≃ₗ[S] Hc A x ((algebraMap R S).comp r) i

/-- SGA 4 III XVII 5.2.8–10 and 5.3.6, pp. 63–64 and 66.
Use the projection formula with the finite R-algebra S in degree
zero. R is finite local and the lisse coefficient module is free.
The compactification has fibers of dimension one. Finiteness and
finite Tor dimension give a bounded finite free representative over
R, of which the five indicated terms suffice. For this last general
algebra fact see Stacks 15.66.17, 15.76.2 and 10.78.2,
https://stacks.math.columbia.edu/tag/064N ,
https://stacks.math.columbia.edu/tag/0656 ,
https://stacks.math.columbia.edu/tag/00NV . -/
axiom perfect {k : Type} [Field k] [Finite k] [CharP k 3] {H : Sheaf ι k}
    (A : Lattice H) (x : StalkPoint k) {R : Type} [CommRing R] [Finite R] [IsLocalRing R]
    (r : A.O →+* R) : Presentation A x r

end CompactSupport

open CompactSupport

/-- Closed point detection for the support, also on the principal
open where the second kernel has nonzero coefficient. -/
theorem detection {R : Type} [CommRing R] [Finite R] (r : A.O →+* R)
    (torus : Bool) (i : ℕ)
    (h : ∀ (K : Type) [Field K] [Finite K] [CharP K 3] (y : k[X] →+* K) (s : K),
      (torus = true → s ≠ 0) → Subsingleton (Hc A (point y s) r i))
    (x : StalkPoint k) (hx : Domain torus x) : Subsingleton (Hc A x r i) := by
  by_contra hn
  obtain ⟨Z,hZ,hxZ,hz⟩ := support A r i x hn
  have ho : IsOpen {z : StalkPoint k | Domain torus z} := by
    cases torus with
    | false => simp [Domain]
    | true =>
      simp only [Domain,forall_true_left]
      exact PrimeSpectrum.isOpen_basicOpen
  obtain ⟨z,⟨hzZ,hzd⟩,hzc⟩ := nonempty_inter_closedPoints
    (Z := Z ∩ {z : StalkPoint k | Domain torus z}) ⟨x,hxZ,hx⟩ (hZ.inter ho.isLocallyClosed)
  obtain ⟨K,_,_,_,y,s,rfl⟩ := closed_point z hzc
  exact hz _ hzZ (h K y s ((point_domain y s torus).mp hzd))

theorem top_zero {B : Family k} {torus : Bool} (hi : H.expand .infinity B)
    (hw : WildOn B torus) {R : Type} [Field R] [Finite R] (r : A.O →+* R)
    (x : StalkPoint k) (hx : Domain torus x) : Subsingleton (Hc A x r 2) := by
  refine detection A r torus 2 ?_ x hx
  intro K _ _ _ y s hs
  have hχ : IsCharacter (last 0 (HahnSeries.single (-1) s)) (affineKernel s) := by
    rw [affineKernel,← character_last 0]
    exact character_spec _
  obtain ⟨φ,hφ,hg⟩ := CompactSupport.top A y s (affineKernel s) hχ (wildAction A y s) (by
    intro g
    simp only [wildAction,MonoidHom.coe_mk,OneHom.coe_mk,mapMatrixScalar]
    rfl) r
  have he := (hw K y s hs).reduction A.O.subtype Subtype.val_injective A.three
    (wildAction A y s) (wildAction_trace A y s B hi) r φ hg
  refine ⟨fun u v => ?_⟩
  obtain ⟨a,rfl⟩ := hφ u
  obtain ⟨b,rfl⟩ := hφ v
  rw [he,LinearMap.zero_apply,LinearMap.zero_apply]

variable {R : Type} [CommRing R] [Finite R] [IsLocalRing R]

/-- The underived comparison is specified on representatives via the
SGA isomorphisms. The algebra S need not be local or flat. -/
def Change (x : StalkPoint k) (r : A.O →+* R) (S : Type) [CommRing S] [Finite S] [Algebra R S] :
    Prop :=
  let C := perfect A x r
  let P := C.P
  ∃ e : (S ⊗[R] (Hc A x r 1)) ≃ₗ[S] Hc A x ((algebraMap R S).comp r) 1,
    ∀ (a : S) (v : Fin (P.n 2) → R) (hv : P.d 2 v = 0),
      e (a ⊗ₜ[R] C.stalk (cycleClass (P.d 1) (P.d 2) v hv)) =
        C.derived S 1 (by decide) (cycleClass ((P.d 1).baseChange S) ((P.d 2).baseChange S)
          (a ⊗ₜ[R] v) (by rw [LinearMap.baseChange_tmul,hv,TensorProduct.tmul_zero]))

def FreeAndChange (x : StalkPoint k) (r : A.O →+* R) : Prop :=
  Module.Finite R (Hc A x r 1) ∧ Module.Free R (Hc A x r 1) ∧
    ∀ (S : Type) [CommRing S] [Finite S] [Algebra R S], Change A x r S

theorem free_and_change {B : Family k} {torus : Bool} (hi : H.expand .infinity B)
    (hw : WildOn B torus) (x : StalkPoint k) (hx : Domain torus x) (r : A.O →+* R) :
    FreeAndChange A x r := by
  let F := IsLocalRing.ResidueField R
  letI : Finite F := Finite.of_surjective (IsLocalRing.residue R) IsLocalRing.residue_surjective
  let t := (algebraMap R F).comp r
  let C := perfect A x r
  let P := C.P
  have h₀ : Subsingleton (P.changed F 0) := by
    haveI := sections A x t
    exact (C.derived F 0 (by decide)).injective.subsingleton
  have h₂ : Subsingleton (P.changed F 2) := by
    haveI := top_zero A hi hw t x hx
    exact (C.derived F 2 (by decide)).injective.subsingleton
  have e₀ := P.exact 0 h₀
  have e₂ := P.exact 2 h₂
  obtain ⟨hf,hp⟩ := MinimalComplex.finite_free (P.d 0) (P.d 1) (P.d 2) (P.d 3)
    (P.dd 0) (P.dd 1) (P.dd 2) e₀ e₂
  refine ⟨Module.Finite.of_surjective C.stalk.toLinearMap C.stalk.surjective,
    Module.Free.of_equiv C.stalk,?_⟩
  intro S _ _ _
  obtain ⟨e,he⟩ := MinimalComplex.base_change (P.d 0) (P.d 1) (P.d 2) (P.d 3)
    (P.dd 0) (P.dd 1) (P.dd 2) e₀ e₂ S
  refine ⟨(LinearEquiv.baseChange R S _ _ C.stalk.symm).trans
    (e.trans (C.derived S 1 (by decide))),?_⟩
  intro a v hv
  simp only [LinearEquiv.trans_apply,LinearEquiv.baseChange_tmul]
  change (C.derived S 1 (by decide)) (e (a ⊗ₜ[R]
    C.stalk.symm (C.stalk (cycleClass (P.d 1) (P.d 2) v hv)))) = _
  rw [LinearEquiv.symm_apply_apply,he]

/-- SGA 4 III XVII, Corollary 5.2.8.1, p. 63. The geometric fibers of
the compactifiable projection are curves and the coefficients are
torsion. The bound is uniform in the character and parameter. -/
axiom CompactSupport.above_curve {k : Type} [Field k] [Finite k] [CharP k 3] {H : Sheaf ι k}
    (A : Lattice H) (x : StalkPoint k) {S : Type} [CommRing S] [Finite S] (s : A.O →+* S)
    (i : ℕ) (hi : 2 < i) : Subsingleton (Hc A x s i)

/-- Concentration persists after any finite change of coefficients,
including a nonflat one. -/
theorem concentrated {B : Family k} {torus : Bool} (hi : H.expand .infinity B)
    (hw : WildOn B torus) (x : StalkPoint k) (hx : Domain torus x) (r : A.O →+* R)
    (S : Type) [CommRing S] [Finite S] [Algebra R S] (i : ℕ) (hne : i ≠ 1) :
    Subsingleton (Hc A x ((algebraMap R S).comp r) i) := by
  by_cases h : 2 < i
  · exact CompactSupport.above_curve A x _ i h
  have hle : i ≤ 2 := le_of_not_gt h
  let F := IsLocalRing.ResidueField R
  letI : Finite F := Finite.of_surjective (IsLocalRing.residue R) IsLocalRing.residue_surjective
  let t := (algebraMap R F).comp r
  haveI hz : Subsingleton (Hc A x t i) := by
    rcases (show i = 0 ∨ i = 2 by omega) with rfl|rfl
    · exact CompactSupport.sections A x t
    · exact top_zero A hi hw t x hx
  let C := perfect A x r
  let P := C.P
  have hr : Subsingleton (P.changed F i) := (C.derived F i hle).injective.subsingleton
  haveI : Subsingleton (P.changed S i) :=
    vanishing (P.d i) (P.d (i+1)) (P.dd i) (P.exact i hr) S
  exact (C.derived S i hle).symm.injective.subsingleton

/-- On an arbitrary affine parameter chart, compact base change
(SGA 4 III XVII 5.2.6 and 5.2.8) computes the pulled-back stalk on
the geometric fiber over the image prime. The coordinate X is the
dual parameter. The second family requires its image to be a unit
at the specified prime. -/
def Relative (H : Sheaf ι k) (torus : Bool) : Prop :=
  Nonempty (Lattice H) ∧
  ∀ (A : Lattice H) (B : Type) [CommRing B] (u : Polynomial k[X] →+* B)
    (x : PrimeSpectrum B), (torus = true → u Polynomial.X ∉ x.asIdeal) →
    ∀ (R : Type) [CommRing R] [Finite R] [IsLocalRing R] (r : A.O →+* R),
      FreeAndChange A (PrimeSpectrum.comap u x) r ∧
      ∀ (S : Type) [CommRing S] [Finite S] [Algebra R S] (i : ℕ), i ≠ 1 →
        Subsingleton (Hc A (PrimeSpectrum.comap u x) ((algebraMap R S).comp r) i)

theorem relative {B : Family k} {torus : Bool} (hi : H.expand .infinity B)
    (hw : WildOn B torus) : Relative H torus := by
  refine ⟨stable_lattice H,?_⟩
  intro A C _ u x hx R _ _ _ r
  have hd : Domain torus (PrimeSpectrum.comap u x) := hx
  exact ⟨free_and_change A hi hw _ hd r, fun S _ _ _ => concentrated A hi hw _ hd r S⟩

variable (ι)
variable (D : Deformation k) (ν : ContinuousQuasiChar k⸨X⸩)

theorem first_relative :
    ∃ T : Fixed k, TameFixed T (r D.m) ∧
      ∃ H : Sheaf ι k, H.expand .zero (spread T) ∧
        H.expand .infinity (fun _ _ _ _ y => [sourcePiece D y]) ∧ Relative H false := by
  obtain ⟨T,ht,H,hz,hi⟩ := source_family ι D
  exact ⟨T,ht,H,hz,hi,relative hi (fun _ _ _ _ y s _ => first_wild D y s)⟩

theorem second_relative :
    ∃ (T : Fixed k) (C : Family k), TameFixed T (r D.m) ∧ Compatible T ∧ Tame C ∧
      ∃ H : Sheaf ι k, H.expand .zero (secondInput D ν T) ∧
        H.expand .infinity C ∧ Relative H true := by
  obtain ⟨T,C,ht,hr,hc,H,hz,hi⟩ := twisted_family ι D ν
  exact ⟨T,C,ht,hr,hc,H,hz,hi,relative hi
    (fun _ _ _ _ y s hs => second_wild C hc y (Units.mk0 s (hs rfl)))⟩

end CoefficientStalk

open CoefficientStalk in
/-- Proposition 11.5 with its two integral change-of-coefficient assertions.
The two relative conclusions are on the full affine parameter line for the
first compact transform and on the punctured line for the second. -/
theorem proposition_11_5 {k : Type} [Field k] [Finite k] [CharP k 3]
    (ι : ℂ ≃+* PadicAlgCl ℓ) (D : Deformation k) (ν : ContinuousQuasiChar k⸨X⸩) :
    (∃ L M : DetLine ι k, L.realizes .zero D.determinantFamily ∧
      M.realizes .zero (secondCharacters D ν)) ∧
    (∀ (K : Type) [Field K] [Finite K] [CharP K 3] (y : k[X] →+* K),
        LocalWeil.Irreducible K⸨X⸩ (D.fiber y).rep ∧
        (sigmaPiece D y).rank = 3 ∧ (sigmaPiece D y).ram = D.m ∧
        (twistedPiece D ν y).ram = D.S ν ∧
        (twistedPiece D ν y).fromZero.rank = 3 + D.S ν ∧
        sw (D.determinantFamily K y) ≤ D.m / 3 ∧
        QuasiCharTrivialOnUnitFiltration K⸨X⸩ (secondCharacters D ν K y) 1) ∧
    (∃ T : Fixed k, TameFixed T (r D.m) ∧
      ∃ H : Sheaf ι k, H.expand .zero (spread T) ∧
        H.expand .infinity (fun _ _ _ _ y => [sourcePiece D y]) ∧ Relative H false) ∧
    (∃ (T : Fixed k) (C : Family k), TameFixed T (r D.m) ∧ Compatible T ∧ Tame C ∧
      ∃ H : Sheaf ι k, H.expand .zero (secondInput D ν T) ∧
        H.expand .infinity C ∧ Relative H true) := by
  obtain ⟨L,M,hL,hM,h⟩ := determinant_families ι D ν
  exact ⟨⟨L,M,hL,hM⟩, fun K _ _ _ y => ⟨(D.fiber y).irr,h K y⟩,
    first_relative ι D, second_relative ι D ν⟩

end
end GL3LLC.Fourier.Geometry.Adic

open Lean in
run_cmd do
  let n := ``GL3LLC.Fourier.Geometry.Adic.proposition_11_5
  for a in ← collectAxioms n do
    if a == ``sorryAx || a == ``GL3LLC.Fourier.Geometry.Classical.coeff ||
       a == ``GL3LLC.Fourier.Laumon.cycles_det then
      throwError "Unexpected input in Proposition 11.5: {a}"
