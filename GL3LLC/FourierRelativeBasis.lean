import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerBasis
import Mathlib.RingTheory.Localization.Module
import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.RingTheory.RingHom.Etale

/-! Successive division and the finite étale maps used in character evaluation. -/

open scoped PowerSeries

namespace GL3LLC.Fourier.RelativeBasis

open PowerSeries

noncomputable section

variable {R : Type*} [CommRing R] (N : ℕ) (hN : 0 < N) (u : R⟦X⟧) (hu : IsUnit u)

/-- The powers of the source coordinate with coefficients in the new parameter. -/
def expansion (a : Fin N → R⟦X⟧) : R⟦X⟧ :=
  ∑ i, X ^ i.val * subst (X ^ N * u) (a i)

include hN in
theorem hasSubst : HasSubst (X ^ N * u) :=
  (HasSubst.X_pow hN.ne').mul_left

include hN in
/-- A principal unit in the new parameter pulls back to depth at least N. -/
theorem principal_depth (p : R⟦X⟧) (hp : constantCoeff p = 1) :
    X ^ N ∣ (subst (X ^ N * u) p : R⟦X⟧) - 1 := by
  have hs := hasSubst N hN u
  conv_rhs => rw [eq_X_mul_shift_add_const p, hp, map_one, subst_add hs, subst_mul hs,
    subst_X hs, ← coe_substAlgHom hs, map_one, add_sub_cancel_right]
  exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _

private def block (a : Fin N → R) : R⟦X⟧ :=
  ∑ i, C (a i) * X ^ i.val

private theorem coeff_block (a : Fin N → R) (i : Fin N) :
    coeff i.val (block N a) = a i := by
  rw [block, map_sum, Finset.sum_eq_single i, coeff_C_mul_X_pow, if_pos rfl]
  · intro j _ hj
    rw [coeff_C_mul_X_pow, if_neg (fun h => hj (Fin.ext h.symm))]
  · simp

private theorem coeff_block_high (a : Fin N → R) (j : ℕ) (hj : N ≤ j) :
    coeff j (block N a) = 0 := by
  rw [block, map_sum]
  exact Finset.sum_eq_zero fun i _ => by rw [coeff_C_mul_X_pow, if_neg (by omega)]

private def divide (p : R⟦X⟧) : R⟦X⟧ :=
  (↑(hu.unit⁻¹) : R⟦X⟧) * mk (fun j => coeff (j + N) p)

private theorem divide_spec (p : R⟦X⟧) :
    p = X ^ N * u * divide N u hu p + block N (fun i => coeff i.val p) := by
  rw [divide, mul_assoc, ← mul_assoc u, hu.mul_val_inv, one_mul]
  ext j
  rw [map_add]
  by_cases hj : N ≤ j
  · rw [coeff_block_high N _ j hj, add_zero, coeff_X_pow_mul', if_pos hj, coeff_mk,
      Nat.sub_add_cancel hj]
  rw [coeff_X_pow_mul', if_neg hj, zero_add]
  exact (coeff_block N (fun i => coeff i.val p) ⟨j, by omega⟩).symm

private def shift (p : R⟦X⟧) : R⟦X⟧ :=
  mk (fun j => coeff (j + 1) p)

include hN in
private theorem expansion_step (a : Fin N → R⟦X⟧) :
    expansion N u a = X ^ N * u * expansion N u (fun i => shift (a i)) +
      block N (fun i => constantCoeff (a i)) := by
  have hs := hasSubst N hN u
  rw [expansion, expansion, block, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  conv_lhs => rw [eq_X_mul_shift_add_const (a i), subst_add hs, subst_mul hs,
    subst_X hs, subst_C]
  change X ^ i.val * (X ^ N * u * subst (X ^ N * u) (shift (a i)) +
    C (constantCoeff (a i))) = _
  rw [mul_add, mul_left_comm (X ^ i.val), mul_comm _ (C _)]

include hN in
private theorem coeff_expansion (a : Fin N → R⟦X⟧) (i : Fin N) :
    coeff i.val (expansion N u a) = constantCoeff (a i) := by
  rw [expansion_step N hN, mul_assoc, map_add, coeff_X_pow_mul', if_neg (by omega),
    zero_add, coeff_block]

include hN in
private theorem divide_expansion (a : Fin N → R⟦X⟧) :
    divide N u hu (expansion N u a) = expansion N u (fun i => shift (a i)) := by
  have he := (divide_spec N u hu (expansion N u a)).symm.trans (expansion_step N hN u a)
  simp only [coeff_expansion N hN u, add_left_inj, mul_assoc, X_pow_mul_inj] at he
  exact hu.mul_left_cancel he

/-- Coefficients obtained by successive division by the new parameter. -/
def coordinates (p : R⟦X⟧) (i : Fin N) : R⟦X⟧ :=
  mk (fun j => coeff i.val ((divide N u hu)^[j] p))

private theorem shift_coordinates (p : R⟦X⟧) (i : Fin N) :
    shift (coordinates N u hu p i) = coordinates N u hu (divide N u hu p) i := by
  ext j
  simp only [shift, coordinates, coeff_mk, Function.iterate_succ_apply]

include hN in
theorem coordinates_expansion (a : Fin N → R⟦X⟧) :
    coordinates N u hu (expansion N u a) = a := by
  funext i
  ext j
  induction j generalizing a with
  | zero =>
    rw [coordinates, coeff_mk, Function.iterate_zero_apply, coeff_expansion N hN,
      coeff_zero_eq_constantCoeff_apply]
  | succ j ih =>
    have he := ih (fun i => shift (a i))
    rw [← divide_expansion N hN u hu, ← shift_coordinates] at he
    simpa only [shift, coeff_mk] using he

include hN in
private theorem remainder_step (p : R⟦X⟧) :
    p - expansion N u (coordinates N u hu p) =
      X ^ N * u * (divide N u hu p -
        expansion N u (coordinates N u hu (divide N u hu p))) := by
  rw [expansion_step N hN, mul_sub]
  have hc (i : Fin N) : constantCoeff (coordinates N u hu p i) = coeff i.val p := by
    rw [← coeff_zero_eq_constantCoeff_apply, coordinates, coeff_mk, Function.iterate_zero_apply]
  simp only [shift_coordinates, hc]
  conv_lhs => lhs; rw [divide_spec N u hu p]
  rw [add_sub_add_right_eq_sub]

include hN in
theorem expansion_coordinates (p : R⟦X⟧) :
    expansion N u (coordinates N u hu p) = p := by
  have hd (d : ℕ) (q : R⟦X⟧) : X ^ d ∣ q - expansion N u (coordinates N u hu q) := by
    induction d generalizing q with
    | zero => simp
    | succ d ih =>
      rw [remainder_step N hN, pow_succ']
      exact mul_dvd_mul (dvd_mul_of_dvd_left (dvd_pow_self X hN.ne') _)
        (ih (divide N u hu q))
  apply Eq.symm
  apply sub_eq_zero.mp
  exact (forall_coeff_eq_zero _).mp fun i =>
    X_pow_dvd_iff.mp (hd (i + 1) p) i (Nat.lt_succ_self _)

include hN hu in
/-- The map taking the coefficients of the powers of X to their expansion
is bijective, without any reducedness or characteristic assumptions. -/
theorem expansion_bijective :
    Function.Bijective (fun a : Fin N → R⟦X⟧ =>
      ∑ i, X ^ i.val * subst (X ^ N * u) (a i)) :=
  ⟨Function.LeftInverse.injective (coordinates_expansion N hN u hu),
    Function.RightInverse.surjective (expansion_coordinates N hN u hu)⟩

include hN hu in
theorem derivative_eq_mul_unit (hNu : IsUnit (N : R)) :
    ∃ v : R⟦X⟧, IsUnit v ∧ derivative R (X ^ N * u) = X ^ (N - 1) * v := by
  refine ⟨(N : R⟦X⟧) * u + X * derivative R u, ?_, ?_⟩
  · rw [isUnit_iff_constantCoeff, map_add, map_mul, map_mul, constantCoeff_X, zero_mul,
      add_zero, map_natCast]
    exact hNu.mul (isUnit_iff_constantCoeff.mp hu)
  rw [Derivation.leibniz, Derivation.leibniz_pow, derivative_X, smul_eq_mul, smul_eq_mul,
    smul_eq_mul, mul_one, nsmul_eq_mul, mul_add, ← mul_assoc _ X, ← pow_succ,
    Nat.sub_add_cancel hN]
  ring

/-- The target of substitution, distinguished from the coefficient ring
of the finite algebra to specify its algebra structure. -/
def Branch {R : Type*} [CommRing R] (N : ℕ) (_ : 0 < N) (_ : R⟦X⟧) := R⟦X⟧

instance : CommRing (Branch N hN u) := inferInstanceAs (CommRing R⟦X⟧)

def identify : R⟦X⟧ ≃+* Branch N hN u := RingEquiv.refl _

instance : Algebra R⟦X⟧ (Branch N hN u) :=
  ((identify N hN u).toRingHom.comp
    (substAlgHom (R := R) (hasSubst N hN u)).toRingHom).toAlgebra

theorem structure_map (p : R⟦X⟧) :
    algebraMap R⟦X⟧ (Branch N hN u) p = identify N hN u (subst (X ^ N * u) p) := by
  rw [← coe_substAlgHom (hasSubst N hN u)]
  rfl

theorem structure_X :
    algebraMap R⟦X⟧ (Branch N hN u) X =
      identify N hN u X ^ N * identify N hN u u := by
  rw [structure_map, subst_X (hasSubst N hN u), map_mul, map_pow]

def expansionEquiv : (Fin N → R⟦X⟧) ≃ₗ[R⟦X⟧] Branch N hN u where
  toFun a := identify N hN u (expansion N u a)
  invFun p := coordinates N u hu ((identify N hN u).symm p)
  left_inv a := by simp only [RingEquiv.symm_apply_apply, coordinates_expansion N hN]
  right_inv p := by simp only [expansion_coordinates N hN, RingEquiv.apply_symm_apply]
  map_add' a b := by
    simp only [expansion, Pi.add_apply, subst_add (hasSubst N hN u), mul_add,
      Finset.sum_add_distrib, map_add]
  map_smul' c a := by
    conv_rhs => rw [RingHom.id_apply, Algebra.smul_def, structure_map, ← map_mul]
    apply congrArg (identify N hN u)
    rw [expansion, expansion, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Pi.smul_apply, smul_eq_mul, subst_mul (hasSubst N hN u), mul_left_comm]

/-- The finite free algebra with generator the source parameter. -/
def powerBasis : PowerBasis R⟦X⟧ (Branch N hN u) where
  gen := identify N hN u X
  dim := N
  basis := Module.Basis.ofEquivFun (expansionEquiv N hN u hu).symm
  basis_eq_pow i := by
    rw [Module.Basis.coe_ofEquivFun, LinearEquiv.symm_symm]
    change identify N hN u (expansion N u (Pi.single i 1)) = _
    rw [expansion, Finset.sum_eq_single i, Pi.single_eq_same, ← coe_substAlgHom (hasSubst N hN u),
      map_one, mul_one, map_pow]
    · intro j _ hj
      rw [Pi.single_eq_of_ne hj, ← coe_substAlgHom (hasSubst N hN u), map_zero, mul_zero]
    · simp

section EtaleCriterion

variable {A S : Type*} [CommRing A] [CommRing S] [Algebra A S]

private theorem etale_of_derivative_unit (p : PowerBasis A S)
    (hd : IsUnit (Polynomial.aeval p.gen p.minpolyGen.derivative)) : Algebra.Etale A S := by
  let P : StandardEtalePair A :=
    ⟨p.minpolyGen, p.minpolyGen_monic, p.minpolyGen.derivative, 1, 0, 1, by simp⟩
  have hp : P.HasMap p.gen := ⟨p.aeval_minpolyGen, hd⟩
  have hq : Polynomial.aeval P.X (minpoly A p.gen) = 0 := by
    rw [← p.minpolyGen_eq]
    exact P.hasMap_X.1
  let e : P.Ring ≃ₐ[A] S := AlgEquiv.ofAlgHom (P.lift p.gen hp) (p.lift P.X hq)
    (p.algHom_ext (by rw [AlgHom.comp_apply, PowerBasis.lift_gen, StandardEtalePair.lift_X]; rfl))
    (P.hom_ext (by rw [AlgHom.comp_apply, StandardEtalePair.lift_X, PowerBasis.lift_gen]; rfl))
  exact Algebra.Etale.of_equiv e

private theorem relation (p : PowerBasis A S) (z : A) (v : S)
    (he : p.gen ^ p.dim = z • v) :
    ∃ q, p.minpolyGen = Polynomial.X ^ p.dim - Polynomial.C z * q := by
  refine ⟨∑ i : Fin p.dim, Polynomial.C (p.basis.repr v i) * Polynomial.X ^ i.val, ?_⟩
  rw [PowerBasis.minpolyGen, he, map_smul, Finset.mul_sum]
  simp only [Finsupp.smul_apply, smul_eq_mul, map_mul, mul_assoc]

private theorem derivative_relation (p : PowerBasis A S) (z : A) (v : S)
    (he : p.gen ^ p.dim = z • v) :
    ∃ w : S, Polynomial.aeval p.gen p.minpolyGen.derivative =
      (p.dim : S) * p.gen ^ (p.dim - 1) - algebraMap A S z * w := by
  obtain ⟨q, hq⟩ := relation p z v he
  refine ⟨Polynomial.aeval p.gen q.derivative, ?_⟩
  rw [hq, Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_C_mul,
    map_sub, map_mul, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
    Polynomial.aeval_C, map_natCast]

end EtaleCriterion

include hu in
/-- The derivative of the monic equation for the source parameter is
its (N−1)st power times a unit. This computation only uses the finite basis. -/
theorem derivative_relation_eq_mul_unit (hNu : IsUnit (N : R)) :
    ∃ w : Branch N hN u, IsUnit w ∧
      Polynomial.aeval (identify N hN u X) (powerBasis N hN u hu).minpolyGen.derivative =
        identify N hN u X ^ (N - 1) * w := by
  let p := powerBasis N hN u hu
  let e := identify N hN u
  have he : p.gen ^ p.dim = (X : R⟦X⟧) • e (↑(hu.unit⁻¹) : R⟦X⟧) := by
    rw [Algebra.smul_def, structure_X]
    change e X ^ N = e X ^ N * e u * e _
    rw [mul_assoc, ← map_mul, hu.mul_val_inv, map_one, mul_one]
  obtain ⟨w, hw⟩ := derivative_relation p X _ he
  change Polynomial.aeval (e X) p.minpolyGen.derivative =
    (N : Branch N hN u) * e X ^ (N - 1) - algebraMap R⟦X⟧ (Branch N hN u) X * w at hw
  refine ⟨e ((N : R⟦X⟧) - X * u * e.symm w), IsUnit.map e ?_, ?_⟩
  · rw [isUnit_iff_constantCoeff, map_sub, map_natCast, map_mul, map_mul, constantCoeff_X,
      zero_mul, zero_mul, sub_zero]
    exact hNu
  rw [hw, structure_X, map_sub, map_natCast, map_mul e, map_mul e, RingEquiv.apply_symm_apply]
  change (N : Branch N hN u) * e X ^ (N - 1) - e X ^ N * e u * w =
    e X ^ (N - 1) * ((N : Branch N hN u) - e X * e u * w)
  rw [mul_sub, mul_comm _ (e X ^ (N - 1)), ← mul_assoc, ← mul_assoc, ← pow_succ,
    Nat.sub_add_cancel hN]

section Localization

variable {A S : Type*} [CommRing A] [CommRing S] [Algebra A S]
  (A' S' : Type*) [CommRing A'] [CommRing S'] [Algebra A A'] [Algebra S S']
  [Algebra A S'] [Algebra A' S'] [IsScalarTower A S S'] [IsScalarTower A A' S']
  (M : Submonoid A) [IsLocalization M A'] [IsLocalization (Algebra.algebraMapSubmonoid S M) S']

private def localizedBasis (p : PowerBasis A S) : PowerBasis A' S' where
  gen := algebraMap S S' p.gen
  dim := p.dim
  basis := p.basis.localizationLocalization A' M S'
  basis_eq_pow i := by rw [Module.Basis.localizationLocalization_apply, p.basis_eq_pow, map_pow]

private theorem localized_relation (p : PowerBasis A S) :
    (localizedBasis A' S' M p).minpolyGen = p.minpolyGen.map (algebraMap A A') := by
  simp only [PowerBasis.minpolyGen, localizedBasis, Polynomial.map_sub, Polynomial.map_sum,
    Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
  simp only [← map_pow (algebraMap S S')]
  apply congrArg (_ - ·)
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (fun t => Polynomial.C t * Polynomial.X ^ i.val)
    (Module.Basis.localizationLocalization_repr_algebraMap A' M S' p.basis (p.gen ^ p.dim) i)

include M in
private theorem localized_etale (p : PowerBasis A S)
    (hd : IsUnit (algebraMap S S' (Polynomial.aeval p.gen p.minpolyGen.derivative))) :
    Module.Finite A' S' ∧ Algebra.Etale A' S' := by
  let q := localizedBasis A' S' M p
  refine ⟨Module.Finite.of_basis q.basis, etale_of_derivative_unit q ?_⟩
  have hq : q.gen = algebraMap S S' p.gen := rfl
  have hr : q.minpolyGen = p.minpolyGen.map (algebraMap A A') := localized_relation A' S' M p
  rw [hq, hr, Polynomial.derivative_map, Polynomial.aeval_map_algebraMap]
  change IsUnit (Polynomial.aeval ((IsScalarTower.toAlgHom A S S') p.gen)
    p.minpolyGen.derivative)
  rw [Polynomial.aeval_algHom_apply]
  exact hd

end Localization

include hu in
/-- Inverting the source parameter also localizes at the target parameter. -/
theorem away_parameter (S' : Type*) [CommRing S'] [Algebra (Branch N hN u) S']
    [IsLocalization.Away (identify N hN u X) S'] :
    IsLocalization (Algebra.algebraMapSubmonoid (Branch N hN u)
      (Submonoid.powers (X : R⟦X⟧))) S' := by
  rw [Algebra.algebraMapSubmonoid_powers, structure_X]
  let v := identify N hN u X
  have hv := IsLocalization.Away.algebraMap_isUnit (S := S') (identify N hN u X)
  haveI : IsLocalization.Away (v ^ N) S' := by
    rw [show v ^ N = v ^ (N - 1) * v by rw [← pow_succ, Nat.sub_add_cancel hN]]
    apply IsLocalization.Away.mul_of_isUnit'
    rw [map_pow]
    exact hv.pow _
  exact IsLocalization.Away.mul_of_isUnit _ _
    ((hu.map (identify N hN u)).map (algebraMap (Branch N hN u) S'))

include hu in
/-- The algebra on the punctured formal neighborhoods is finite étale. -/
theorem finite_etale (hNu : IsUnit (N : R)) (A' S' : Type*) [CommRing A'] [CommRing S']
    [Algebra R⟦X⟧ A'] [Algebra (Branch N hN u) S'] [Algebra R⟦X⟧ S'] [Algebra A' S']
    [IsScalarTower R⟦X⟧ (Branch N hN u) S'] [IsScalarTower R⟦X⟧ A' S']
    [IsLocalization.Away (X : R⟦X⟧) A'] [IsLocalization.Away (identify N hN u X) S'] :
    Module.Finite A' S' ∧ Algebra.Etale A' S' := by
  haveI := away_parameter N hN u hu S'
  apply localized_etale A' S' (Submonoid.powers X) (powerBasis N hN u hu)
  obtain ⟨w, hw, he⟩ := derivative_relation_eq_mul_unit N hN u hu hNu
  change IsUnit (algebraMap (Branch N hN u) S' (Polynomial.aeval (identify N hN u X)
    (powerBasis N hN u hu).minpolyGen.derivative))
  rw [he, map_mul, map_pow]
  exact ((IsLocalization.Away.algebraMap_isUnit (identify N hN u X)).pow _).mul
    (hw.map _)

include hu in
/-- The actual localized substitution homomorphism is finite étale when
N is invertible in the coefficient ring. -/
theorem exists_finite_etale (hNu : IsUnit (N : R)) :
    ∃ φ : Localization.Away (X : R⟦X⟧) →+* Localization.Away (identify N hN u X),
      (∀ p : R⟦X⟧, φ (algebraMap _ _ p) =
        algebraMap _ _ (identify N hN u (subst (X ^ N * u) p))) ∧
        φ.Finite ∧ φ.Etale := by
  let A' := Localization.Away (X : R⟦X⟧)
  let S' := Localization.Away (identify N hN u X)
  haveI := away_parameter N hN u hu S'
  letI : Algebra A' S' := localizationAlgebra (Submonoid.powers (X : R⟦X⟧)) (Branch N hN u)
  haveI : IsScalarTower R⟦X⟧ A' S' := isScalarTower_localizationAlgebra
    (Rₘ := A') (Sₘ := S') (Submonoid.powers (X : R⟦X⟧)) (Branch N hN u)
  obtain ⟨hf, he⟩ := finite_etale N hN u hu hNu A' S'
  refine ⟨algebraMap A' S', ?_, RingHom.finite_algebraMap.mpr hf, RingHom.etale_algebraMap.mpr he⟩
  intro p
  rw [← IsScalarTower.algebraMap_apply R⟦X⟧ A' S', IsScalarTower.algebraMap_apply R⟦X⟧
    (Branch N hN u) S', structure_map]

end

end GL3LLC.Fourier.RelativeBasis
