import Mathlib.RingTheory.Spectrum.Prime.Jacobson
import GL3LLC.FourierWildFibers
import GL3LLC.FourierGermDeterminant
import GL3LLC.FourierMinimalComplex
import GL3LLC.WittGhost

/-!
# Finite coefficients at the stalks of the two compact transforms

For a wild germ, average on the finite wild image of each constituent,
then convolve the averages. Its trace against every wild element is
zero. Thus one minus the average has determinant one on *any* lattice
with this character. It stays surjective on reduction, excluding every
trivial quotient even when the lattice is not a sum of lattices on
the irreducible pieces.
-/

open LanglandsFirstMainLemma
open scoped LaurentSeries Polynomial GL3LLC.CloseFields GL3LLC.Fourier TensorProduct
namespace GL3LLC.Fourier.Geometry
open AffineEtale LocalWeil MonomialInduction CubicInductionConstant WittPolar
noncomputable section

variable {K : Type} [Field K] [Finite K] [CharP K 3]

private theorem Piece.wild_average (v : Piece K) (hv : 0 < v.ram) :
    ∃ (J : Type) (_ : Fintype J) (k : ℕ) (f : J → wildInertia K⸨X⸩),
      Fintype.card J = 3 ^ k ∧ ∑ i, v.V.ρ (wildMap K⸨X⸩ (f i)) = 0 := by
  classical
  let ρ := v.V.ρ.comp (wildMap K⸨X⸩)
  let H := ρ.toHomUnits.range
  let q : wildInertia K⸨X⸩ →* H := ρ.toHomUnits.rangeRestrict
  have hq : Function.Surjective q := ρ.toHomUnits.rangeRestrict_surjective
  letI : Finite H := by
    letI := (finite_inertia_image K⸨X⸩ v.V v.sm).to_subtype
    have hm (x : H) : x.val.val ∈ v.V.ρ '' (inertia K⸨X⸩ : Set (W K⸨X⸩)) := by
      obtain ⟨g,rfl⟩ := hq x
      exact ⟨_,g.val.property,rfl⟩
    exact Finite.of_injective (fun x : H =>
      (⟨x.val.val,hm x⟩ : v.V.ρ '' (inertia K⸨X⸩ : Set (W K⸨X⸩))))
      (fun _ _ he => Subtype.ext (Units.ext (congrArg Subtype.val he)))
  letI := Fintype.ofFinite H
  have hp : IsPGroup 3 H := by
    intro x
    obtain ⟨g,rfl⟩ := hq x
    obtain ⟨S,hS⟩ := v.sm
    obtain ⟨n,hn⟩ := wild_power_small K⸨X⸩ g S
    rw [show residueCharacteristic K⸨X⸩ = 3 from ringChar.eq _ 3] at hn
    have he := hS _ hn
    rw [map_pow] at he
    refine ⟨n,Subtype.ext (Units.ext ?_)⟩
    rw [Subgroup.coe_pow,Units.val_pow_eq_pow_val]
    exact he
  obtain ⟨k,hk⟩ := IsPGroup.iff_card.mp hp
  choose f hf using (fun x => hq x)
  refine ⟨H,inferInstance,k,f,by rw [← Nat.card_eq_fintype_card,hk],?_⟩
  apply LinearMap.ext
  intro x
  apply v.no_wild_fixed hv
  intro g
  rw [← Module.End.mul_apply, Finset.mul_sum]
  apply congrArg (fun T : Module.End ℂ v.V => T x)
  refine Fintype.sum_equiv (Equiv.mulLeft (q g)) _ _ fun i => ?_
  change (q g * q (f i) : H).val.val = (q (f (q g * i))).val.val
  rw [hf,hf]

/-- A probability measure with denominator a power of three kills
the trace of the entire germ after any wild left translation. -/
theorem Germ.Wild.average {L : Germ K} (h : Wild L) :
    ∃ (J : Type) (_ : Fintype J) (k : ℕ) (f : J → wildInertia K⸨X⸩),
      Fintype.card J = 3 ^ k ∧
      ∀ g : wildInertia K⸨X⸩, ∑ i, tr L (wildMap K⸨X⸩ (g * f i)) = 0 := by
  classical
  induction L with
  | nil => exact ⟨Unit,inferInstance,0,fun _ => 1,by simp,fun _ => by simp [tr]⟩
  | cons v L ih =>
    obtain ⟨J,t,n,f,hJ,hf⟩ := v.wild_average (h v (by simp))
    obtain ⟨I,u,m,a,hI,ha⟩ := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    refine ⟨J × I,inferInstance,n+m,fun i => f i.1 * a i.2,
      by rw [Fintype.card_prod,hJ,hI,pow_add],?_⟩
    intro g
    have hcons (w : W K⸨X⸩) : tr (v :: L) w = Piece.tr w v + tr L w := by simp [tr]
    rw [Fintype.sum_prod_type]
    simp only [hcons, ← mul_assoc, Finset.sum_add_distrib, ha, add_zero]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro i _
    simp only [Piece.tr,map_mul,← map_sum,← Finset.sum_mul,← Finset.mul_sum,hf,
      mul_zero,zero_mul,map_zero]

section Integral

variable {O R : Type} [CommRing O] [CommRing R] {n : ℕ}

private theorem mapMatrix_smul (r : O →+* R) (x : O) (M : Matrix (Fin n) (Fin n) O) :
    r.mapMatrix (x • M) = r x • r.mapMatrix M := by
  ext i j
  exact map_mul r x (M i j)

/-- The reduction of a lattice with the indicated wild trace admits
no nonzero invariant linear map, for any change of integral coefficients. -/
theorem Germ.Wild.reduction {L : Germ K} (h : Wild L)
    (i : O →+* ℂ) (hi : Function.Injective i) (hu : IsUnit (3:O))
    (ρ : wildInertia K⸨X⸩ →* Matrix (Fin n) (Fin n) O)
    (ht : ∀ g, tr L (wildMap K⸨X⸩ g) = (i.mapMatrix (ρ g)).trace)
    (r : O →+* R) {V : Type} [AddCommGroup V] [Module R V] (φ : (Fin n → R) →ₗ[R] V)
    (hφ : ∀ g x, φ ((r.mapMatrix (ρ g)).mulVec x) = φ x) : φ = 0 := by
  classical
  obtain ⟨J,t,k,f,hJ,hf⟩ := h.average
  obtain ⟨a,ha⟩ := (show IsUnit (Fintype.card J : O) by
    rw [hJ,Nat.cast_pow,Nat.cast_ofNat]
    exact hu.pow k).exists_left_inv
  let M := 1 - a • ∑ j, ρ (f j)
  have htrace (m : ℕ) (g : wildInertia K⸨X⸩) :
      Matrix.trace (i.mapMatrix (M ^ m * ρ g)) = tr L (wildMap K⸨X⸩ g) := by
    induction m generalizing g with
    | zero => rw [pow_zero,one_mul,ht]
    | succ m ih =>
      rw [pow_succ,mul_assoc]
      have he : M * ρ g = ρ g - a • ∑ j, (ρ (f j) * ρ g) := by
        unfold M
        rw [sub_mul,one_mul,smul_mul_assoc,Finset.sum_mul]
      rw [he,mul_sub,mul_smul_comm,Finset.mul_sum,
        map_sub,mapMatrix_smul,map_sum,Matrix.trace_sub,Matrix.trace_smul,Matrix.trace_sum,ih]
      have hz (j : J) :
          Matrix.trace (i.mapMatrix (M ^ m * (ρ (f j) * ρ g))) =
            tr L (wildMap K⸨X⸩ (g * f j)) := by
        rw [← map_mul,ih,ht,ht,map_mul,map_mul,map_mul,map_mul,Matrix.trace_mul_comm]
      simp only [hz,hf,smul_zero,sub_zero]
  have hdet : M.det = 1 := by
    apply hi
    rw [RingHom.map_det,map_one,← Germ.det_of_trace_powers L 1 (i.mapMatrix M) (by
      intro m
      simpa only [one_pow,map_one,mul_one,map_pow] using (htrace m 1).symm)]
    have h1 (v : Piece K) : Piece.det 1 v = 1 := map_one _
    simp [Germ.det,show Piece.det (K := K) 1 = fun _ => 1 from funext h1]
  have hs : Function.Surjective (r.mapMatrix M).mulVec := by
    rw [Matrix.mulVec_surjective_iff_isUnit,Matrix.isUnit_iff_isUnit_det,← RingHom.map_det,
      hdet,map_one]
    exact isUnit_one
  apply LinearMap.ext
  intro x
  obtain ⟨y,rfl⟩ := hs x
  unfold M
  rw [map_sub,map_one,mapMatrix_smul,map_sum,Matrix.sub_mulVec,Matrix.one_mulVec,
    Matrix.smul_mulVec,Matrix.sum_mulVec,map_sub,map_smul,map_sum]
  have hr := congrArg r ha
  rw [map_mul,map_natCast,map_one] at hr
  simp only [hφ,Finset.sum_const,Finset.card_univ,← Nat.cast_smul_eq_nsmul R,
    smul_smul,hr,one_smul,sub_self,LinearMap.zero_apply]

end Integral

namespace CoefficientStalk

open Classical

variable {k : Type} [Field k]

/-- The second coordinate is the affine Fourier coordinate `s`,
restricted to `s ≠ 0` (and equal to `1/z`) for the second family.
A geometric stalk is taken over a geometric point above the prime. -/
abbrev Point (k : Type) [Field k] := PrimeSpectrum (Polynomial k[X])

def point {F : Type} [Field F] (y : k[X] →+* F) (s : F) : Point k :=
  ⟨RingHom.ker (Polynomial.eval₂RingHom y s), RingHom.ker_isPrime _⟩

def Domain (torus : Bool) (x : Point k) : Prop :=
  torus = true → Polynomial.X ∉ x.asIdeal

theorem point_domain {F : Type} [Field F] (y : k[X] →+* F) (s : F) (torus : Bool) :
    Domain torus (point y s) ↔ (torus = true → s ≠ 0) := by
  simp [Domain,point,RingHom.mem_ker]

variable [Finite k] [CharP k 3]

theorem closed_point (x : Point k) (hx : x ∈ closedPoints (Point k)) :
    ∃ (K : Type) (_ : Field K) (_ : Finite K) (_ : CharP K 3) (y : k[X] →+* K) (s : K),
      point y s = x := by
  haveI : x.asIdeal.IsMaximal := (PrimeSpectrum.isClosed_singleton_iff_isMaximal x).mp hx
  let K := (Polynomial k[X]) ⧸ x.asIdeal
  letI : Field K := Ideal.Quotient.field _
  letI : Algebra.FiniteType k (Polynomial k[X]) :=
    Algebra.FiniteType.trans (S := k[X]) inferInstance inferInstance
  letI : Algebra.FiniteType k K :=
    Algebra.FiniteType.trans (S := Polynomial k[X]) inferInstance inferInstance
  haveI : Module.Finite k K := finite_of_finite_type_of_isJacobsonRing k K
  letI : Finite K := Module.finite_of_finite k
  letI : CharP K 3 := CharP.of_ringHom_of_ne_zero (algebraMap k K) 3 (by decide)
  let q := Ideal.Quotient.mk x.asIdeal
  refine ⟨K,inferInstance,inferInstance,inferInstance,q.comp Polynomial.C,q Polynomial.X,?_⟩
  have he : Polynomial.eval₂RingHom (q.comp Polynomial.C) (q Polynomial.X) = q := by
    apply Polynomial.ringHom_ext
    · intro a
      simp
    simp
  apply PrimeSpectrum.ext
  change RingHom.ker _ = _
  rw [he,Ideal.mk_ker]

/-- A stable lattice in a chosen basis, over the ring of integers of
a finite coefficient extension containing the kernel values. The
constant Weil scalar in `H` is omitted on the geometric fiber. -/
structure Lattice (H : Sheaf coeff k) where
  E : IntermediateField ℚ_[2] (PadicAlgCl 2)
  fin : FiniteDimensional ℚ_[2] E
  O : Subring ℂ
  integers : ∀ x : ℂ, x ∈ O ↔ coeff x ∈ E ∧ ‖coeff x‖ ≤ 1
  three : IsUnit (3 : O)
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
of ℚ₂ (`Sheaf.continuous`, `Sheaf.rational`). Take this extension
large enough to contain μ₃. An invariant lattice gives integral
matrices after one change of basis. -/
axiom stable_lattice {k : Type} [Field k] [Finite k] [CharP k 3]
    (H : Sheaf coeff k) : Nonempty (Lattice H)

variable {H : Sheaf coeff k} (A : Lattice H)

theorem kernel_cube (s : K) (g : W K⸨X⸩) :
    (affineKernel s (recMap K⸨X⸩ g) : ℂ) ^ 3 = 1 := by
  let a : K⸨X⸩ := HahnSeries.single (-1) s
  have he : a + a + a = 0 := by
    have h3 : (3 : K⸨X⸩) = 0 := by simpa using CharP.cast_eq_zero K⸨X⸩ 3
    linear_combination a * h3
  have hp : (asChar K a) ^ 3 = 1 := by
    rw [pow_succ,sq,← asChar_add,← asChar_add,he,asChar_zero]
  simpa only [affineKernel,a,ContinuousQuasiChar.pow_apply,Units.val_pow_eq_pow_val,
    ContinuousQuasiChar.one_apply,Units.val_one] using
    congrArg (fun χ : ContinuousQuasiChar K⸨X⸩ => (χ (recMap K⸨X⸩ g) : ℂ)) hp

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
  simp only [wildAction,MonoidHom.coe_mk,OneHom.coe_mk,mapMatrix_smul,Matrix.trace_smul,
    A.action,Matrix.trace_mul_cycle _ _ A.basis.inv,Units.inv_val,one_mul]
  rfl

open MinimalComplex

section Complex

variable {R : Type} [CommRing R]

/-- The five terms of a bounded free representative used here.
Index `0` is degree −1, and the map with index `i` enters degree `i`. -/
structure Window (R : Type) [CommRing R] where
  n : ℕ → ℕ
  d : (i : ℕ) → (Fin (n i) → R) →ₗ[R] (Fin (n (i+1)) → R)
  dd : ∀ i, d (i+1) ∘ₗ d i = 0
  bounded : ∀ i, 5 ≤ i → n i = 0

variable (P : Window R)
abbrev Window.cohom (i : ℕ) := H1 (P.d i) (P.d (i+1))

abbrev Window.changed (S : Type) [CommRing S] [Algebra R S] (i : ℕ) :=
  H1 ((P.d i).baseChange S) ((P.d (i+1)).baseChange S)

/-- Vanishing on the derived residue fiber implies exactness of the
differentials in the free representative reduced termwise. -/
theorem Window.exact [IsLocalRing R] (i : ℕ)
    (h : Subsingleton (P.changed (IsLocalRing.ResidueField R) i)) :
    Function.Exact ((P.d i).lTensor (IsLocalRing.ResidueField R))
      ((P.d (i+1)).lTensor (IsLocalRing.ResidueField R)) := by
  let F := IsLocalRing.ResidueField R
  let f := (P.d i).baseChange F
  let g := (P.d (i+1)).baseChange F
  change Function.Exact f g
  intro x
  constructor
  · intro hx
    have he : cycleClass f g x hx = 0 := h.elim _ _
    exact (Submodule.Quotient.mk_eq_zero _).mp he
  · rintro ⟨x,rfl⟩
    have he : g ∘ₗ f = 0 := by
      rw [← LinearMap.baseChange_comp,P.dd,LinearMap.baseChange_zero]
    exact LinearMap.congr_fun he x

end Complex

namespace SGA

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
axiom Hc {k : Type} [Field k] [Finite k] [CharP k 3] {H : Sheaf coeff k}
    (A : Lattice H) (x : Point k) {R : Type} [CommRing R] [Finite R]
    (r : A.O →+* R) (i : ℕ) : ModuleCat.{0} R

/-- SGA 4 III XVII 5.3.6, p. 66. With finite coefficients and
compactifiable projection of finite presentation, the direct image of
a constructible complex has constructible cohomology. Use its support
stratum through the specified point. -/
axiom support {k : Type} [Field k] [Finite k] [CharP k 3] {H : Sheaf coeff k}
    (A : Lattice H) {R : Type} [CommRing R] [Finite R] (r : A.O →+* R)
    (i : ℕ) (x : Point k) (h : ¬ Subsingleton (Hc A x r i)) :
    ∃ Z : Set (Point k), IsLocallyClosed Z ∧ x ∈ Z ∧
      ∀ z ∈ Z, ¬ Subsingleton (Hc A z r i)

/-- SGA 4 III XVII 5.1.9 and 6.1.2–3, pp. 56, 97.
Sections of a lisse sheaf on the connected nonproper geometric Gm
with proper support are zero. -/
axiom sections {k : Type} [Field k] [Finite k] [CharP k 3] {H : Sheaf coeff k}
    (A : Lattice H) (x : Point k) {R : Type} [Field R] [Finite R]
    (r : A.O →+* R) : Subsingleton (Hc A x r 0)

/-- SGA 4 III XVIII 3.2.5 and (3.2.6.2), pp. 77–78, in dimension
one, with a finite coefficient field of characteristic invertible on
the smooth compactifiable curve. Duality identifies top compact
cohomology with geometric coinvariants up to a Tate twist. Forget
Frobenius and restrict the resulting quotient to wild inertia at ∞.
Supply the character equation for AS(s b) in b⁻¹ coordinates and
check the given integral action against the tensor product. -/
axiom top {k K : Type} [Field k] [Finite k] [CharP k 3] [Field K] [Finite K] [CharP K 3]
    {H : Sheaf coeff k} (A : Lattice H) (y : k[X] →+* K) (s : K)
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
structure Presentation (x : Point k) {R : Type} [CommRing R] [Finite R] (r : A.O →+* R) where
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
axiom perfect {k : Type} [Field k] [Finite k] [CharP k 3] {H : Sheaf coeff k}
    (A : Lattice H) (x : Point k) {R : Type} [CommRing R] [Finite R] [IsLocalRing R]
    (r : A.O →+* R) : Presentation A x r

end SGA

open SGA

/-- Closed point detection for the support, also on the principal
open where the second kernel has nonzero coefficient. -/
theorem detection {R : Type} [CommRing R] [Finite R] (r : A.O →+* R)
    (torus : Bool) (i : ℕ)
    (h : ∀ (K : Type) [Field K] [Finite K] [CharP K 3] (y : k[X] →+* K) (s : K),
      (torus = true → s ≠ 0) → Subsingleton (Hc A (point y s) r i))
    (x : Point k) (hx : Domain torus x) : Subsingleton (Hc A x r i) := by
  by_contra hn
  obtain ⟨Z,hZ,hxZ,hz⟩ := support A r i x hn
  have ho : IsOpen {z : Point k | Domain torus z} := by
    cases torus with
    | false => simp [Domain]
    | true =>
      simp only [Domain,forall_true_left]
      exact PrimeSpectrum.isOpen_basicOpen
  obtain ⟨z,⟨hzZ,hzd⟩,hzc⟩ := nonempty_inter_closedPoints
    (Z := Z ∩ {z : Point k | Domain torus z}) ⟨x,hxZ,hx⟩ (hZ.inter ho.isLocallyClosed)
  obtain ⟨K,_,_,_,y,s,rfl⟩ := closed_point z hzc
  exact hz _ hzZ (h K y s ((point_domain y s torus).mp hzd))

def WildOn (B : Family k) (torus : Bool) : Prop :=
  ∀ (K : Type) [Field K] [Finite K] [CharP K 3] (y : k[X] →+* K) (s : K),
    (torus = true → s ≠ 0) → Germ.Wild ((B K y).map (Piece.tensor (affineKernel s)))

theorem top_zero {B : Family k} {torus : Bool} (hi : H.expand .infinity B)
    (hw : WildOn B torus) {R : Type} [Field R] [Finite R] (r : A.O →+* R)
    (x : Point k) (hx : Domain torus x) : Subsingleton (Hc A x r 2) := by
  refine detection A r torus 2 ?_ x hx
  intro K _ _ _ y s hs
  have hχ : IsCharacter (last 0 (HahnSeries.single (-1) s)) (affineKernel s) := by
    rw [affineKernel,← character_last 0]
    exact character_spec _
  obtain ⟨φ,hφ,hg⟩ := SGA.top A y s (affineKernel s) hχ (wildAction A y s) (by
    intro g
    simp only [wildAction,MonoidHom.coe_mk,OneHom.coe_mk,mapMatrix_smul]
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
def Change (x : Point k) (r : A.O →+* R) (S : Type) [CommRing S] [Finite S] [Algebra R S] :
    Prop :=
  let C := perfect A x r
  let P := C.P
  ∃ e : (S ⊗[R] (Hc A x r 1)) ≃ₗ[S] Hc A x ((algebraMap R S).comp r) 1,
    ∀ (a : S) (v : Fin (P.n 2) → R) (hv : P.d 2 v = 0),
      e (a ⊗ₜ[R] C.stalk (cycleClass (P.d 1) (P.d 2) v hv)) =
        C.derived S 1 (by decide) (cycleClass ((P.d 1).baseChange S) ((P.d 2).baseChange S)
          (a ⊗ₜ[R] v) (by rw [LinearMap.baseChange_tmul,hv,TensorProduct.tmul_zero]))

def FreeAndChange (x : Point k) (r : A.O →+* R) : Prop :=
  Module.Finite R (Hc A x r 1) ∧ Module.Free R (Hc A x r 1) ∧
    ∀ (S : Type) [CommRing S] [Finite S] [Algebra R S], Change A x r S

theorem free_and_change {B : Family k} {torus : Bool} (hi : H.expand .infinity B)
    (hw : WildOn B torus) (x : Point k) (hx : Domain torus x) (r : A.O →+* R) :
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

/-- The conclusion is uniform over every integral lattice, every
compatible finite local coefficient algebra, and all geometric points
above the full affine dual line or its punctured open. -/
def Good (H : Sheaf coeff k) (torus : Bool) : Prop :=
  Nonempty (Lattice H) ∧ ∀ (A : Lattice H) (x : Point k), Domain torus x →
    ∀ (R : Type) [CommRing R] [Finite R] [IsLocalRing R] (r : A.O →+* R), FreeAndChange A x r

theorem good {B : Family k} {torus : Bool} (hi : H.expand .infinity B)
    (hw : WildOn B torus) : Good H torus :=
  ⟨stable_lattice H,fun A x hx _ _ _ _ r => free_and_change A hi hw x hx r⟩

variable (D : Deformation k) (ν : ContinuousQuasiChar k⸨X⸩)

/-- Every realization of the direct image of the first source. -/
theorem first_input (H : Sheaf coeff k)
    (hi : H.expand .infinity (fun _ _ _ _ y => [sourcePiece D y])) : Good H false :=
  good hi (fun _ _ _ _ y s _ => first_wild D y s)

/-- Every twisted second source with tame infinity germ. -/
theorem second_input (H : Sheaf coeff k) (C : Family k)
    (hc : Tame C) (hi : H.expand .infinity C) : Good H true :=
  good hi (fun _ _ _ _ y s hs => second_wild C hc y (Units.mk0 s (hs rfl)))

/-- First family, after the finite étale direct image along b = b₀Xʳ.
The dual parameter may be zero. The stalk calculation uses only the
given expansion, so it works for every realization of this input. -/
theorem first :
    ∃ T : Fixed k, TameFixed T (r D.m) ∧
      ∃ H : Sheaf coeff k, H.expand .zero (spread T) ∧
        H.expand .infinity (fun _ _ _ _ y => [sourcePiece D y]) ∧ Good H false := by
  obtain ⟨T,ht,⟨H,hz,hi⟩,hw⟩ := first_wild_family D
  exact ⟨T,ht,H,hz,hi,good hi (fun K _ _ _ y s _ => (hw K y s).2.2)⟩

/-- Second family with its prescribed twist. On the open s = 1/z ≠ 0
the tame germ twisted by the Fourier kernel is totally wild. -/
theorem second :
    ∃ (T : Fixed k) (C : Family k), TameFixed T (r D.m) ∧ Compatible T ∧ Tame C ∧
      ∃ H : Sheaf coeff k, H.expand .zero (secondInput D ν T) ∧
        H.expand .infinity C ∧ Good H true := by
  obtain ⟨T,C,ht,hr,hc,⟨H,hz,hi⟩,hw⟩ := second_wild_family D ν
  refine ⟨T,C,ht,hr,hc,H,hz,hi,good hi ?_⟩
  intro K _ _ _ y s hs
  exact (hw K y (Units.mk0 s (hs rfl))).2.2.1

end CoefficientStalk
end
end GL3LLC.Fourier.Geometry

