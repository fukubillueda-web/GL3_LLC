import GL3LLC.ManuscriptAdicFamilies
import GL3LLC.RelativeTorus

/-!
# Proposition 11.5 on arbitrary geometric fibres and parameter charts

The parameter scheme is Spec k[x]. For every k[x] → B we retain the
monodromy on Spec B[[t]][1/t] at **every** geometric base point. This also
covers disconnected and nonreduced charts. The unramified scalar stays
separate, as in `Adic.DetLine`. The two quotient lines below use the same
compact transforms before and after all changes of parameter.
-/

open LanglandsFirstMainLemma
open scoped LaurentSeries Polynomial PowerSeries GL3LLC.CloseFields GL3LLC.Fourier TensorProduct
namespace GL3LLC.Fourier.Geometry.Adic
open AffineEtale LocalWeil MonomialInduction CubicInductionConstant WittPolar
open LaurentConstants CubicResidueData RelativeBasis
noncomputable section

variable {ℓ : ℕ} [Fact ℓ.Prime] [Fact (ℓ ≠ 3)]
variable {ι : ℂ ≃+* PadicAlgCl ℓ}
variable {k K : Type} [Field k] [Field K]

namespace Change

section
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

/-- Restriction of a loop with its actual geometric point, with no path choice. -/
def imagePoint (f : R →+* S) (x : Point S) : Point R :=
  letI := f.toAlgebra
  x.over R

def restrict (f : R →+* S) (x : Point S) : Loop x →* Loop (imagePoint f x) :=
  letI := f.toAlgebra
  Loop.restrict R x

open Algebra.TensorProduct in
/-- On finite étale covers the comparison sends a to 1 ⊗ (1 ⊗ a).
Naturality of a loop for this comparison proves transitivity of restriction. -/
theorem restrict_comp (f : R →+* S) (g : S →+* T) (x : Point T) (w : Loop x) :
    restrict f (imagePoint g x) (restrict g x w) = restrict (g.comp f) x w := by
  letI := f.toAlgebra
  letI := g.toAlgebra
  letI := (g.comp f).toAlgebra
  letI : IsScalarTower R S T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  apply AffineEtale.Path.ext
  intro A b
  let h : A.S →ₐ[R] T ⊗[S] (S ⊗[R] A.S) :=
    ((includeRight : S ⊗[R] A.S →ₐ[S] T ⊗[S] (S ⊗[R] A.S)).restrictScalars R).comp
      includeRight
  let j' : T ⊗[R] A.S →ₐ[T] T ⊗[S] (S ⊗[R] A.S) :=
    (Algebra.TensorProduct.lift (Algebra.ofId T (T ⊗[S] (S ⊗[R] A.S))) h
      (fun _ _ => Commute.all _ _))
  let j : (A.extend T).S →ₐ[T] ((A.extend S).extend T).S := j'
  have hj (a : A.S) : j (1 ⊗ₜ[R] a) = 1 ⊗ₜ[S] (1 ⊗ₜ[R] a) := by
    change j' ((1:T) ⊗ₜ[R] a) = (1:T) ⊗ₜ[S] ((1:S) ⊗ₜ[R] a)
    unfold j'
    rw [lift_tmul,map_one,one_mul]
    rfl
  let c := fiberEquiv x (A.extend S) (fiberEquiv (x.over S) A b)
  have he : c.comp j = fiberEquiv x A b := by
    apply (fiberEquiv x A).symm.injective
    rw [Equiv.symm_apply_apply]
    apply AlgHom.ext
    intro a
    rw [fiberEquiv_symm_apply,AlgHom.comp_apply,hj]
    change x.map 1 * ((show x.Ω from (x.over S).map 1) * (show x.Ω from b a)) = (show x.Ω from b a)
    rw [map_one,map_one,one_mul]
    exact one_mul (show x.Ω from b a)
  apply AlgHom.ext
  intro a
  change w.app ((A.extend S).extend T) c (1 ⊗ₜ[S] (1 ⊗ₜ[R] a)) =
    w.app (A.extend T) (fiberEquiv x A b) (1 ⊗ₜ[R] a)
  rw [← he,w.natural j c,AlgHom.comp_apply,hj]
  rfl

/-- The parameter map on punctured formal disks, including arbitrary rings. -/
def disk (f : R →+* S) : Punctured R →+* Punctured S :=
  IsLocalization.Away.lift PowerSeries.X
    (g := (algebraMap S⟦X⟧ (Punctured S)).comp (PowerSeries.map f))
    (by rw [RingHom.comp_apply,PowerSeries.map_X]; exact (diskParameter S).isUnit)

theorem disk_apply (f : R →+* S) (p : R⟦X⟧) :
    disk f (algebraMap R⟦X⟧ _ p) = algebraMap S⟦X⟧ (Punctured S) (PowerSeries.map f p) := by
  unfold disk
  rw [IsLocalization.Away.lift_eq]
  rfl

theorem disk_comp (f : R →+* S) (g : S →+* T) :
    (disk g).comp (disk f) = disk (g.comp f) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (PowerSeries.X : R⟦X⟧))
  apply RingHom.ext
  intro p
  simp only [RingHom.comp_apply,disk_apply,PowerSeries.map_comp]

theorem specialize_disk (f : R →+* S) (y : S →+* K) :
    (specialize y).comp (disk f) = specialize (y.comp f) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (PowerSeries.X : R⟦X⟧))
  apply RingHom.ext
  intro p
  simp only [RingHom.comp_apply,disk_apply,specialize_apply,PowerSeries.map_comp]

end

variable {B C : Type} [CommRing B] [CommRing C]

/-- Compute monodromy over any affine chart. The only paths chosen are
in the connected original torus. -/
def atPoint (f : Torus k →+* B) (x : Point B) : Loop x →* Loop (genericPoint (Torus k)) :=
  (Loop.transport (path_exists _ (imagePoint f x)).some).toMonoidHom.comp (restrict f x)

theorem continuous_atPoint (f : Torus k →+* B) (x : Point B) :
    Continuous (atPoint f x) := by
  letI := f.toAlgebra
  exact (Loop.continuous_transport (path_exists _ (imagePoint f x)).some).comp
    (Loop.continuous_restrict _ x)

theorem atPoint_comp (f : Torus k →+* B) (g : B →+* C) (x : Point C) (w : Loop x) :
    atPoint f (imagePoint g x) (restrict g x w) = atPoint (g.comp f) x w := by
  simp only [atPoint,MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,restrict_comp]
  rfl

def chart (f : k[X] →+* B) : Torus k →+* Punctured B := (disk f).comp (torusMap k)

theorem chart_comp (f : k[X] →+* B) (g : B →+* C) :
    (disk g).comp (chart f) = chart (g.comp f) := by
  rw [chart,chart,← RingHom.comp_assoc,disk_comp]

theorem specialize_chart (f : k[X] →+* B) (y : B →+* K) :
    (specialize y).comp (chart f) = puncture (y.comp f) .zero := by
  rw [chart,← RingHom.comp_assoc,specialize_disk,specialize_torusMap]

/-- A rank-one system on a chart, with a single field of definition and
one unramified scalar over the original finite field. -/
def pull (L : DetLine ι k) (f : k[X] →+* B) (x : Point (Punctured B)) :
    Loop x →* ℂˣ := L.χ.comp (atPoint (chart f) x)

theorem continuous_pull (L : DetLine ι k) (f : k[X] →+* B) (x : Point (Punctured B)) :
    Continuous (fun w => ι (pull L f x w : ℂ)) :=
  L.continuous.comp (continuous_atPoint _ _)

theorem rational_pull (L : DetLine ι k) :
    ∃ E : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ), FiniteDimensional ℚ_[ℓ] E ∧
      ∀ (B : Type) [CommRing B] (f : k[X] →+* B) (x : Point (Punctured B)) (w : Loop x),
        ι (pull L f x w : ℂ) ∈ E := by
  obtain ⟨E,hE,h⟩ := L.rational
  exact ⟨E,hE,fun _ _ f x w => h (atPoint (chart f) x w)⟩

theorem pull_comp (L : DetLine ι k) (f : k[X] →+* B) (g : B →+* C)
    (x : Point (Punctured C)) :
    (pull L f (imagePoint (disk g) x)).comp (restrict (disk g) x) = pull L (g.comp f) x := by
  apply MonoidHom.ext
  intro w
  simp only [pull,MonoidHom.comp_apply,atPoint_comp,chart_comp]

theorem pull_transport (L : DetLine ι k) (f : k[X] →+* B)
    {x z : Point (Punctured B)} (p : AffineEtale.Path x z) (w : Loop z) :
    pull L f x (Loop.transport p w) = pull L f z w := by
  letI := (chart f).toAlgebra
  let q := (path_exists (genericPoint (Torus k)) (x.over (Torus k))).some
  change L.χ (Loop.transport q (Loop.restrict (Torus k) x (Loop.transport p w))) = _
  rw [Loop.restrict_transport,Loop.transport_trans]
  exact Loop.transport_independent _ _ _ _

abbrev Galois (F : Type) [Field F] := AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F

/-- On the geometric puncture the constant factor is trivial. -/
def action (L : DetLine ι k) (u : Torus k →+* K⸨X⸩) : Galois K⸨X⸩ →* ℂˣ :=
  (L.χ.comp (Loop.transport (path_exists _ (geometricPoint u)).some).toMonoidHom).comp
    (galoisLoop u)

def fibre (L : DetLine ι k) (y : k[X] →+* K) : Galois K⸨X⸩ →* ℂˣ :=
  action L (puncture y .zero)

def pulledFibre (L : DetLine ι k) (f : k[X] →+* B) (y : B →+* K) :
    Galois K⸨X⸩ →* ℂˣ :=
  (pull L f (geometricPoint (specialize y))).comp (galoisLoop (specialize y))

theorem pulledFibre_eq (L : DetLine ι k) (f : k[X] →+* B) (y : B →+* K) :
    pulledFibre L f y = fibre L (y.comp f) := by
  letI := (chart f).toAlgebra
  apply MonoidHom.ext
  intro w
  let u := specialize y
  let v := (specialize y).comp (chart f)
  have hv : v = puncture (y.comp f) .zero := specialize_chart _ _
  unfold fibre
  rw [← hv]
  let p := (path_exists (genericPoint (Torus k)) ((geometricPoint u).over (Torus k))).some
  change L.χ (Loop.transport p (Loop.restrict (Torus k) (geometricPoint u)
    (galoisLoop u w))) = _
  rw [restrict_galois]
  rfl

/-- At an arithmetic point restore the original Frobenius scalar with
the degree of the composite parameter map. -/
theorem pulled_value [Finite K] [CharP K 3] (L : DetLine ι k) {F : Fourier.Family k}
    (h : L.realizes .zero F) (f : k[X] →+* B) (y : B →+* K) (w : W K⸨X⸩) :
    (L.α ^ constDegree ((y.comp f).comp Polynomial.C)) ^
      unitOrder K⸨X⸩ (recMap K⸨X⸩ w) * pulledFibre L f y w.val =
        F K (y.comp f) (recMap K⸨X⸩ w) := by
  rw [pulledFibre_eq]
  exact h K _ w

end Change

namespace Geometric

open Change

/-- The project uses upper numbering. At a point over an algebraically
closed field there is no unramified quotient and the residue field need
not be finite. Use the integral closure of K[[X]] to test the lower groups. -/
def lower (K L : Type) [Field K] [Field L] [Algebra K⸨X⸩ L] (i : ℕ) :
    Set (L ≃ₐ[K⸨X⸩] L) :=
  letI := ((algebraMap K⸨X⸩ L).comp (algebraMap K⟦X⟧ K⸨X⸩)).toAlgebra
  let O := integralClosure K⟦X⟧ L
  let P := (Ideal.span {algebraMap K⟦X⟧ O PowerSeries.X}).radical
  {σ | ∀ a : O, ∃ b ∈ P ^ (i+1), σ a - (a : L) = (b : L)}

def herbrand (K L : Type) [Field K] [Field L] [Algebra K⸨X⸩ L] (i : ℕ) : ℝ :=
  (∑ j ∈ Finset.range i, (Nat.card (lower K L (j+1)) : ℝ)) / Nat.card (lower K L 0)

/-- The inverse limit of upper ramification groups in finite Galois
quotients of Ω((X)), on the geometric fibre. -/
def upper (Ω : Type) [Field Ω] [IsAlgClosed Ω] (u : ℝ) : Set (Change.Galois Ω⸨X⸩) :=
  {g | ∀ (L : Type) [Field L] [Algebra Ω⸨X⸩ L] [Module.Finite Ω⸨X⸩ L] [IsGalois Ω⸨X⸩ L]
    (j : L →ₐ[Ω⸨X⸩] AlgebraicClosure Ω⸨X⸩) (i : ℕ), herbrand Ω L i < u →
      ∃ σ ∈ lower Ω L (i+1), ∀ a, g (j a) = j (σ a)}

/-- For a line, Swan ≤ b means that every group of upper index > b
acts trivially. In particular b = 0 tests tameness. -/
def SwanLE {Ω : Type} [Field Ω] [IsAlgClosed Ω]
    (χ : Change.Galois Ω⸨X⸩ →* ℂˣ) (b : ℕ) : Prop :=
  ∀ u : ℝ, (b : ℝ) < u → ∀ g ∈ upper Ω u, χ g = 1

def centre (y : k[X] →+* K) : PrimeSpectrum k[X] :=
  ⟨RingHom.ker y,RingHom.ker_isPrime y⟩

end Geometric

open Change Geometric

variable [Finite k] [CharP k 3]

/-- Deligne–Laumon, *Semi-continuité du conducteur de Swan*, Astérisque
82–83 (1981), §§1.1.4–6, Thm 2.1.1(i) and Rem. 2.1.3, pp. 176–178, 185–187.
https://www.numdam.org/item/AST_1981__82-83__173_0.pdf

Use the smooth relative affine line over Spec k[x] with the single
boundary section t = 0, and a lisse line over E/ℚℓ finite, ℓ ≠ 3. The
open set is the strict superlevel set for Swan. The two tests give the
same locus in geometric and finite-residue coordinates. In the latter,
positive upper groups are unchanged by completion of strict henselization.
See also Serre, Local Fields, Ch. IV §§1–3, Ch. VI §2. The adic formulation
uses reduction of a stable lattice, which preserves every positive-break
test since the reduction kernel is pro-ℓ and wild inertia is pro-3.
The independent Frobenius scalar is absent from both tests. -/
axiom ClassicalInput.swan_open {k : Type} [Field k] [Finite k] [CharP k 3]
    (L : DetLine ι k) (b : ℕ) :
    ∃ U : Set (PrimeSpectrum k[X]), IsOpen U ∧
      (∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (y : k[X] →+* Ω),
        centre y ∈ U ↔ ¬ SwanLE (fibre L y) b) ∧
      (∀ (K : Type) [Field K] [Finite K] [CharP K 3] (y : k[X] →+* K),
        centre y ∈ U ↔ ¬ ∀ u : ℝ, (b : ℝ) < u →
          ∀ g ∈ upperSet K⸨X⸩ u, fibre L y g.val = 1)

namespace Geometric

omit [Finite k] [CharP k 3] in
theorem finite_bound [Finite K] [CharP K 3] (L : DetLine ι k)
    {F : Fourier.Family k} (h : L.realizes .zero F) (y : k[X] →+* K) (b : ℕ)
    (hb : sw (F K y) ≤ b) (u : ℝ) (hu : (b : ℝ) < u)
    (g : W K⸨X⸩) (hg : g ∈ upperSet K⸨X⸩ u) : fibre L y g.val = 1 := by
  let ν := canonicalLocalQuasiCharData K⸨X⸩ (F K y)
  let V := FiniteGaloisRepresentations.lineRep (LocalWeil.lift K⸨X⸩ ν.character)
  have hv := (single_break _ V (smooth_line _ ν) (irreducible_line _ ν)
    u ((Nat.cast_nonneg _).trans_lt hu)).2
  rw [upperFixed_top] at hv
  have hv' : (swan K⸨X⸩ V : ℝ) < u * Module.finrank ℂ V := by
    unfold V
    rw [line_swan K⸨X⸩ ν,FiniteGaloisRepresentations.lineRep_finrank,Nat.cast_one,mul_one]
    exact (Nat.cast_le.mpr hb).trans_lt hu
  have hl := LinearMap.congr_fun (hv.mpr hv' g hg) (1 : ℂ)
  change (F K y (recMap K⸨X⸩ g) : ℂ) • (1 : ℂ) = 1 at hl
  rw [smul_eq_mul,mul_one] at hl
  have he := h K y g
  have ho : unitOrder K⸨X⸩ (recMap K⸨X⸩ g) = 0 := by
    apply WithTop.coe_eq_coe.mp
    rw [← ord_coe_eq_unitOrder,WithTop.coe_zero]
    exact (mem_unitGroup_iff_ord_eq_zero _ _).mp
      (recMap_mem_unitGroup_of_mem_inertia _ _ hg.1)
  rw [DetLine.value,ho,zpow_zero,one_mul,show F K y (recMap K⸨X⸩ g) = 1 from Units.ext hl] at he
  exact he

/-- Closed points suffice to rule out the open Swan jump locus, including
a possible jump at the geometric generic point. -/
theorem swan_bound (L : DetLine ι k) {F : Fourier.Family k} (h : L.realizes .zero F)
    (b : ℕ) (hb : ∀ (K : Type) [Field K] [Finite K] [CharP K 3] (y : k[X] →+* K),
      sw (F K y) ≤ b) {Ω : Type} [Field Ω] [IsAlgClosed Ω] (y : k[X] →+* Ω) :
    SwanLE (fibre L y) b := by
  obtain ⟨U,ho,hg,hf⟩ := ClassicalInput.swan_open L b
  by_contra hn
  obtain ⟨z,hz,hc⟩ := nonempty_inter_closedPoints (Z := U)
    ⟨centre y,(hg Ω y).mpr hn⟩ ho.isLocallyClosed
  haveI : z.asIdeal.IsMaximal := (PrimeSpectrum.isClosed_singleton_iff_isMaximal z).mp hc
  let E := k[X] ⧸ z.asIdeal
  letI : Field E := Ideal.Quotient.field _
  letI : Algebra.FiniteType k E := Algebra.FiniteType.trans (S := k[X]) inferInstance inferInstance
  haveI : Module.Finite k E := finite_of_finite_type_of_isJacobsonRing k E
  letI : Finite E := Module.finite_of_finite k
  letI : CharP E 3 := CharP.of_ringHom_of_ne_zero (algebraMap k E) 3 (by decide)
  let q : k[X] →+* E := Ideal.Quotient.mk z.asIdeal
  have eq : centre q = z := PrimeSpectrum.ext Ideal.mk_ker
  exact (hf E q).mp (eq.symm ▸ hz) (finite_bound L h q b (hb E q))

end Geometric

namespace Change

/-- The normalized determinant of a transform H after removing
the fixed line M. Its unramified scalar is H.α^H.n / M.α. -/
def quotient (H : Sheaf ι k) (M : Line k) :=
  H.determinant.mul (DetLine.ofLine ι M).inv

omit [Finite k] [CharP k 3] in
theorem quotient_scalar (H : Sheaf ι k) (M : Line k) :
    (quotient H M).α = H.α ^ H.n / M.α := (div_eq_mul_inv _ _).symm

omit [Finite k] [CharP k 3] in
theorem pull_quotient (H : Sheaf ι k) (M : Line k) {B : Type} [CommRing B]
    (f : k[X] →+* B) (x : Point (Punctured B)) (w : Loop x) :
    (pull (quotient H M) f x w : ℂ) =
      (H.ρ (atPoint (chart f) x w)).det * (M.χ (atPoint (chart f) x w)⁻¹ : ℂˣ) := by
  let u := atPoint (chart f) x w
  change _ = (H.ρ u).det * (M.χ u⁻¹ : ℂˣ)
  rw [map_inv]
  rfl

/-- One integral matrix model over the integers of a finite extension,
enlarged to contain the fixed character. -/
structure Frame (H : Sheaf ι k) (M : Line k) where
  A : CoefficientStalk.Lattice H
  E : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ)
  fin : FiniteDimensional ℚ_[ℓ] E
  O : Subring ℂ
  integers : ∀ z : ℂ, z ∈ O ↔ ι z ∈ E ∧ ‖ι z‖ ≤ 1
  inc : A.O ≤ O
  fixed : ∀ g, (M.χ g : ℂ) ∈ O

omit [Finite k] [CharP k 3] [Fact (ℓ ≠ 3)] in
private theorem finite_norm (M : Line k) (g : Loop (genericPoint (Torus k))) :
    ‖ι (M.χ g : ℂ)‖ = 1 := by
  haveI : Finite M.χ.range := M.finite
  obtain ⟨n,hn,he⟩ := isOfFinOrder_iff_pow_eq_one.mp
    (isOfFinOrder_of_finite (M.χ.rangeRestrict g))
  have hp : M.χ g ^ n = 1 := congrArg Subtype.val he
  apply (pow_left_inj₀ (norm_nonneg _) zero_le_one hn.ne').mp
  rw [← norm_pow,← map_pow,← Units.val_pow_eq_pow_val,hp,Units.val_one,map_one,norm_one,one_pow]

theorem frame_exists (H : Sheaf ι k) (M : Line k) : Nonempty (Frame H M) := by
  obtain ⟨A⟩ := CoefficientStalk.stable_lattice H
  haveI := A.fin
  obtain ⟨F,hF,h⟩ := (DetLine.ofLine ι M).rational
  let E := A.E ⊔ F
  let O : Subring ℂ :=
    { carrier := {z | ι z ∈ E ∧ ‖ι z‖ ≤ 1}
      one_mem' := by simp
      zero_mem' := by simp
      neg_mem' := by
        intro z hz
        simp only [Set.mem_setOf_eq,map_neg,neg_mem_iff,norm_neg]
        exact hz
      add_mem' := by
        intro a b ha hb
        simp only [Set.mem_setOf_eq,map_add]
        exact ⟨add_mem ha.1 hb.1, (PadicAlgCl.isNonarchimedean ℓ _ _).trans (max_le ha.2 hb.2)⟩
      mul_mem' := by
        intro a b ha hb
        simp only [Set.mem_setOf_eq,map_mul,norm_mul]
        exact ⟨mul_mem ha.1 hb.1,mul_le_one₀ ha.2 (norm_nonneg _) hb.2⟩ }
  refine ⟨A,E,IntermediateField.finiteDimensional_sup _ _,O,fun _ => Iff.rfl,?_,?_⟩
  · intro z hz
    obtain ⟨he,hn⟩ := (A.integers _).mp hz
    exact ⟨(le_sup_left : A.E ≤ E) he,hn⟩
  exact fun g => ⟨(le_sup_right : F ≤ E) (h g),(finite_norm (ι := ι) M g).le⟩

namespace Frame
variable {H : Sheaf ι k} {M : Line k} (P : Frame H M)
variable {R S B : Type} [CommRing R] [CommRing S] [CommRing B]

/-- Restrict the integral matrices and fixed inverse character to the
same loop on the new chart, then apply the specified coefficient map. -/
def value (r : P.O →+* R) (f : k[X] →+* B) (x : Point (Punctured B)) (w : Loop x) : R :=
  let u := atPoint (chart f) x w
  ((r.comp (Subring.inclusion P.inc)).mapMatrix (P.A.ρ u)).det *
    r ⟨_, P.fixed u⁻¹⟩

omit [Finite k] [CharP k 3] in
theorem change (r : P.O →+* R) (s : R →+* S) (f : k[X] →+* B)
    (x : Point (Punctured B)) (w : Loop x) :
    s (P.value r f x w) = P.value (s.comp r) f x w := by
  unfold value
  rw [map_mul,RingHom.map_det]
  rfl

omit [Finite k] [CharP k 3] in
theorem original (f : k[X] →+* B) (x : Point (Punctured B)) (w : Loop x) :
    P.value P.O.subtype f x w = (pull (quotient H M) f x w : ℂ) := by
  rw [pull_quotient]
  let u := atPoint (chart f) x w
  change (P.A.O.subtype.mapMatrix (P.A.ρ u)).det * _ = _
  rw [P.A.action,Matrix.det_mul,Matrix.det_mul,mul_right_comm _ (H.ρ u).det,
    ← Matrix.det_mul,Units.val_inv,Matrix.det_one,one_mul]
  rfl

omit [Finite k] [CharP k 3] in
theorem lift_value (f : k[X] →+* B) (x : Point (Punctured B)) (w : Loop x) :
    P.O.subtype (P.value (RingHom.id P.O) f x w) = (pull (quotient H M) f x w : ℂ) :=
  (P.change _ P.O.subtype f x w).trans (P.original f x w)

/-- One character over the ring of integers, before choosing any finite
coefficient algebra. Only the continuous part is reduced. -/
def integral (f : k[X] →+* B) (x : Point (Punctured B)) : Loop x →* P.Oˣ :=
  MonoidHom.toHomUnits
    { toFun := P.value (RingHom.id P.O) f x
      map_one' := by
        apply (show Function.Injective P.O.subtype from Subtype.val_injective)
        rw [P.lift_value,map_one,Units.val_one,map_one]
      map_mul' := by
        intro g h
        apply (show Function.Injective P.O.subtype from Subtype.val_injective)
        rw [map_mul,P.lift_value,P.lift_value,P.lift_value,map_mul,Units.val_mul] }

def reduction (r : P.O →+* R) (f : k[X] →+* B) (x : Point (Punctured B)) : Loop x →* Rˣ :=
  (Units.map r.toMonoidHom).comp (P.integral f x)

omit [Finite k] [CharP k 3] in
theorem reduction_value (r : P.O →+* R) (f : k[X] →+* B) (x : Point (Punctured B)) (w : Loop x) :
    (P.reduction r f x w : R) = P.value r f x w :=
  P.change (RingHom.id _) r f x w

omit [Finite k] [CharP k 3] in
theorem reduction_change (r : P.O →+* R) (s : R →+* S)
    (f : k[X] →+* B) (x : Point (Punctured B)) :
    (Units.map s.toMonoidHom).comp (P.reduction r f x) = P.reduction (s.comp r) f x := by
  apply MonoidHom.ext
  intro w
  exact Units.ext rfl

omit [Finite k] [CharP k 3] in
theorem reduction_pull (r : P.O →+* R) (f : k[X] →+* B) {C : Type} [CommRing C]
    (g : B →+* C) (x : Point (Punctured C)) :
    (P.reduction r f (imagePoint (disk g) x)).comp (restrict (disk g) x) =
      P.reduction r (g.comp f) x := by
  apply MonoidHom.ext
  intro w
  apply Units.ext
  rw [MonoidHom.comp_apply,reduction_value,reduction_value]
  simp only [value,atPoint_comp,chart_comp]

open Filter in
omit [Finite k] [CharP k 3] in
/-- Every map into a finite coefficient ring kills its cardinality.
The corresponding open ideal makes the reduced character locally constant. -/
theorem reduction_lc [Finite R] (r : P.O →+* R) (f : k[X] →+* B)
    (x : Point (Punctured B)) : IsLocallyConstant (P.reduction r f x) := by
  letI := Fintype.ofFinite R
  let d : P.O := Fintype.card R
  have hd : (d : ℂ) ≠ 0 := by
    change P.O.subtype (Fintype.card R) ≠ 0
    rw [map_natCast]
    exact Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have hr : r d = 0 := by simp [d,Nat.cast_card_eq_zero]
  let z (w : Loop x) := P.value (RingHom.id P.O) f x w
  have hc : Continuous fun w => ι (z w : ℂ) := by
    change Continuous fun w => ι (P.O.subtype (P.value _ f x w))
    simp only [P.lift_value]
    exact continuous_pull _ _ _
  rw [IsLocallyConstant.iff_eventually_eq]
  intro w
  have hlt : ∀ᶠ v in nhds w, ‖ι (z v : ℂ) - ι (z w : ℂ)‖ < ‖ι (d : ℂ)‖ :=
    (hc.sub continuous_const).norm.continuousAt.eventually_lt continuousAt_const (by
      change ‖ι (z w : ℂ) - ι (z w : ℂ)‖ < _
      rw [sub_self,norm_zero]
      exact norm_pos_iff.mpr ((map_ne_zero ι).mpr hd))
  filter_upwards [hlt] with v hv
  have hm : ((z v : ℂ) - z w) / (d : ℂ) ∈ P.O := by
    rw [P.integers,map_div₀,map_sub,norm_div]
    refine ⟨div_mem (sub_mem ((P.integers _).mp (z v).property).1
      ((P.integers _).mp (z w).property).1) ((P.integers _).mp d.property).1,?_⟩
    exact (div_le_one (norm_pos_iff.mpr ((map_ne_zero ι).mpr hd))).mpr hv.le
  have eq : z v - z w = (⟨_,hm⟩ : P.O) * d :=
    Subtype.ext (div_mul_cancel₀ _ hd).symm
  apply Units.ext
  change r (z v) = r (z w)
  rw [← sub_eq_zero,← map_sub,eq,map_mul,hr,mul_zero]

end Frame
end Change

namespace Geometric

open ClassicalInput

/-- A compact transform recorded on the two Laurent traits in the
project's trace coordinates. The input sheaf is kept in the statement. -/
def Compact (A H : Sheaf ι k) : Prop :=
  ∀ (K : Type) [Field K] [Finite K] [CharP K 3] (y : k[X] →+* K) (o : Source)
    (g : W K⸨X⸩), H.trace o y g = LinearMap.trace ℂ _ ((compact A o y).ρ g)

variable (D : Deformation k) (ν : ContinuousQuasiChar k⸨X⸩)

/-- The first line uses the normalized first transform, and the
coefficient theorem applies to exactly its source. -/
def First (T : Fixed k) (H : Sheaf ι k) : Prop :=
  TameFixed T (r D.m) ∧ Compatible T ∧ H.expand .zero (firstZero D T) ∧
  (∃ B : Family k, Tame B ∧ H.expand .infinity B) ∧
  ∃ (U : Fixed k) (A J : Sheaf ι k),
    TameFixed U (r D.m) ∧ T = fixedFirst U ∧ A.expand .zero (spread U) ∧
    A.expand .infinity (fun _ _ _ _ y => [sourcePiece D y]) ∧
    CoefficientStalk.Relative A false ∧ Compact A J ∧
    H = J.tensor (Line.constant (Units.mk0 (gaussian k) (gaussian_ne_zero k))⁻¹)

/-- For the second transform one twists this very H by the polar
extension of ν, keeping the same fixed packet T. -/
def Second (T : Fixed k) (H J : Sheaf ι k) : Prop :=
  J.expand .zero (secondOutput D ν T) ∧ J.n = secondRank D ν ∧
  ∃ (N : Line k) (C : Family k), N.realizes .zero (constantFamily ν) ∧
    Tame C ∧ (H.tensor N).expand .zero (secondInput D ν T) ∧
    (H.tensor N).expand .infinity C ∧ CoefficientStalk.Relative (H.tensor N) true ∧
    Compact (H.tensor N) J

theorem first (ι : ℂ ≃+* PadicAlgCl ℓ) :
    ∃ (T : Fixed k) (H : Sheaf ι k), First D T H := by
  obtain ⟨U,hU,A,hz,hi⟩ := Adic.source_family ι D
  have hcompat := Adic.compatible_spread U (ι := ι) ⟨A,hz⟩
  have hr := CoefficientStalk.relative (torus := false) hi
    (fun _ _ _ _ y s _ => first_wild D y s)
  obtain ⟨J,hJ⟩ := compact_lisse A _ _ hz hi (r D.m + (r D.m + D.m)) (by
    intro K _ _ _ y s
    obtain ⟨ht,hw⟩ := hU K (y.comp Polynomial.C)
    exact first_conductor D y _ ht hw s)
  have h₀ : J.expand .zero (fun K _ _ _ y => stationaryGerm (spread U K y) [sourcePiece D y]) :=
    fun K _ _ _ y g => ((hJ K y .zero g).trans
      (stationary A y _ _ (hz K y) (hi K y) g)).symm
  have aux (K : Type) [Field K] [Finite K] [CharP K 3] (y : k[X] →+* K) :=
    regular_origin A y _ (hi K y) (by
      intro b hb
      obtain rfl := List.mem_singleton.mp hb
      exact source_high D y)
  choose C hc htr using aux
  have hC : J.expand .infinity C :=
    fun K _ _ _ y g => ((hJ K y .infinity g).trans (htr K y g)).symm
  refine ⟨fixedFirst U,J.tensor (Line.constant (Units.mk0 (gaussian k) (gaussian_ne_zero k))⁻¹),
    ?_,hcompat.fromZero.gaussian,?_,⟨_,?_,J.expand_tensor _ hC (gaussian_line _)⟩,
    U,A,J,hU,rfl,hz,hi,hr,hJ,rfl⟩
  · intro K _ _ _ f
    obtain ⟨ht,hw⟩ := hU K f
    obtain ⟨ht',hw'⟩ := Germ.zero_spec (U K f)
    rw [ht,hw,add_zero] at ht'
    rw [hw] at hw'
    rw [fixedFirst,Germ.rank_tensor,Germ.ram_tensor_tame _ hw',ht']
    simp only [qInv,(inverse_Q K).choose_spec.2,mul_zero,and_self]
  · intro K _ _ _ y g
    have he := J.expand_tensor _ h₀ (gaussian_line .zero) K y g
    rw [twistFamily,first_stationary] at he
    exact he
  · intro K _ _ _ y
    rw [twistFamily,Germ.ram_tensor_tame _ (hc K y),qInv,(inverse_Q K).choose_spec.2,mul_zero]

theorem second {T : Fixed k} {H : Sheaf ι k} (h : First D T H) :
    ∃ J : Sheaf ι k, Second D ν T H J := by
  obtain ⟨ht,_,h₀,⟨B,hb,hi⟩,_⟩ := h
  obtain ⟨N,τ,hτ,hz,hn⟩ := extension_line .zero ν
  change N.realizes .infinity (constantFamily τ) at hn
  let C := twistFamily B (constantFamily τ)
  have hc : Tame C := by
    intro K _ _ _ y
    have hw : sw τ = 0 :=
      Nat.sub_eq_zero_of_le (((canonicalLocalQuasiCharData _ τ).trivialOnUnitFiltration_iff 1).mp hτ)
    unfold C
    rw [twistFamily,Germ.ram_tensor_tame _ (hb K y),constantFamily,
      baseChange_sw,hw,mul_zero]
  have ha : (H.tensor N).expand .zero (secondInput D ν T) := H.expand_tensor N h₀ hz
  have hC : (H.tensor N).expand .infinity C := H.expand_tensor N hi hn
  have hr := CoefficientStalk.relative (torus := true) hC
    (fun _ _ _ _ y s hs => second_wild C hc y (Units.mk0 s (hs rfl)))
  obtain ⟨J,hJ⟩ := compact_lisse (H.tensor N) _ _ ha hC (secondRank D ν + (D.m + D.m))
    (fun _ _ _ _ y => Adic.second_conductor ι D y ν T ht C hc ⟨H.tensor N,ha,hC⟩)
  have he : J.expand .zero (secondOutput D ν T) := by
    intro K _ _ _ y g
    have he := ((hJ K y .zero g).trans
      (stationary _ y _ _ (ha K y) (hC K y) g)).symm
    rw [stationaryGerm,Germ.no_high _ (hc K y),List.nil_append] at he
    exact he
  let y := Deformation.origin k
  exact ⟨J,he,(J.expand_rank he y).symm.trans (second_output_spec D ν y T ht).1,
    N,C,hz,hc,ha,hC,hr,hJ⟩

end Geometric

namespace Change

/-- All parameter and coefficient comparisons use the given H and M.
The matrix formula in the final clause applies to every compatible finite
coefficient algebra, including nonflat ones. -/
def Universal (H : Sheaf ι k) (M : Line k) (F : Fourier.Family k) (b : ℕ) : Prop :=
  let L := quotient H M
  L.realizes .zero F ∧
  (∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (y : k[X] →+* Ω), SwanLE (fibre L y) b) ∧
  (∀ (B : Type) [CommRing B] (f : k[X] →+* B),
    (∀ x : Point (Punctured B), Continuous (fun w => ι (pull L f x w : ℂ))) ∧
    (∀ (C : Type) [CommRing C] (g : B →+* C) (x : Point (Punctured C)),
      (pull L f (imagePoint (disk g) x)).comp (restrict (disk g) x) = pull L (g.comp f) x) ∧
    (∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (y : B →+* Ω),
      pulledFibre L f y = fibre L (y.comp f) ∧ SwanLE (pulledFibre L f y) b) ∧
    (∀ (K : Type) [Field K] [Finite K] [CharP K 3] (y : B →+* K) (g : W K⸨X⸩),
      (L.α ^ constDegree ((y.comp f).comp Polynomial.C)) ^ unitOrder K⸨X⸩ (recMap K⸨X⸩ g) *
        pulledFibre L f y g.val = F K (y.comp f) (recMap K⸨X⸩ g))) ∧
  ∃ P : Frame H M, ∀ (B : Type) [CommRing B] (f : k[X] →+* B)
      (R : Type) [CommRing R] [Finite R] (r : P.O →+* R),
    (∀ (x : Point (Punctured B)), IsLocallyConstant (P.reduction r f x) ∧
      (∀ w : Loop x, P.O.subtype (P.integral f x w) = (pull L f x w : ℂ) ∧
        (P.reduction r f x w : R) = P.value r f x w) ∧
      ∀ (S : Type) [CommRing S] [Finite S] (s : R →+* S),
        (Units.map s.toMonoidHom).comp (P.reduction r f x) = P.reduction (s.comp r) f x) ∧
    ∀ (C : Type) [CommRing C] (g : B →+* C) (x : Point (Punctured C)),
      (P.reduction r f (imagePoint (disk g) x)).comp (restrict (disk g) x) =
        P.reduction r (g.comp f) x

theorem universal (H : Sheaf ι k) (M : Line k) (F : Fourier.Family k) (b : ℕ)
    (h : (quotient H M).realizes .zero F)
    (hb : ∀ (K : Type) [Field K] [Finite K] [CharP K 3] (y : k[X] →+* K),
      sw (F K y) ≤ b) : Universal H M F b := by
  obtain ⟨P⟩ := frame_exists H M
  have hg := fun (Ω : Type) [Field Ω] [IsAlgClosed Ω] (y : k[X] →+* Ω) =>
    swan_bound _ h b hb y
  refine ⟨h,hg,?_,P,?_⟩
  · intro B _ f
    refine ⟨continuous_pull _ f,fun _ _ g => pull_comp _ f g,?_,
      fun _ _ _ _ => pulled_value _ h f⟩
    intro Ω _ _ y
    exact ⟨pulledFibre_eq _ _ _,by rw [pulledFibre_eq]; exact hg _ _⟩
  intro B _ f R _ _ r
  exact ⟨fun x => ⟨P.reduction_lc r f x,
    fun w => ⟨P.lift_value f x w,P.reduction_value r f x w⟩,
    fun _ _ _ s => P.reduction_change r s f x⟩,
    fun _ _ g x => P.reduction_pull r f g x⟩

/-- The fixed line to be removed is specified on the whole local Weil group. -/
def FixedDet (M : Line k) (T : Fixed k) : Prop :=
  ∀ (K : Type) [Field K] [Finite K] [CharP K 3] (y : k[X] →+* K) (g : W K⸨X⸩),
    M.value .zero y g = Germ.det (spread T K y) g

omit [Finite k] [CharP k 3] in
theorem quotient_realizes (H : Sheaf ι k) (M : Line k) (T : Fixed k)
    (P : ∀ (K : Type) [Field K] [Finite K] [CharP K 3], (k[X] →+* K) → Piece K)
    (F : Fourier.Family k) (hm : FixedDet M T)
    (h : H.expand .zero (fun K _ _ _ y => P K y :: spread T K y))
    (hd : ∀ (K : Type) [Field K] [Finite K] [CharP K 3] (y : k[X] →+* K) (g : W K⸨X⸩),
      Piece.det g (P K y) = F K y (recMap K⸨X⸩ g)) :
    (quotient H M).realizes .zero F := by
  intro K _ _ _ y g
  rw [quotient,DetLine.mul_value,DetLine.inv_value,DetLine.ofLine_value,← H.expand_det h y g,
    Germ.det_cons,hm K y g,hd K y g,mul_inv_cancel_right]

end Change

/-- Proposition 11.5. The two lines are `quotient H M` and `quotient J N`.
The same T, H, J, M, N occur before every geometric point, arbitrary
affine parameter change and finite coefficient change in `Universal`.
`First` and `Second` retain the input lattices' compact cohomology
comparisons, the normalized Gaussian and the second integrand. -/
theorem proposition_11_5_geometric (ι : ℂ ≃+* PadicAlgCl ℓ) (D : Deformation k)
    (ν : ContinuousQuasiChar k⸨X⸩) :
    ∃ (T : Fixed k) (H J : Sheaf ι k) (M N : Line k),
      First D T H ∧ Second D ν T H J ∧
      FixedDet M T ∧ FixedDet N (fun K _ _ _ f => (twistFixed ν T K f).map Piece.fromZero) ∧
      Universal H M D.determinantFamily (D.m / 3) ∧ Universal J N (secondCharacters D ν) 0 ∧
      ∀ (K : Type) [Field K] [Finite K] [CharP K 3] (y : k[X] →+* K),
        LocalWeil.Irreducible K⸨X⸩ (D.fiber y).rep ∧
        (sigmaPiece D y).rank = 3 ∧ (sigmaPiece D y).ram = D.m ∧
        (twistedPiece D ν y).ram = D.S ν ∧
        (twistedPiece D ν y).fromZero.rank = 3 + D.S ν ∧
        sw (D.determinantFamily K y) ≤ D.m / 3 ∧
        QuasiCharTrivialOnUnitFiltration K⸨X⸩ (secondCharacters D ν K y) 1 := by
  obtain ⟨T,H,hH⟩ := Geometric.first D ι
  obtain ⟨J,hJ⟩ := Geometric.second D ν hH
  obtain ⟨M,hM⟩ := hH.2.1.line
  obtain ⟨N,hN⟩ := (hH.2.1.tensor ν).fromZero.line
  have bound (K : Type) [Field K] [Finite K] [CharP K 3] (y : k[X] →+* K) :
      sw (D.determinantFamily K y) ≤ D.m / 3 := by
    change sw (D.fiber y).det ≤ _
    have hb := sigma_det_lt _ _ _ _ (D.sw_inducing y) _ (D.fiber y).det_spec
    omega
  refine ⟨T,H,J,M,N,hH,hJ,hM,hN,Change.universal H M _ _ ?_ bound,
    Change.universal J N _ _ ?_ ?_,?_⟩
  · apply quotient_realizes H M T (fun _ _ _ _ y => sigmaPiece D y) _ hM hH.2.2.1
    intro K _ _ _ y g
    change determinantCharacter (D.fiber y).rep g = _
    rw [(D.fiber y).det_spec,lift_apply]
    rfl
  · apply quotient_realizes J N _ (fun _ _ _ _ y => (twistedPiece D ν y).fromZero) _ hN hJ.1
    intro K _ _ _ y g
    exact Piece.fromZero_det _ _ _ rfl
  · intro K _ _ _ y
    exact Nat.sub_le_iff_le_add.mpr
      (((canonicalLocalQuasiCharData _ (secondCharacters D ν K y)).trivialOnUnitFiltration_iff 1).mp
        (secondLine_tame _ _))
  intro K _ _ _ y
  exact ⟨(D.fiber y).irr,sigma_rank D y,sigma_ram D y,twisted_ram D ν y,
    (twisted_transform D ν y).1,bound _ y,secondLine_tame _ _⟩

/-- Specialize the same witnesses at the geometric generic point
Spec k(x)ᵃˡᵍ. Neither specialization uses a finite residue field. -/
theorem geometric_generic (ι : ℂ ≃+* PadicAlgCl ℓ) (D : Deformation k)
    (ν : ContinuousQuasiChar k⸨X⸩) :
    let η := (AffineEtale.genericPoint k[X]).map
    ∃ (T : Fixed k) (H J : Sheaf ι k) (M N : Line k),
      First D T H ∧ Second D ν T H J ∧
      Universal H M D.determinantFamily (D.m / 3) ∧ Universal J N (secondCharacters D ν) 0 ∧
      SwanLE (fibre (quotient H M) η) (D.m / 3) ∧ SwanLE (fibre (quotient J N) η) 0 := by
  intro η
  obtain ⟨T,H,J,M,N,hH,hJ,_,_,hu,hv,_⟩ := proposition_11_5_geometric ι D ν
  exact ⟨T,H,J,M,N,hH,hJ,hu,hv,hu.2.1 _ η,hv.2.1 _ η⟩

end
end GL3LLC.Fourier.Geometry.Adic

assert_no_sorry GL3LLC.Fourier.Geometry.Adic.proposition_11_5_geometric

open Lean in
run_cmd do
  let earlier ← collectAxioms ``GL3LLC.Fourier.Geometry.Adic.proposition_11_5
  let extra := ``GL3LLC.Fourier.Geometry.Adic.ClassicalInput.swan_open
  for n in [``GL3LLC.Fourier.Geometry.Adic.proposition_11_5_geometric,
            ``GL3LLC.Fourier.Geometry.Adic.geometric_generic] do
    let deps ← collectAxioms n
    unless deps.contains extra do throwError "Missing Swan input in {n}"
    for a in deps do
      unless a == extra || earlier.contains a do throwError "Unexpected input {a} in {n}"
