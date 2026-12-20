import GL3LLC.FourierCoefficientStalk
import GL3LLC.FourierCoefficientReduction

open LanglandsFirstMainLemma
open scoped LaurentSeries Polynomial GL3LLC.CloseFields GL3LLC.Fourier TensorProduct

namespace GL3LLC.Fourier.Geometry
open AffineEtale LocalWeil MinimalComplex
noncomputable section

variable {K : Type} [Field K] [Finite K] [CharP K 3]

section Congruence
variable (ι : ℂ ≃+* PadicAlgCl 2) (d : ℕ)

private theorem cube_kernel (z : ℂˣ) (hz : z ^ 3 = 1) (h : reduce ι d z = 1) : z = 1 := by
  have h₂ := (reduce_one_iff ι d (z ^ 2)).mp (by rw [map_pow,h,one_pow])
  rw [Units.val_pow_eq_pow_val,map_pow] at h₂
  have h₁ := (reduce_one_iff ι d z).mp h
  let x := ι (z : ℂ)
  have hc : x ^ 3 = 1 := by
    rw [show x = ι (z:ℂ) from rfl,← map_pow,← Units.val_pow_eq_pow_val,hz,Units.val_one,map_one]
  have hu : ‖(3 : PadicAlgCl 2)‖ = 1 := by
    have hh : ‖((3:ℕ) : ℚ_[2])‖ = 1 := Padic.norm_natCast_eq_one_iff.mpr (by decide)
    rw [← PadicAlgCl.norm_extends 2] at hh
    simpa only [map_natCast,Nat.cast_ofNat,map_ofNat] using hh
  have hlt : ‖(x ^ 2 - 1) + (x - 1)‖ < 1 :=
    ((PadicAlgCl.isNonarchimedean 2) _ _).trans_lt
      ((max_lt h₂ h₁).trans_le (pow_le_one₀ (by norm_num) (by norm_num)))
  have hm : (x - 1) * (x ^ 2 + x + 1) = 0 := by
    linear_combination hc
  rcases mul_eq_zero.mp hm with he|he
  · apply Units.ext
    apply ι.injective
    rw [Units.val_one,map_one]
    exact sub_eq_zero.mp he
  · rw [show (x ^ 2 - 1) + (x - 1) = -3 by linear_combination he,norm_neg,hu] at hlt
    exact (lt_irrefl _ hlt).elim

theorem three_power_kernel (z : ℂˣ) (n : ℕ) (hz : z ^ (3 ^ n) = 1) :
    reduce ι d z = 1 ↔ z = 1 := by
  refine ⟨fun h => ?_, fun h => by rw [h,map_one]⟩
  induction n with
  | zero => simpa using hz
  | succ n ih =>
    rw [pow_succ,pow_mul] at hz
    exact ih (cube_kernel ι d _ hz (by rw [map_pow,h,one_pow]))

local notation "F" => K⸨X⸩
/-- The actual discrete reductions used in specialization preserve the
wild kernel of every line, at every precision. -/
theorem reduce_wild (χ : LocalQuasiCharData F) (g : wildInertia F) :
    reduce ι d (lift F χ.character (wildMap F g)) = 1 ↔
      lift F χ.character (wildMap F g) = 1 := by
  obtain ⟨S,hS⟩ := smooth_lift F χ.character
  obtain ⟨n,hn⟩ := wild_power_small F g S
  rw [show residueCharacteristic F = 3 from ringChar.eq _ 3] at hn
  exact three_power_kernel ι d _ n (by rw [← map_pow,hS _ hn])

theorem reduce_swan (χ : LocalQuasiCharData F) (n j : ℕ) (hn : 0 < n) (hj : 0 < j) :
    (∀ g ∈ upperSet F ((j:ℝ) / n), reduce ι d (lift F χ.character g) = 1) ↔
      n * (χ.conductor - 1) < j := by
  rw [← upper_line F χ n j hn hj]
  refine ⟨fun h g hg => ?_,fun h g hg => by rw [h g hg,map_one]⟩
  obtain ⟨v,rfl⟩ := upper_mem_wild F (by positivity) g hg
  exact (reduce_wild ι d χ v).mp (h _ hg)

/-- In terms of the least integer after which the upper action is
trivial, the reduced line has the same Swan conductor. -/
theorem reduce_preserves_swan (χ : LocalQuasiCharData F) :
    IsLeast {b : ℕ | ∀ g ∈ upperSet F (↑(b+1:ℕ) : ℝ), reduce ι d (lift F χ.character g) = 1}
      (swan F (FiniteGaloisRepresentations.lineRep (lift F χ.character))) := by
  have criterion (b : ℕ) :
      (∀ g ∈ upperSet F (↑(b+1:ℕ) : ℝ), reduce ι d (lift F χ.character g) = 1) ↔
        χ.conductor - 1 ≤ b := by
    simpa only [Nat.cast_one,div_one,one_mul,Nat.lt_succ_iff] using
      (reduce_swan ι d χ 1 (b+1) Nat.one_pos (Nat.succ_pos b))
  rw [line_swan F χ]
  exact ⟨(criterion _).mpr le_rfl, fun b h => (criterion b).mp h⟩
end Congruence
section Reduction
variable {O R : Type} [CommRing O] [CommRing R] [Nontrivial R]
    (i : O →+* ℂ) (hi : Function.Injective i) (hu : IsUnit (3:O)) (r : O →+* R)

include i hi hu in
/-- Reduction to any nonzero coefficient ring detects triviality
of three-power roots of unity. -/
theorem reduce_three_power {x : O} {n : ℕ} (hx : x ^ (3 ^ n) = 1) :
    r x = 1 ↔ x = 1 := by
  refine ⟨fun h => ?_,fun h => by rw [h,map_one]⟩
  have hsum : r (∑ j ∈ Finset.range (3 ^ n), x ^ j) ≠ 0 := by
    have hz := ((hu.pow n).map r).ne_zero
    rw [map_pow,map_ofNat] at hz
    simpa [map_sum,h] using hz
  apply hi
  rw [map_one,← sub_eq_zero]
  have he := congrArg i (geom_sum_mul x (3 ^ n))
  rw [hx,sub_self,map_zero,map_mul,map_sub,map_one] at he
  exact (mul_eq_zero.mp he).resolve_left (by
    intro hh
    exact hsum ((congrArg r (hi (hh.trans (map_zero i).symm))).trans (map_zero r)))

local notation "F" => K⸨X⸩
include hi hu in
theorem wild_character_reduction (χ : LocalQuasiCharData F) (ρ : wildInertia F →* Oˣ)
    (hρ : ∀ g, i (ρ g) = (lift F χ.character (wildMap F g) : ℂ)) (g : wildInertia F) :
    r (ρ g) = 1 ↔ lift F χ.character (wildMap F g) = 1 := by
  obtain ⟨S,hS⟩ := smooth_lift F χ.character
  obtain ⟨n,hn⟩ := wild_power_small F g S
  rw [show residueCharacteristic F = 3 from ringChar.eq _ 3] at hn
  have hpow : (ρ g : O) ^ (3 ^ n) = 1 := by
    apply hi
    rw [map_pow,hρ,← Units.val_pow_eq_pow_val,← map_pow,hS _ hn,map_one]
    rfl
  rw [reduce_three_power i hi hu r hpow, ← hi.eq_iff,hρ,map_one]
  exact ⟨fun e => Units.ext e, fun e => congrArg Units.val e⟩

include hi hu in
/-- All positive upper jumps of the wild character survive reduction.
The integer on the right is precisely the Swan conductor of the line. -/
theorem wild_swan_reduction (χ : LocalQuasiCharData F) (ρ : wildInertia F →* Oˣ)
    (hρ : ∀ g, i (ρ g) = (lift F χ.character (wildMap F g) : ℂ)) (n j : ℕ) (hn : 0 < n) (hj : 0 < j) :
    (∀ g : wildInertia F, wildMap F g ∈ upperSet F ((j:ℝ) / n) → r (ρ g) = 1) ↔
      n * (χ.conductor - 1) < j := by
  rw [← upper_line F χ n j hn hj]
  constructor
  · intro h g hg
    obtain ⟨v,rfl⟩ := upper_mem_wild F (by positivity) g hg
    exact (wild_character_reduction i hi hu r χ ρ hρ v).mp (h v hg)
  · intro h g hg
    exact (wild_character_reduction i hi hu r χ ρ hρ g).mpr (h _ hg)
end Reduction

namespace CoefficientStalk
section Split
open LinearMap
variable {R : Type} [CommRing R] [IsLocalRing R]
  {A B C : Type} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup C] [Module R C] [Module.Finite R B] [Module.Finite R C] [Module.Free R C]

/-- Exactness modulo the maximal ideal gives a split injection of the
cokernel, so the same term is exact after arbitrary extension. -/
theorem vanishing (f : A →ₗ[R] B) (g : B →ₗ[R] C) (hfg : g ∘ₗ f = 0)
    (he : Function.Exact (f.lTensor (IsLocalRing.ResidueField R))
      (g.lTensor (IsLocalRing.ResidueField R)))
    (S : Type) [CommRing S] [Algebra R S] :
    Subsingleton (H1 (f.baseChange S) (g.baseChange S)) := by
  let q := f.range.mkQ
  let i := f.range.liftQ g (range_le_ker_iff.mpr hfg)
  have hi : i ∘ₗ q = g := Submodule.liftQ_mkQ _ _ _
  let k := IsLocalRing.ResidueField R
  have hinj : Function.Injective (i.lTensor k) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro y hy
    obtain ⟨x, rfl⟩ := LinearMap.lTensor_surjective k (Submodule.mkQ_surjective f.range) y
    change i.lTensor k (q.lTensor k x) = 0 at hy
    rw [← comp_apply, ← lTensor_comp, hi] at hy
    exact (lTensor_exact k f.exact_map_mkQ_range (Submodule.mkQ_surjective _)
      x).mpr ((he x).mp hy)
  obtain ⟨p, hp⟩ :=
    (IsLocalRing.split_injective_iff_lTensor_residueField_injective i).mpr hinj
  have hq : p ∘ₗ g = q := by rw [← hi,← comp_assoc,hp,id_comp]
  have hz (x : H1 (f.baseChange S) (g.baseChange S)) : x = 0 := by
    obtain ⟨⟨x,hx⟩,rfl⟩ := Submodule.Quotient.mk_surjective _ x
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    apply (lTensor_exact S f.exact_map_mkQ_range (Submodule.mkQ_surjective _) x).mp
    change q.baseChange S x = 0
    change g.baseChange S x = 0 at hx
    rw [← hq,baseChange_comp,comp_apply,hx,map_zero]
  exact ⟨fun a b => (hz a).trans (hz b).symm⟩

end Split

open Classical SGA
variable {k : Type} [Field k] [Finite k] [CharP k 3] {H : Sheaf coeff k} (A : Lattice H)
  {R : Type} [CommRing R] [Finite R] [IsLocalRing R]

/-- SGA 4 III XVII, Corollary 5.2.8.1, p. 63. The geometric fibers of
the compactifiable projection are curves and the coefficients are
torsion. The bound is uniform in the character and parameter. -/
axiom SGA.above_curve {k : Type} [Field k] [Finite k] [CharP k 3] {H : Sheaf coeff k}
    (A : Lattice H) (x : Point k) {S : Type} [CommRing S] [Finite S] (s : A.O →+* S)
    (i : ℕ) (hi : 2 < i) : Subsingleton (Hc A x s i)

/-- Concentration persists after any finite change of coefficients,
including a nonflat one. -/
theorem concentrated {B : Family k} {torus : Bool} (hi : H.expand .infinity B)
    (hw : WildOn B torus) (x : Point k) (hx : Domain torus x) (r : A.O →+* R)
    (S : Type) [CommRing S] [Finite S] [Algebra R S] (i : ℕ) (hne : i ≠ 1) :
    Subsingleton (Hc A x ((algebraMap R S).comp r) i) := by
  by_cases h : 2 < i
  · exact SGA.above_curve A x _ i h
  have hle : i ≤ 2 := le_of_not_gt h
  let F := IsLocalRing.ResidueField R
  letI : Finite F := Finite.of_surjective (IsLocalRing.residue R) IsLocalRing.residue_surjective
  let t := (algebraMap R F).comp r
  haveI hz : Subsingleton (Hc A x t i) := by
    rcases (show i = 0 ∨ i = 2 by omega) with rfl|rfl
    · exact SGA.sections A x t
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
def Relative (H : Sheaf coeff k) (torus : Bool) : Prop :=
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

variable (D : Deformation k) (ν : ContinuousQuasiChar k⸨X⸩)

theorem first_relative :
    ∃ T : Fixed k, TameFixed T (r D.m) ∧
      ∃ H : Sheaf coeff k, H.expand .zero (spread T) ∧
        H.expand .infinity (fun _ _ _ _ y => [sourcePiece D y]) ∧ Relative H false := by
  obtain ⟨T,ht,H,hz,hi,_⟩ := first D
  exact ⟨T,ht,H,hz,hi,relative hi (fun _ _ _ _ y s _ => first_wild D y s)⟩

theorem second_relative :
    ∃ (T : Fixed k) (C : Family k), TameFixed T (r D.m) ∧ Compatible T ∧ Tame C ∧
      ∃ H : Sheaf coeff k, H.expand .zero (secondInput D ν T) ∧
        H.expand .infinity C ∧ Relative H true := by
  obtain ⟨T,C,ht,hr,hc,H,hz,hi,_⟩ := second D ν
  exact ⟨T,C,ht,hr,hc,H,hz,hi,relative hi
    (fun _ _ _ _ y s hs => second_wild C hc y (Units.mk0 s (hs rfl)))⟩

end CoefficientStalk
end
end GL3LLC.Fourier.Geometry
