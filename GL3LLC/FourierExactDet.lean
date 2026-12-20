import GL3LLC.LocalWeilFiniteInertia
import GL3LLC.StandardWeilL
import Mathlib.Algebra.Exact.Basic

/-!
# Determinants along exact sequences of Weil representations

The ordinary determinant factors through the kernel and the quotient.
Averaging over the finite inertia image gives exactness after taking
invariants. Applying the determinant calculation there proves the product
formula for the inertia correction at an arbitrary Weil element.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.Fourier

open LocalWeil

noncomputable section

section Linear

variable {k : Type*} [Field k]
  {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
  [Module k A] [Module k B] [Module k C]

private theorem det_transport (e : A ≃ₗ[k] B) (a : Module.End k A) (b : Module.End k B)
    (h : ∀ x, e (a x) = b (e x)) : LinearMap.det a = LinearMap.det b := by
  rw [← LinearMap.det_conj a e]
  congr 1
  ext x
  change e (a (e.symm x)) = b x
  rw [h, e.apply_symm_apply]

/-- Determinants multiply for compatible endomorphisms of a short exact sequence. -/
theorem exact_det [FiniteDimensional k B] (i : A →ₗ[k] B) (p : B →ₗ[k] C)
    (hi : Function.Injective i) (he : Function.Exact i p) (hp : Function.Surjective p)
    (a : Module.End k A) (b : Module.End k B) (c : Module.End k C)
    (hbi : b.comp i = i.comp a) (hcp : c.comp p = p.comp b) :
    LinearMap.det b = LinearMap.det a * LinearMap.det c := by
  let j := i.codRestrict p.ker (fun x => he.apply_apply_eq_zero x)
  have hj : Function.Bijective j := by
    constructor
    · exact fun _ _ h => hi (congrArg Subtype.val h)
    · intro y
      obtain ⟨x, hx⟩ := (he y.val).mp y.property
      exact ⟨x, Subtype.ext hx⟩
  have hc (x : B) : c (p x) = p (b x) := LinearMap.congr_fun hcp x
  have hker : p.ker ≤ p.ker.comap b := by
    intro x hx
    change p (b x) = 0
    rw [← hc, show p x = 0 from hx, map_zero]
  rw [LinearMap.det_eq_det_mul_det p.ker b hker]
  congr 1
  · symm
    apply det_transport (LinearEquiv.ofBijective j hj)
    intro x
    exact Subtype.ext (LinearMap.congr_fun hbi x).symm
  · apply det_transport (p.quotKerEquivOfSurjective hp)
    intro y
    obtain ⟨x, rfl⟩ := p.ker.mkQ_surjective y
    exact (hc x).symm

end Linear

variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

section Maps

variable (B C : FDRep ℂ (W F))
    (p : B →ₗ[ℂ] C) (qp : ∀ g, (C.ρ g).comp p = p.comp (B.ρ g))

/-- The restriction of an intertwining map to the inertia invariants. -/
def inertiaMap : inertiaFixed F B →ₗ[ℂ] inertiaFixed F C :=
  p.restrict (by
    intro x hx
    apply (mem_inertiaFixed F C _).mpr
    intro g hg
    exact (LinearMap.congr_fun (qp g) x).trans
      (congrArg p ((mem_inertiaFixed F B _).mp hx g hg)))

@[simp] theorem inertiaMap_apply (x : inertiaFixed F B) :
    (inertiaMap F B C p qp x).val = p x.val := rfl

theorem inertiaMap_comm (g : W F) :
    (inertiaFixedAction F C g).comp (inertiaMap F B C p qp) =
      (inertiaMap F B C p qp).comp (inertiaFixedAction F B g) := by
  apply LinearMap.ext
  intro x
  exact Subtype.ext (LinearMap.congr_fun (qp g) x.val)

/-- Average an arbitrary lift over the finite inertia image in the middle
representation. Frobenius can act with infinite order. -/
theorem inertiaMap_surjective (hB : smooth F B) (hp : Function.Surjective p) :
    Function.Surjective (inertiaMap F B C p qp) := by
  classical
  let H := (inertia F).map B.ρ.toHomUnits
  have hfin : Set.Finite (H : Set (Module.End ℂ B)ˣ) := by
    refine Set.Finite.of_injOn (f := Units.val) ?_ Units.val_injective.injOn
      (finite_inertia_image F B hB)
    rintro _ ⟨g, hg, rfl⟩
    exact ⟨g, hg, rfl⟩
  letI : Fintype H := hfin.fintype
  let R : H →* Module.End ℂ B := (Units.coeHom _).comp H.subtype
  intro y
  obtain ⟨x, hx⟩ := hp y.val
  let z : B := ∑ r : H, R r x
  have hz : z ∈ inertiaFixed F B := by
    apply (mem_inertiaFixed F B z).mpr
    intro g hg
    let t : H := ⟨B.ρ.toHomUnits g, Subgroup.mem_map.mpr ⟨g, hg, rfl⟩⟩
    change R t (∑ r : H, R r x) = ∑ r : H, R r x
    rw [map_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft t) _ _ fun r => ?_
    change R t (R r x) = R (t * r) x
    rw [map_mul, Module.End.mul_apply]
  have hfix (r : H) : p (R r x) = y.val := by
    obtain ⟨g, hg, he⟩ := Subgroup.mem_map.mp r.property
    change p (r.val.val x) = y.val
    rw [← he]
    have hgp : C.ρ g (p x) = p (B.ρ g x) := LinearMap.congr_fun (qp g) x
    change p (B.ρ g x) = y.val
    rw [← hgp, hx]
    exact (mem_inertiaFixed F C _).mp y.property g hg
  have hc : (Fintype.card H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  refine ⟨⟨(Fintype.card H : ℂ)⁻¹ • z, (inertiaFixed F B).smul_mem _ hz⟩, ?_⟩
  apply Subtype.ext
  change p ((Fintype.card H : ℂ)⁻¹ • z) = y.val
  simp only [map_smul, z, map_sum, hfix, Finset.sum_const, Finset.card_univ,
    ← Nat.cast_smul_eq_nsmul ℂ, inv_smul_smul₀ hc]

end Maps

variable (A B C : FDRep ℂ (W F)) (hB : smooth F B) (i : A →ₗ[ℂ] B) (p : B →ₗ[ℂ] C)
  (hi : Function.Injective i) (he : Function.Exact i p) (hp : Function.Surjective p)
  (qi : ∀ g, (B.ρ g).comp i = i.comp (A.ρ g))
  (qp : ∀ g, (C.ρ g).comp p = p.comp (B.ρ g))

include hB hi he hp

/-- Taking inertia invariants preserves short exact sequences with smooth middle term. -/
theorem inertiaFixed_exact :
    Function.Injective (inertiaMap F A B i qi) ∧
      Function.Exact (inertiaMap F A B i qi) (inertiaMap F B C p qp) ∧
      Function.Surjective (inertiaMap F B C p qp) := by
  refine ⟨fun _ _ h => Subtype.ext (hi (congrArg Subtype.val h)), ?_,
    inertiaMap_surjective F B C p qp hB hp⟩
  intro y
  constructor
  · intro hy
    obtain ⟨x, hx⟩ := (he y.val).mp (congrArg Subtype.val hy)
    have hfix : x ∈ inertiaFixed F A := by
      apply (mem_inertiaFixed F A x).mpr
      intro g hg
      apply hi
      have hgi : B.ρ g (i x) = i (A.ρ g x) := LinearMap.congr_fun (qi g) x
      rw [← hgi, hx]
      exact (mem_inertiaFixed F B _).mp y.property g hg
    exact ⟨⟨x, hfix⟩, Subtype.ext hx⟩
  · rintro ⟨x, rfl⟩
    exact Subtype.ext (he.apply_apply_eq_zero x.val)

include qi qp in
/-- Multiplicativity of the negative Frobenius determinant on inertia
invariants. The formula holds for every element of the Weil group. -/
theorem inertiaFixed_det (g : W F) :
    LinearMap.det (-inertiaFixedAction F B g) =
      LinearMap.det (-inertiaFixedAction F A g) * LinearMap.det (-inertiaFixedAction F C g) := by
  obtain ⟨hi', he', hp'⟩ := inertiaFixed_exact F A B C hB i p hi he hp qi qp
  refine exact_det _ _ hi' he' hp' _ _ _ ?_ ?_
  · rw [LinearMap.neg_comp, LinearMap.comp_neg, inertiaMap_comm]
  · rw [LinearMap.neg_comp, LinearMap.comp_neg, inertiaMap_comm]

end

end GL3LLC.Fourier
