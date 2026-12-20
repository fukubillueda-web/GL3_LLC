import GL3LLC.LocalGJData

/-!
# The ordinary local Godement–Jacquet equation

The Laurent coefficients are the integrals on determinant valuations.
Specifying finite support at the level of these coefficients allows the
functional equation to be evaluated at arbitrary complex s without
asserting absolute convergence of both original integrals there.
-/

open LanglandsFirstMainLemma MeasureTheory

namespace GL3LLC.LocalUnram.GJ

open GodementJacquet RankThree
open scoped Classical

noncomputable section

variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

def piece (Φ : Mat F → ℂ) (f : Group3 F → ℂ) (d : ℤ) (g : Group3 F) : ℂ :=
  if ord F g.val.det = (d : WithTop ℤ) then Φ g.val * f g else 0

variable [MeasurableSpace (Group3 F)]

def coefficient (dg : Measure (Group3 F)) (Φ : Mat F → ℂ) (f : Group3 F → ℂ) (d : ℤ) : ℂ :=
  ∫ g, piece F Φ f d g ∂dg

def Laurent (dg : Measure (Group3 F)) (Φ : Mat F → ℂ) (f : Group3 F → ℂ) : Prop :=
  (∀ d, Integrable (piece F Φ f d) dg) ∧ (Function.support (coefficient F dg Φ f)).Finite

def evaluate (c : ℤ → ℂ) (z : ℂ) : ℂ :=
  ∑' d : ℤ, (residueCard F : ℂ) ^ (-(d:ℂ) * z) * c d

/-- Godement–Jacquet, *Zeta Functions of Simple Algebras*, Chapter I,
pp. 29–31, (3.1), (3.2), Theorem 3.3(1),(2),(4), and pp. 56 and 71,
Propositions 5.1(3) and 5.11. This is the local theorem for a single
coefficient of a supercuspidal representation of GL₃. Both L-factors
are one, so that Ξ is the shifted zeta polynomial. We express its
Laurent coefficients as integrals at fixed determinant valuation.
The same multiplicative measure is used for both polynomials. The
Fourier transform in (3.1) uses the positive trace and the additive
measure with inversion at zero. The original sign and shifts are
retained, with m = n = 3 and division algebra degree d = 1. -/
axiom theorem_3_3 [BorelSpace (Group3 F)] [MeasurableSpace (Mat F)] [BorelSpace (Mat F)]
    (A : Auto F) (ψ : LocalAddCharData F) :
    ∃ (μ : Measure (Mat F)) (dg : Measure (Group3 F)),
      μ.IsAddHaarMeasure ∧ dg.IsHaarMeasure ∧ SelfDual F ψ μ ∧
      ∀ (Φ : Mat F → ℂ) (f : Group3 F → ℂ),
        Schwartz F Φ → IsCoefficient F A.rep f →
        Laurent F dg Φ f ∧ Laurent F dg (fourier F ψ μ Φ) (fun g => f g⁻¹) ∧
        ∀ s : ℂ, evaluate F (coefficient F dg (fourier F ψ μ Φ) (fun g => f g⁻¹))
            ((1-s) + ((3:ℂ)-1)/2) =
          (-1:ℂ)^(3*((1:ℕ)-1)) * A.standardEpsilon ψ s *
            evaluate F (coefficient F dg Φ f) (s + ((3:ℂ)-1)/2)

section
variable {F} {dg : Measure (Group3 F)} {Φ : Mat F → ℂ} {f f' : Group3 F → ℂ}

private theorem summable_weight (H : Laurent F dg Φ f) (z : ℂ) :
    Summable (fun d : ℤ => (residueCard F : ℂ) ^ (-(d:ℂ) * z) * coefficient F dg Φ f d) :=
  summable_of_hasFiniteSupport (H.2.subset (Function.support_mul_subset_right _ _))

private theorem at_zero (dg : Measure (Group3 F)) (Φ : Mat F → ℂ) :
    Laurent F dg Φ 0 ∧ ∀ z, evaluate F (coefficient F dg Φ 0) z = 0 := by
  have he : coefficient F dg Φ 0 = 0 := by ext; simp [coefficient,piece]
  refine ⟨⟨fun d => ?_,by rw [he,Function.support_zero]; exact Set.finite_empty⟩,?_⟩
  · rw [show piece F Φ 0 d = fun _ => 0 by funext; simp [piece]]
    exact integrable_zero _ _ _
  · simp [he,evaluate]

private theorem at_add (H : Laurent F dg Φ f) (K : Laurent F dg Φ f') :
    Laurent F dg Φ (f+f') ∧ ∀ z, evaluate F (coefficient F dg Φ (f+f')) z =
      evaluate F (coefficient F dg Φ f) z + evaluate F (coefficient F dg Φ f') z := by
  have hp (d : ℤ) : piece F Φ (f+f') d = fun g => piece F Φ f d g + piece F Φ f' d g := by
    funext g
    simp only [piece,Pi.add_apply,mul_add]
    split <;> simp
  have he : coefficient F dg Φ (f+f') =
      fun d => coefficient F dg Φ f d + coefficient F dg Φ f' d := by
    funext d
    unfold coefficient
    rw [hp,integral_add (H.1 d) (K.1 d)]
  refine ⟨⟨fun d => ?_,?_⟩,?_⟩
  · rw [hp]
    exact (H.1 d).add (K.1 d)
  · rw [he]
    exact (H.2.union K.2).subset (Function.support_add _ _)
  · intro z
    simp only [he,evaluate,mul_add]
    exact (summable_weight H z).tsum_add (summable_weight K z)

private theorem at_smul (a : ℂ) (H : Laurent F dg Φ f) :
    Laurent F dg Φ (a • f) ∧ ∀ z, evaluate F (coefficient F dg Φ (a • f)) z =
      a * evaluate F (coefficient F dg Φ f) z := by
  have hp (d : ℤ) : piece F Φ (a • f) d = fun g => a * piece F Φ f d g := by
    funext g
    simp only [piece,Pi.smul_apply,smul_eq_mul]
    split <;> ring
  have he : coefficient F dg Φ (a • f) = fun d => a * coefficient F dg Φ f d := by
    funext d
    unfold coefficient
    rw [hp,integral_const_mul]
  refine ⟨⟨fun d => ?_,?_⟩,?_⟩
  · rw [hp]
    exact (H.1 d).const_mul _
  · rw [he]
    exact H.2.subset (Function.support_mul_subset_right (fun _ => a) _)
  · intro z
    rw [he,evaluate,evaluate,← tsum_mul_left]
    exact tsum_congr fun _ => mul_left_comm _ _ _

end

/-- Specialize the sign and shifts, then pass to finite linear
combinations. All additions of Laurent polynomials below use summability
from finite support of the coefficients. -/
theorem laurent_equation [BorelSpace (Group3 F)] [MeasurableSpace (Mat F)] [BorelSpace (Mat F)]
    (A : Auto F) (ψ : LocalAddCharData F) :
    ∃ (μ : Measure (Mat F)) (dg : Measure (Group3 F)),
      μ.IsAddHaarMeasure ∧ dg.IsHaarMeasure ∧ SelfDual F ψ μ ∧
      ∀ (Φ : Mat F → ℂ) (f : Group3 F → ℂ),
        Schwartz F Φ → f ∈ Submodule.span ℂ {u | IsCoefficient F A.rep u} →
        Laurent F dg Φ f → Laurent F dg (fourier F ψ μ Φ) (fun g => f g⁻¹) →
        ∀ s : ℂ, A.standardEpsilon ψ s * evaluate F (coefficient F dg Φ f) (s + 1) =
          evaluate F (coefficient F dg (fourier F ψ μ Φ) (fun g => f g⁻¹)) (2 - s) := by
  obtain ⟨μ,dg,hμ,hdg,hd,hfe⟩ := theorem_3_3 F A ψ
  refine ⟨μ,dg,hμ,hdg,hd,?_⟩
  intro Φ f hΦ hf h₁ h₂ s
  clear h₁ h₂
  let Ψ := fourier F ψ μ Φ
  let inv := fun (u : Group3 F → ℂ) (g : Group3 F) => u g⁻¹
  let Q := fun (u : Group3 F → ℂ) => Laurent F dg Φ u ∧ Laurent F dg Ψ (inv u) ∧
    A.standardEpsilon ψ s * evaluate F (coefficient F dg Φ u) (s + 1) =
      evaluate F (coefficient F dg Ψ (inv u)) (2 - s)
  suffices Q f from this.2.2
  induction hf using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨hp,hq,e⟩ := hfe Φ u hΦ hu
    refine ⟨hp,hq,?_⟩
    have e' := (e s).symm
    rw [show 1-s+((3:ℂ)-1)/2 = 2-s by ring,
      show s+((3:ℂ)-1)/2 = s+1 by ring] at e'
    simpa only [Nat.sub_self,mul_zero,pow_zero,one_mul] using e'
  | zero =>
    refine ⟨(at_zero dg Φ).1,(at_zero dg Ψ).1,?_⟩
    change _ * _ = evaluate F (coefficient F dg Ψ 0) _
    rw [(at_zero dg Φ).2,(at_zero dg Ψ).2,mul_zero]
  | add u v _ _ hu hv =>
    obtain ⟨h₁,h₂,e⟩ := hu
    obtain ⟨k₁,k₂,e'⟩ := hv
    refine ⟨(at_add h₁ k₁).1,(at_add h₂ k₂).1,?_⟩
    change _ * _ = evaluate F (coefficient F dg Ψ (inv u + inv v)) _
    rw [(at_add h₁ k₁).2,(at_add h₂ k₂).2,mul_add,e,e']
  | smul a u _ hu =>
    obtain ⟨h₁,h₂,e⟩ := hu
    refine ⟨(at_smul a h₁).1,(at_smul a h₂).1,?_⟩
    change _ * _ = evaluate F (coefficient F dg Ψ (a • inv u)) _
    rw [(at_smul a h₁).2,(at_smul a h₂).2,mul_left_comm,e]

omit [MeasurableSpace (Group3 F)] in
theorem piece_support (Φ : Mat F → ℂ) (f : Group3 F → ℂ) (d : ℤ) (g : Group3 F)
    (h : piece F Φ f d g ≠ 0) :
    ord F g.val.det = (d : WithTop ℤ) ∧ Φ g.val ≠ 0 ∧ f g ≠ 0 := by
  unfold piece at h
  split at h
  · exact ⟨by assumption,left_ne_zero_of_mul h,right_ne_zero_of_mul h⟩
  · contradiction

end
end GL3LLC.LocalUnram.GJ
