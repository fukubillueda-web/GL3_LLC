import GL3LLC.LocalRayFactors
import Mathlib.RingTheory.WittVector.Compare

/-!
# Identifying the eigensheaves in §10.2

In the idèle description, compare arbitrary ray lines with the three
local actions on roots. The proof checks independence of the integer
representing a Witt displacement, of the chosen Kummer root and of the
values of a ray presentation on polynomials which are not closed points.
-/
open LanglandsFirstMainLemma
open scoped Polynomial LaurentSeries GL3LLC.CloseFields Classical

namespace GL3LLC.Fourier.RayLine
open UniqueFactorizationMonoid LocalWeil HahnSeries LaurentConstants

noncomputable section

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Finite k] [CharP k p] {d : ℕ}

private theorem period {R : Type} [Field R] [CharP R p] {i j : ℕ}
    (h : (i : TruncatedWittVector p d R) = j) :
    Complex.exp (-(2 * Real.pi * Complex.I * i) / (p:ℂ)^d) =
      Complex.exp (-(2 * Real.pi * Complex.I * j) / (p:ℂ)^d) := by
  let f : ZMod p →+* R := ZMod.castHom (dvd_refl p) R
  have eq : (i : TruncatedWittVector p d (ZMod p)) = j := by
    ext1 a
    apply f.injective
    have hm (b : ℕ) : f ((b : TruncatedWittVector p d (ZMod p)).coeff a) =
        (b : TruncatedWittVector p d R).coeff a := by
      rw [← map_natCast (WittVector.truncate d (p := p) (R := ZMod p)),
        ← map_natCast (WittVector.truncate d (p := p) (R := R))]
      have hb := congrArg (fun x => (WittVector.truncate d x).coeff a)
        (map_natCast (WittVector.map (p := p) f) b)
      simpa only [WittVector.coeff_truncate,WittVector.map_coeff] using hb
    rw [hm,hm,h]
  letI := TruncatedWittVector.charP_zmod p d
  have hd : ((p^d : ℕ) : ℤ) ∣ (j : ℤ) - i := by
    rw [← CharP.intCast_eq_zero_iff (TruncatedWittVector p d (ZMod p)) (p^d),
      Int.cast_sub,Int.cast_natCast,Int.cast_natCast,eq,sub_self]
  obtain ⟨z,hz⟩ := hd
  have h' : (j:ℂ) - i = (p:ℂ)^d*z := by exact_mod_cast hz
  apply Complex.exp_eq_exp_iff_exists_int.mpr
  refine ⟨z,?_⟩
  have hp : (p:ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [show (j:ℂ) = _ from sub_eq_iff_eq_add.mp h']
  field_simp
  ring

/-- Two eigenspaces with the same Witt equation and the same character
on the translation group have the same local character. -/
theorem asw_unique {a : Fin (d+1) → k[X]} {χ ξ : ContinuousQuasiChar k⸨X⸩}
    (h : ASW p a χ) (h' : ASW p a ξ) : χ = ξ := by
  obtain ⟨y,hy⟩ := h.1
  apply DFunLike.ext
  intro u
  obtain ⟨g,rfl⟩ := (reciprocity k⸨X⸩).1 u
  obtain ⟨z,hz,he⟩ := h.2 y hy g
  obtain ⟨w,hw,hf⟩ := h'.2 y hy g
  apply Units.ext
  rw [he,hf]
  exact period (hz.symm.trans hw)

variable (χ : ContinuousQuasiChar k⸨X⸩)

def KummerAction (B : RayLine k) : Prop :=
  ∀ y : AlgebraicClosure k⸨X⸩, y ^ (Nat.card k - 1) = algebraMap _ _ (signed k : k⸨X⸩) →
    ∀ g : W k⸨X⸩, ∃ b : kˣ, g.val y = Cbar b * y ∧
      B.origin (recMap _ g) = (χ (constantUnit k b))⁻¹

theorem kummer_unique (B : RayLine k) (h : KummerAction χ B) : B.origin = kummerPart χ := by
  obtain ⟨y,hy⟩ := (tame_reciprocity (signed k)).1
  have hy' : y ≠ 0 := by
    intro he
    have hn : Nat.card k - 1 ≠ 0 := by have := Finite.one_lt_card (α := k); omega
    rw [he, zero_pow hn] at hy
    exact (signed k).ne_zero ((algebraMap k⸨X⸩ (AlgebraicClosure k⸨X⸩)).injective
      (hy.symm.trans (map_zero _).symm))
  apply DFunLike.ext
  intro u
  obtain ⟨g,rfl⟩ := (reciprocity k⸨X⸩).1 u
  obtain ⟨b,hb,he⟩ := h y hy g
  obtain ⟨c,hc,hf⟩ := signed_action χ y hy g
  have e : constantUnit k b = constantUnit k c := Units.ext
    ((algebraMap k⸨X⸩ (AlgebraicClosure k⸨X⸩)).injective (mul_right_cancel₀ hy' (hb.symm.trans hc)))
  rw [he,hf,e]

theorem angular_formula (A : RayLine k) (u : kˣ) :
    A.angular u = (A.origin (constantUnit k u))⁻¹ := by
  have hu : IsUnit (Polynomial.C u.val) := Polynomial.isUnit_C.mpr u.isUnit
  have h := A.principal _ hu.ne_zero
  simp only [Polynomial.leadingCoeff_C,Units.mk0_val,polynomialUnit_C _ u.ne_zero,
    cycleProduct,criticalFactors,normalizedFactors_of_isUnit hu,Multiset.toFinset_zero,
    Finset.erase_empty,Finset.prod_empty,Polynomial.natDegree_C,pow_zero,mul_one] at h
  exact eq_inv_of_mul_eq_one_right h

theorem closed_formula (A : RayLine k) (P : k[X]) (hm : P.Monic) (hi : Irreducible P)
    (hx : P ≠ Polynomial.X) : A.point P = A.origin (parameterUnit k) ^ P.natDegree /
      A.origin (polynomialUnit P) := by
  have h := A.cycle_formula P hm
  have he : _root_.normalize P = P := (Polynomial.normalize_eq_self_iff_monic hi.ne_zero).mpr hm
  simpa [trace,cycleProduct,criticalFactors,criticalMultiplicity,normalizedFactors_irreducible hi,
    he, Finset.erase_eq_of_notMem (show Polynomial.X ∉ ({P} : Finset k[X]) by simp [Ne.symm hx])] using h

/-- Tensor factors specified before applying the principal-idèle formula.
The polar action uses the same equation as the one for the wild
character. The choice of an integer for each displacement may differ. -/
def Factors (p : ℕ) [Fact p.Prime] [CharP k p] (A B C : RayLine k) : Prop :=
  (∀ u : k⸨X⸩ˣ, A.origin u = χ (parameterUnit k) ^ (u:k⸨X⸩).order) ∧
  KummerAction χ B ∧
  ∃ (n : ℕ) (a : Fin (n+1) → k[X]), Reduced p a ∧ ASW p a (wildPart χ) ∧ ASW p a C.origin

theorem factors_exist (p : ℕ) [Fact p.Prime] [CharP k p] :
    ∃ A B C : RayLine k, Factors χ p A B C := by
  obtain ⟨n,a,ha,_,hw,_⟩ := polar_factor χ p
  refine ⟨extend (constPart χ),extend (kummerPart χ),extend (wildPart χ),?_,
    signed_action χ,n,a,ha,hw,hw⟩
  intro u
  change constPart χ u = _
  rw [constPart,tame_apply,MonoidHom.one_apply,mul_one]

/-- The two boundary characters and all closed-point values of the
tensor, with the multiplicities of every monic divisor retained. -/
theorem identify {A B C : RayLine k} (h : Factors χ p A B C) :
    let L := (A.tensor B).tensor C
    L.origin = χ ∧ L.scalar = χ (parameterUnit k) ∧
    (∀ u : kˣ, L.angular u = (χ (constantUnit k u))⁻¹) ∧
    (∀ P : k[X], P.Monic → Irreducible P → P ≠ Polynomial.X → L.point P = (extend χ).point P) ∧
    ∀ H : k[X], H.Monic → L.trace H = (extend χ).trace H := by
  intro L
  obtain ⟨hA,hB,n,a,_,hw,hC⟩ := h
  have ha : A.origin = constPart χ := by
    apply DFunLike.ext
    intro u
    rw [hA,constPart,tame_apply,MonoidHom.one_apply,mul_one]
  have he : L.origin = χ := by
    change A.origin * B.origin * C.origin = _
    rw [ha,kummer_unique χ B hB,asw_unique hC hw,composite]
  refine ⟨he,by rw [scalar_eq,he],fun u => by rw [angular_formula,he],?_,?_⟩
  · intro P hm hi hx
    rw [closed_formula L P hm hi hx,he]
    rfl
  · intro H hm
    rw [cycle_formula L H hm,cycle_formula _ H hm,he]
    rfl

end
end GL3LLC.Fourier.RayLine
