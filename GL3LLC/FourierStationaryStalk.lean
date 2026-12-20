import GL3LLC.FourierOrbitAction
import GL3LLC.FourierIdentityCoordinate

open LanglandsFirstMainLemma
open scoped Polynomial LaurentSeries GL3LLC.CloseFields

namespace GL3LLC.Fourier.Stationary
open LocalWeil CubicInductionConstant Invariants PolynomialStalk LaurentEmbedding
noncomputable section

variable {k : Type} [Field k] [Finite k] {p : ℕ} [Fact p.Prime] [CharP k p]
  (ψ : FiniteAddChar (ZMod p)) (hψ : ψ ≠ 1)

/-- A lift of the first principal unit in the reciprocal coordinate. -/
def Test.element (k : Type) [Field k] [Finite k] : Test → W k⸨X⸩
  | .frobenius => atParameter k
  | .inertia => ((reciprocity k⸨X⸩).1 (polynomialUnit (Polynomial.X + 1))).choose

theorem inertia_rec :
    recMap k⸨X⸩ (Test.element k .inertia) = polynomialUnit (Polynomial.X + 1) :=
  ((reciprocity k⸨X⸩).1 (polynomialUnit (Polynomial.X + 1))).choose_spec

variable (f : k[X]) (h0 : f.coeff 0 = 0) (hn : 0 < f.natDegree)
  (hp : ¬ ringChar k ∣ f.natDegree)

omit [Finite k] in
include h0 hn in
theorem originPos : 0 < (polynomialEval k f).order :=
  polynomialEval_order_pos f (Polynomial.ne_zero_of_natDegree_gt hn) h0

omit [Finite k] in
include hn hp in
theorem originSep : LaurentSeries.derivative k (polynomialEval k f) ≠ 0 := by
  rw [polynomialEval_derivative]
  exact polynomialEval_ne_zero _ (critical_derivative_spec f _ hn rfl hp).1

def zeroBlock (hT : 0 < (polynomialEval k f).order)
    (hd : LaurentSeries.derivative k (polynomialEval k f) ≠ 0)
    (χ : LocalQuasiCharData k⸨X⸩) (t : Test) : ActionBlock :=
  .ofEnd ((FT ψ (substitutionObject (polynomialEval k f) hT hd χ)).ρ (Test.element k t))

namespace Geometric

/-- Geometric generic stalk at target infinity of the Fourier transform
of f_* j_! L[1], evaluated on the chosen Weil element. -/
axiom generic (ψ : FiniteAddChar (ZMod p)) (f : k[X]) (L : RayLine k) (t : Test) : ActionBlock

/-- The local vanishing cycles summand over one nonzero source point,
including translation by its image and induction from its residue field. -/
axiom branch (ψ : FiniteAddChar (ZMod p)) {f : k[X]} (P : Place f)
    (L : RayLine k) (t : Test) : ActionBlock

/-- Laumon 2.3.3.1(iii), on power traces. Finite proper base change
splits the fibers over the singular values into source branches.
At zero j_! has zero special stalk. The degree at infinity is prime to
the characteristic, so the tame summand there has no (∞,∞) cycles. -/
axiom stationary (ψ : FiniteAddChar (ZMod p)) (hψ : ψ ≠ 1)
    (f : k[X]) (h0 : f.coeff 0 = 0) (hn : 0 < f.natDegree)
    (hp : ¬ ringChar k ∣ f.natDegree)
    (hT : 0 < (polynomialEval k f).order)
    (hd : LaurentSeries.derivative k (polynomialEval k f) ≠ 0)
    (L : RayLine k) (χ : LocalQuasiCharData k⸨X⸩) (hχ : L.origin = χ.character)
    (t : Test) (n : ℕ) :
    (generic ψ f L t).moment n =
      (zeroBlock ψ f hT hd χ t).moment n +
        ∑ P : Place f, (branch ψ P L t).moment n

/-- The localization triangle at a finite branch. For the finite map
on traits, the punctured pushforward of the constant sheaf is the
permutation module, and the special fiber has one geometric point.
The same translated constant term occurs upon puncturing a smooth
constant line. An unramified twist acts only on the return map.
The two underlying descent actions are taken before this twist. -/
axiom localization (ψ : FiniteAddChar (ZMod p)) (hψ : ψ ≠ 1)
    (f : k[X]) (hd : Polynomial.derivative f ≠ 0) (P : Place f) :
    ∃ B : Place.Terms ψ P, ∀ (χ : LocalQuasiCharData k⸨X⸩) (t : Test) (n : ℕ),
      (branch ψ P (RayLine.extend χ.character) t).moment n +
        (Place.denominator B χ t).moment n = (Place.numerator B χ t).moment n

/-- Laumon 2.3.1.3(i), 2.3.2.1(iii), 2.4.3(ii) and global reciprocity
for the determinant line. The source is tame at infinity, hence the
transform is lisse on the torus and tame at target zero. In the
reciprocal variable its character is a ray line. The fiber at −1 is
given by compact base change and the projection formula. -/
axiom descent (ψ : FiniteAddChar (ZMod p)) (hψ : ψ ≠ 1) (f : k[X])
    (hn : 0 < f.natDegree) (hp : ¬ ringChar k ∣ f.natDegree) (L : RayLine k)
    (hv : Module.finrank ℂ ((PolynomialStalk.Classical.compact L (residuePsi k ψ) f).H 0) = 0 ∧
      Module.finrank ℂ ((PolynomialStalk.Classical.compact L (residuePsi k ψ) f).H 2) = 0) :
    ∃ M : RayLine k,
      (M.trace (Polynomial.X + 1) : ℂ) =
        LinearMap.det (PolynomialStalk.Classical.compact L (residuePsi k ψ) f).Fr.toLinearMap ∧
      ∀ t : Test, (M.origin (recMap k⸨X⸩ (Test.element k t)) : ℂ) = (generic ψ f L t).det

end Geometric

include hψ h0 hn hp in
theorem at_infinity :
    ∃ B : ∀ P : Place f, Place.Terms ψ P,
      ∀ (χ : LocalQuasiCharData k⸨X⸩) (t : Test),
      (Geometric.generic ψ f (RayLine.extend χ.character) t).det =
        (↑(determinantCharacter (FT ψ (substitutionObject (polynomialEval k f)
          (originPos f h0 hn) (originSep f hn hp) χ)) (Test.element k t) *
          ∏ P, Place.factor (B P) χ t) : ℂ) := by
  have hd := (critical_derivative_spec f _ hn rfl hp).1
  choose B hB using Geometric.localization ψ hψ f hd
  refine ⟨B, fun χ t => ?_⟩
  let L := RayLine.extend χ.character
  let Z := zeroBlock ψ f (originPos f h0 hn) (originSep f hn hp) χ t
  have hm := ActionBlock.det_eq_of_moments (Geometric.generic ψ f L t) Z
    (fun P => Place.denominator (B P) χ t) (fun P => Place.numerator (B P) χ t) (by
      intro n
      rw [Geometric.stationary ψ hψ f h0 hn hp (originPos f h0 hn) (originSep f hn hp)
        L χ rfl t n, add_assoc, ← Finset.sum_add_distrib]
      exact congrArg (_ + ·) (Finset.sum_congr rfl fun P _ => hB P χ t n))
  have hu : (∏ P, (Place.denominator (B P) χ t).det) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro P _
    exact (B P).const.invertible P.positive (Place.value P χ) t
  simp only [Units.val_mul, Units.coe_prod, Place.factor, Units.val_div_eq_div_val,
    Units.val_mk0, Finset.prod_div_distrib, ← mul_div_assoc]
  exact (eq_div_iff hu).mpr hm

include hψ h0 hn hp in
/-- Compute the value at −1 by the principal idèle of 1+1/y.
Inertia at target infinity need not be trivial on the translated
factors. Only its contribution from the origin is discarded here. -/
theorem minus_one :
    ∃ B : ∀ P : Place f, Place.Terms ψ P, ∀ χ : LocalQuasiCharData k⸨X⸩,
      PolynomialStalk.Q χ (residuePsi k ψ) f = substitutionD ψ (polynomialEval k f)
        (originPos f h0 hn) (originSep f hn hp) χ *
          (↑((∏ P, Place.factor (B P) χ .frobenius) /
             (∏ P, Place.factor (B P) χ .inertia)) : ℂ) := by
  obtain ⟨B,hB⟩ := at_infinity ψ hψ f h0 hn hp
  refine ⟨B, fun χ => ?_⟩
  let Ψ := residuePsi k ψ
  let L := RayLine.extend χ.character
  have hw : 0 < PolynomialStalk.Classical.asBreak Ψ f := by
    rw [PolynomialStalk.Classical.asBreak_eq Ψ (residuePsi_ne_one k ψ hψ) f hn hp]
    exact hn
  obtain ⟨M,hM,hr⟩ := Geometric.descent ψ hψ f hn hp L
    (PolynomialStalk.Classical.vanish L Ψ f hw)
  have he (t : Test) := Units.ext ((hr t).trans (hB χ t))
  have hf := he .frobenius
  have hi := he .inertia
  have hu : recMap k⸨X⸩ (Test.element k .inertia) ∈ unitFiltration k⸨X⸩ 1 := by
    rw [inertia_rec]
    exact RayLine.parameter_plus_one
  rw [det_tame ψ hψ _ _ hu,one_mul,inertia_rec] at hi
  rw [show Test.element k .frobenius = atParameter k from rfl, atParameter_rec] at hf
  have hm : (Polynomial.X + 1 : k[X]).Monic := by simpa using Polynomial.monic_X_add_C (1 : k)
  have hdeg : (Polynomial.X + 1 : k[X]).natDegree = 1 := by
    simpa using Polynomial.natDegree_X_add_C (1 : k)
  change LinearMap.det (PolynomialStalk.Classical.compact L Ψ f).Fr.toLinearMap = _
  rw [← hM, M.cycle_formula _ hm,hdeg,pow_one,hf,hi,mul_div_assoc,Units.val_mul,
    substitutionD_object ψ hψ]
  rfl

include hψ h0 hn hp in
theorem stationary_ratio (χ η : LocalQuasiCharData k⸨X⸩) :
    PolynomialStalk.Q χ (residuePsi k ψ) f / PolynomialStalk.Q η (residuePsi k ψ) f =
      substitutionD ψ (polynomialEval k f) (originPos f h0 hn) (originSep f hn hp) χ /
        substitutionD ψ (polynomialEval k f) (originPos f h0 hn) (originSep f hn hp) η *
      (criticalProduct (χ.character / η.character).toMonoidHom (Polynomial.derivative f) : ℂ) := by
  obtain ⟨B,H⟩ := minus_one ψ hψ f h0 hn hp
  have he : (∏ P, Place.factor (B P) χ .inertia) = ∏ P, Place.factor (B P) η .inertia :=
    Finset.prod_congr rfl fun P _ => Place.inertia _ χ η
  rw [H χ,H η,he,mul_div_mul_comm,← Units.val_div_eq_div_val,div_div_div_cancel_right,
    product_ratio ψ hψ B χ η]

include hψ in
theorem linear_stalk (χ : LocalQuasiCharData k⸨X⸩) :
    PolynomialStalk.Q χ (residuePsi k ψ) Polynomial.X = lineD ψ χ := by
  have hp : ¬ ringChar k ∣ (Polynomial.X : k[X]).natDegree := by
    rw [Polynomial.natDegree_X, ringChar.eq k p]
    exact (Fact.out : p.Prime).not_dvd_one
  obtain ⟨B,H⟩ := minus_one ψ hψ (Polynomial.X : k[X]) (by simp) (by simp) hp
  haveI : IsEmpty (Place (Polynomial.X : k[X])) := by
    constructor
    rintro ⟨P,hP⟩
    simp [criticalFactors] at hP
  rw [H χ,identity_coordinate ψ hψ]
  simp

include hψ in
theorem linear_bridge (χ : LocalQuasiCharData k⸨X⸩) :
    lineD ψ χ = (-1 : ℂ) ^ (χ.conductor-1+1) *
      numerical k⸨X⸩ (FiniteGaloisRepresentations.lineRep (lift _ χ.character))
        (dt k ψ hψ) (atParameter k) := by
  classical
  letI := Fintype.ofFinite k
  rw [← linear_stalk ψ hψ]
  exact PolynomialStalk.linear χ (residuePsi k ψ) (residuePsi_ne_one k ψ hψ)

end
end GL3LLC.Fourier.Stationary
