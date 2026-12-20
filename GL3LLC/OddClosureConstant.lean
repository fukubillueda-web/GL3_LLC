import GL3LLC.OddClosureDeterminant
import GL3LLC.OddGroupPairs
import GL3LLC.FourierThirteen
import GL3LLC.TameLambdaFourth

/-!
# Induction constants for extensions of odd normal-closure degree

The classical local duality law pairs the Artin constants. For the
permutation representation on embeddings the pairs exhaust all
nontrivial summands by the odd-order character calculation. We retain
the determinant on the Weil group in applying tame restriction.
-/

open LanglandsFirstMainLemma
open scoped LaurentSeries GL3LLC.CloseFields
namespace GL3LLC

open ClassicalArtinLocalConstants CubicInductionConstant CubicEmbeddingRepresentation
open CubicNormalOverfield FiniteGaloisRepresentations ArtinTraceCharacter
open scoped Classical CubicNormalOverfield

noncomputable section

variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

section Duality

variable (L : Type) [Field L] [Algebra F L] [Module.Finite F L] [IsGalois F L]

/-- Local duality at the center for finite-image representations,
with self-dual additive measure. Tate (3.4.4), (3.4.7), equivalently
Rohrlich (2.5). -/
axiom ClassicalArtinLocalConstants.rootNumber_dual
    (ψ : LocalAddCharData F) (V : FDRep ℂ (L ≃ₐ[F] L)) :
    rootNumber F L ψ V * rootNumber F L ψ (FDRep.of (Representation.dual V.ρ)) =
      reciprocityCharacter F L (determinantCharacter V) (-1)

theorem ArtinRankOne.odd_at_neg_one (ho : Odd (Module.finrank F L))
    (χ : (L ≃ₐ[F] L) →* ℂˣ) : reciprocityCharacter F L χ (-1) = 1 := by
  have hc : χ ^ Module.finrank F L = 1 := by
    ext g : 1
    rw [MonoidHom.pow_apply,← map_pow,← IsGalois.card_aut_eq_finrank F L,
      pow_card_eq_one',map_one,MonoidHom.one_apply]
  have h : reciprocityCharacter F L χ ^ Module.finrank F L = 1 := by
    rw [← map_pow,hc,map_one]
  have h' : reciprocityCharacter F L χ (-1) ^ Module.finrank F L = 1 := by
    simpa using DFunLike.congr_fun h (-1)
  have h2 : reciprocityCharacter F L χ (-1) ^ 2 = 1 := by
    rw [← map_pow,neg_sq,one_pow,map_one]
  obtain ⟨d,hd⟩ := ho
  rwa [hd,pow_succ,pow_mul,h2,one_pow,one_mul] at h'

theorem odd_permutation_constant (ho : Odd (Module.finrank F L))
    (ψ : LocalAddCharData F) (X : Type) [Fintype X] [MulAction (L ≃ₐ[F] L) X] :
    rootNumber F L ψ (permRep (L ≃ₐ[F] L) X) = 1 := by
  have hc : Odd (Nat.card (L ≃ₐ[F] L)) := by rwa [IsGalois.card_aut_eq_finrank]
  exact OddGroupPairs.eval_perm hc (rootNumber F L ψ)
    (fun V W i => rootNumber_iso F L ψ V W i.some)
    (rootNumber_sum F L ψ) (ArtinRankOne.rootNumber_line_one F L ψ)
    (fun V => (rootNumber_dual F L ψ V).trans (ArtinRankOne.odd_at_neg_one F L ho _)) X

end Duality

variable (T : Type) [Field T] [ValuativeRel T] [TopologicalSpace T]
  [IsNonarchimedeanLocalField T] [Algebra F T] [ValuativeExtension F T]
  [Module.Finite F T] [Algebra.IsSeparable F T]

theorem CubicInductionConstant.odd_closure
    (ho : Odd (Module.finrank F (overfield F T))) (ψ : LocalAddCharData F) :
    discriminantDet F T = 1 ∧ langlandsConstant F T ψ = 1 := by
  refine ⟨discriminantDet_eq_one_of_odd_overfield F T (overfield F T) ho
    (IsScalarTower.toAlgHom F T _),?_⟩
  rw [langlandsConstant,lambdaOver_eq_embeddings]
  exact odd_permutation_constant F (overfield F T) ho ψ (T →ₐ[F] overfield F T)

open LocalWeil

theorem LocalWeil.restriction_odd (ho : Odd (Module.finrank F (overfield F T)))
    (ht : ¬ residueCharacteristic F ∣ Module.finrank F T)
    (ψ : LocalAddCharData F) (V : FDRep ℂ (W F)) (hV : smooth F V)
    (hw : irreducibleOnWildInertia F V) (hr : 1 < Module.finrank ℂ V) (s : ℂ) :
    epsilon T (restrict F T V) (traceAddCharData F T ψ) s =
      epsilon F V ψ s ^ Module.finrank F T := by
  obtain ⟨hd,hl⟩ := odd_closure F T ho ψ
  obtain ⟨i⟩ := projection_formula F T V
  obtain ⟨g,hg⟩ := DeligneHenniart.tame_tensor F T ψ V hV hw.2
    (no_wild_fixed F V hw hr) (wild_fixes_points F T ht) s
  have hu := smooth_restrict F T V hV
  have h := epsilon_iso F _ _ (smooth_vectorInduced F T _ hu)
    (smooth_permutationTensor F T V hV) i ψ s
  rw [epsilon_vector_induced F T ψ _ hu,hg,determinant_induced,hd,hl] at h
  simpa using h

namespace Fourier.TamePower

variable (k : Type) [Field k] [CharP k 3] [Finite k]

local notation "T₁₃" => FieldExt k 13 (Nat.succ_pos 12)
local instance : Algebra.IsSeparable k⸨X⸩ T₁₃ := separable k 13 _ (by decide)

omit [Finite k] in
theorem odd_closure_thirteen : Odd (Module.finrank k⸨X⸩ (overfield k⸨X⸩ T₁₃)) := by
  obtain ⟨L,_,_,_,_,ho,⟨i⟩⟩ := exists_odd_galois k
  exact odd_finrank k⸨X⸩ T₁₃ L ho i

theorem thirteen_constants (ψ : LocalAddCharData k⸨X⸩) :
    discriminantDet k⸨X⸩ T₁₃ = 1 ∧ langlandsConstant k⸨X⸩ T₁₃ ψ = 1 :=
  odd_closure _ _ (odd_closure_thirteen k) ψ

theorem restriction_thirteen (ψ : LocalAddCharData k⸨X⸩)
    (V : FDRep ℂ (W k⸨X⸩)) (hV : smooth k⸨X⸩ V)
    (hw : irreducibleOnWildInertia k⸨X⸩ V) (hr : 1 < Module.finrank ℂ V) (s : ℂ) :
    epsilon T₁₃ (restrict k⸨X⸩ T₁₃ V) (traceAddCharData k⸨X⸩ T₁₃ ψ) s =
      epsilon k⸨X⸩ V ψ s ^ 13 := by
  have ht : ¬ residueCharacteristic k⸨X⸩ ∣ Module.finrank k⸨X⸩ T₁₃ := by
    rw [degree, show residueCharacteristic k⸨X⸩ = 3 from ringChar.eq _ 3]
    decide
  simpa only [degree] using restriction_odd k⸨X⸩ T₁₃ (odd_closure_thirteen k) ht ψ V hV hw hr s


local notation "T₄" => FieldExt k 4 (Nat.succ_pos 3)
local instance : Algebra.IsSeparable k⸨X⸩ T₄ := separable k 4 _ (by decide)

theorem restriction_four (V : FDRep ℂ (W k⸨X⸩)) (hV : smooth k⸨X⸩ V)
    (hw : irreducibleOnWildInertia k⸨X⸩ V) (hr : 1 < Module.finrank ℂ V) (s : ℂ) :
    epsilon T₄ (restrict k⸨X⸩ T₄ V) (traceAddCharData k⸨X⸩ T₄ (laurentPsi k)) s ^ 4 =
      epsilon k⸨X⸩ V (laurentPsi k) s ^ 16 := by
  have ht : ¬ 3 ∣ Module.finrank k⸨X⸩ T₄ := by rw [degree]; decide
  have h := restriction_fourth k⸨X⸩ T₄ (ringChar.eq _ 3) ht (laurentPsi k)
    (laurentPsi_conductor k) V hV hw hr s
  rwa [degree,← pow_mul] at h

omit [CharP k 3] in
theorem pull_injective (χ η : ContinuousQuasiChar k⸨X⸩)
    (h₄ : pull k 4 (Nat.succ_pos 3) χ = pull k 4 (Nat.succ_pos 3) η)
    (h₁₃ : pull k 13 (Nat.succ_pos 12) χ = pull k 13 (Nat.succ_pos 12) η) :
    χ = η := by
  apply ContinuousMonoidHom.ext
  intro g
  have hp (a : ℕ) (ha : 0 < a) (h : pull k a ha χ = pull k a ha η) :
      χ g ^ a = η g ^ a := by
    let E := FieldExt k a ha
    let t := Units.map (algebraMap k⸨X⸩ E).toMonoidHom g
    have he := DFunLike.congr_fun h t
    have hn : normUnits k⸨X⸩ E t = g ^ a := by
      apply Units.ext
      rw [Units.val_pow_eq_pow_val,coe_normUnits]
      exact (Algebra.norm_algebraMap (R := k⸨X⸩) (S := E) (g:k⸨X⸩)).trans (by rw [degree])
    change χ (normUnits k⸨X⸩ E t) = η (normUnits k⸨X⸩ E t) at he
    rwa [hn,map_pow,map_pow] at he
  have h := hp 13 (Nat.succ_pos 12) h₁₃
  rw [show 13 = 4*3+1 by decide,pow_succ (χ g) (4*3),pow_succ (η g) (4*3),
    pow_mul,pow_mul,hp 4 (Nat.succ_pos 3) h₄] at h
  exact mul_left_cancel h

/-- The powers 13 and 16 detect equality of the nonzero local factors. -/
theorem local_constant_injective {x y : ℂ} (hy : y ≠ 0)
    (h₁₃ : x ^ 13 = y ^ 13) (h₁₆ : x ^ 16 = y ^ 16) : x = y := by
  have h : x ^ (16*4+1) = y ^ (16*4+1) := by
    rw [show 16*4+1 = 13*5 by decide,pow_mul,pow_mul,h₁₃]
  rw [pow_succ x (16*4),pow_succ y (16*4),pow_mul,pow_mul,h₁₆] at h
  exact mul_left_cancel₀ (pow_ne_zero _ (pow_ne_zero _ hy)) h

end Fourier.TamePower
end
end GL3LLC
