import GL3LLC.AffineCorestriction
import GL3LLC.LocalWeilInduction

/-!
# Local reciprocity for corestriction of a rank-one torsor

A closed vertical generic point has a field as its pullback cover.
Identify the sheets with the embeddings of that field. Lifting
a Weil loop between the selected sheets gives the same cocycle
as in the transfer formula for local reciprocity.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.AffineEtale

open FiniteGaloisRepresentations LocalWeil MonomialInduction CubicEmbeddingRepresentation CubicNormalOverfield
open Corestriction
open scoped Classical GL3LLC.CubicNormalOverfield GL3LLC.LocalWeil

noncomputable section

namespace LocalCover

variable {R : Type} [CommRing R] {A : Cover R}
  {F E : Type} [Field F] [Field E]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [ValuativeExtension F E] [Module.Finite F E] [Algebra.IsSeparable F E]
  (u : R →+* F) (v : A.S →+* E)
  (hv : ∀ r, v (algebraMap R A.S r) = algebraMap F E (u r))

def sheet (hv : ∀ r, v (algebraMap R A.S r) = algebraMap F E (u r))
    (y : Points F E) : Fiber (geometricPoint u) A where
  toRingHom := ((closureMap F E).toRingHom.comp y.toRingHom).comp v
  commutes' r := by
    change closureMap F E (y (v (algebraMap R A.S r))) = algebraMap F (AlgebraicClosure F) (u r)
    rw [hv,AlgHom.commutes,AlgHom.commutes]

theorem sheet_apply (y : Points F E) (a : A.S) :
    sheet u v hv y a = ((frame F E).s y).val (closureEquiv F E (algebraMap E _ (v a))) := by
  have h := base_projection F E ((frame F E).s y) (v a)
  change closureMap F E (((frame F E).s y • (frame F E).x) (v a)) = _ at h
  rw [(frame F E).hs] at h
  exact h

omit [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [ValuativeExtension F E] in
theorem sheet_smul (g : W F) (y : Points F E) :
    sheet u v hv (g • y) = (galoisLoop u g.val).app A (sheet u v hv y) := by
  apply AlgHom.ext
  intro a
  exact projection_apply F (overfield F E) (closureMap F E) g (y (v a))

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [ValuativeRel E]
  [TopologicalSpace E] [IsNonarchimedeanLocalField E] [ValuativeExtension F E] in
theorem bijective (hcard : Nat.card (Fiber (geometricPoint u) A) ≤ Module.finrank F E)
    (hgen : ∀ y z : Points F E, (∀ a : A.S, y (v a) = z (v a)) → y = z) :
    Function.Bijective (sheet u v hv) := by
  have hi : Function.Injective (sheet u v hv) := by
    intro y z h
    exact hgen y z fun a => (closureMap F E).injective (DFunLike.congr_fun h a)
  letI := Fintype.ofFinite (Fiber (geometricPoint u) A)
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨hi,
    le_antisymm (Fintype.card_le_of_injective _ hi) ?_⟩
  rw [Nat.card_eq_fintype_card] at hcard
  rw [card_embeddings_eq_finrank F E (overfield F E)]
  exact hcard

variable (e : Points F E ≃ Fiber (geometricPoint u) A)
    (he : ∀ y, e y = sheet u v hv y)

def toPoint (he : ∀ y, e y = sheet u v hv y) (b : Fiber (geometricPoint u) A) :
    (geometricPoint v).Ω ≃ₐ[A.S] (Fiber.point b).Ω :=
  { (closureEquiv F E).toRingEquiv.trans ((frame F E).s (e.symm b)).val.toRingEquiv with
    commutes' := by
      intro a
      change ((frame F E).s (e.symm b)).val (closureEquiv F E (algebraMap E _ (v a))) = b a
      rw [← sheet_apply u v hv,← he,Equiv.apply_symm_apply] }

def paths (he : ∀ y, e y = sheet u v hv y) {t : Point A.S} (p : Path t (geometricPoint v)) :
    Paths t (geometricPoint u) :=
  fun b => p.trans (Path.ofEquiv (toPoint u v hv e he b))

variable {t : Point A.S} (p : Path t (geometricPoint v))

theorem lifted (g : W F) (y : Points F E) :
    let b := e y
    let b' := (galoisLoop u g.val).app A b
    let r := paths u v hv e he p
    ((r b).trans (galoisPath u g.val b)).trans (r b').symm =
      Loop.transport p (galoisLoop v ((frame F E).cocycle g y).val) := by
  let b := e y
  let b' := (galoisLoop u g.val).app A b
  have hy : e.symm b' = g • y := by
    apply e.injective
    rw [Equiv.apply_symm_apply,he, sheet_smul,← he]
  apply Path.ext
  intro D d
  apply congrArg (p.app D).symm
  apply AlgHom.ext
  intro a
  let z := p.app D d a
  change (toPoint u v hv e he b').symm (g.val (toPoint u v hv e he b z)) =
    ((frame F E).cocycle g y).val z
  apply (toPoint u v hv e he b').injective
  rw [AlgEquiv.apply_symm_apply]
  change g.val (((frame F E).s (e.symm (e y))).val (closureEquiv F E z)) =
    ((frame F E).s (e.symm b')).val
      (closureEquiv F E (((frame F E).cocycle g y).val z))
  rw [hy,Equiv.symm_apply_apply,← inclusion_apply]
  exact (congrArg (fun w : W F => w.val (closureEquiv F E z))
    ((frame F E).s_mul_i_cocycle g y)).symm

variable {B : Type*} [CommGroup B] [TopologicalSpace B] [ContinuousMul B]
    {x : Point R} (χ : Character t B) (q : Paths t x)

include he in
theorem product (l : Path x (geometricPoint u)) (g : W F) :
    (χ.corestrict q).val (Loop.transport l (galoisLoop u g.val)) =
      ∏ y, χ.val (Loop.transport p (galoisLoop v ((frame F E).cocycle g y).val)) := by
  letI := Fintype.ofFinite (Fiber (geometricPoint u) A)
  rw [Character.corestrict_galois χ q u l (paths u v hv e he p) g.val]
  symm
  exact Fintype.prod_equiv e _ _ (fun y => congrArg χ.val (lifted u v hv e he p g y).symm)

include hv in
theorem reciprocity (l : Path x (geometricPoint u))
    (hcard : Nat.card (Fiber (geometricPoint u) A) ≤ Module.finrank F E)
    (hgen : ∀ y z : Points F E, (∀ a : A.S, y (v a) = z (v a)) → y = z)
    (f : Eˣ →* B) (hf : ∀ g : W E, χ.val (Loop.transport p (galoisLoop v g.val)) =
      f (recMap E g)) (g : W F) :
    (χ.corestrict q).val (Loop.transport l (galoisLoop u g.val)) =
      f (Units.map (algebraMap F E).toMonoidHom (recMap F g)) := by
  let j := Equiv.ofBijective _ (bijective u v hv hcard hgen)
  rw [product u v hv j (fun _ => rfl) p χ q l g,← recMap_transfer F E (frame F E) rfl,
    map_prod]
  exact Finset.prod_congr rfl (fun y _ => hf _)

end LocalCover
end
end GL3LLC.AffineEtale
