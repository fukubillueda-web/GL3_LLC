import GL3LLC.BoundaryCharacterAction
import GL3LLC.WeilConjugateInduction

/-!
# Regular characters and induction from a cyclic cubic extension

In the irreducible case, a translated inducing vector with the original
character gives a scalar endomorphism. Thus its translating element
belongs to the stabilizer. Conversely regularity rules out a character
extension to the ambient group. The orbit criterion for isomorphism
uses a nonzero coordinate of a transported inducing vector.
-/

open LanglandsFirstMainLemma

namespace GL3LLC

open CategoryTheory

namespace MonomialInduction.Frame

variable {G H X : Type} [Group G] [Group H] [Fintype X] [MulAction G X]
  (D : Frame G H X) (χ : H →* ℂˣ)

/-- In an irreducible induction every vector transforming by the original
character is a multiple of the inducing vector. -/
theorem eigenvector_scalar
    (hi : ∀ U : Submodule ℂ (D.rep χ),
      (∀ g v, v ∈ U → (D.rep χ).ρ g v ∈ U) → U = ⊥ ∨ U = ⊤)
    (v : D.rep χ) (hv : ∀ h, (D.rep χ).ρ (D.i h) v = (χ h : ℂ) • v) :
    ∃ a : ℂ, v = a • D.basis χ D.x := by
  letI : Nontrivial (D.rep χ) := ⟨⟨_,_,(D.basis χ).ne_zero D.x⟩⟩
  let T : Module.End ℂ (D.rep χ) := (D.basis χ).constr ℂ (fun y => (D.rep χ).ρ (D.s y) v)
  have hT (y : X) : T (D.basis χ y) = (D.rep χ).ρ (D.s y) v :=
    (D.basis χ).constr_basis _ _ _
  have hc (g : G) : T * (D.rep χ).ρ g = (D.rep χ).ρ g * T := by
    apply (D.basis χ).ext
    intro y
    rw [Module.End.mul_apply, Module.End.mul_apply, D.rep_basis, map_smul, hT, hT,
      ← Module.End.mul_apply ((D.rep χ).ρ g), ← map_mul, ← D.s_mul_i_cocycle, map_mul,
      Module.End.mul_apply, hv, map_smul]
  obtain ⟨a,ha⟩ := CyclicRestriction.scalar_of_commuting (D.rep χ) hi T hc
  have h := hT D.x
  rw [ha, LinearMap.smul_apply, Module.End.one_apply, D.hs0, map_one, Module.End.one_apply] at h
  exact ⟨a,h.symm⟩

/-- A conjugation stabilizing the character of an irreducible induction
must fix the inducing point. -/
theorem stabilizes_of_invariant
    (hi : ∀ U : Submodule ℂ (D.rep χ),
      (∀ g v, v ∈ U → (D.rep χ).ρ g v ∈ U) → U = ⊥ ∨ U = ⊤)
    (t : G) (e : H ≃* H) (he : ∀ h, D.i (e h) = t * D.i h * t⁻¹)
    (hinv : ∀ h, χ (e h) = χ h) : t ∈ D.i.range := by
  let v := (D.rep χ).ρ t⁻¹ (D.basis χ D.x)
  have hv (h : H) : (D.rep χ).ρ (D.i h) v = (χ h : ℂ) • v := by
    have heq : D.i h * t⁻¹ = t⁻¹ * D.i (e h) := by rw [he, ← mul_assoc, inv_mul_cancel_left]
    unfold v
    rw [← Module.End.mul_apply, ← map_mul, heq, map_mul, Module.End.mul_apply,
      D.rep_basis χ (D.i _), D.i_smul_x, D.cocycle_i_x, hinv, map_smul]
  obtain ⟨a,ha⟩ := D.eigenvector_scalar χ hi v hv
  by_contra h
  have hne : t⁻¹ • D.x ≠ D.x := by
    intro heq
    exact h (D.i.range.inv_mem_iff.mp ((D.stab _).mp heq))
  have hc := congrArg ((D.basis χ).coord (t⁻¹ • D.x)) ha
  have hn := (χ (D.cocycle t⁻¹ D.x)).ne_zero
  simp [v, Module.Basis.coord_apply, hne.symm, hn] at hc

/-- Some translate of a nonzero vector has a nonzero base coordinate. -/
theorem exists_translate_coord (v : D.rep χ) (hv : v ≠ 0) :
    ∃ t : G, D.baseCoord χ ((D.rep χ).ρ t v) ≠ 0 := by
  by_contra! h
  apply hv
  apply (D.basis χ).ext_elem
  intro y
  simpa only [D.baseCoord_rep_inv_s, Module.Basis.coord_apply, map_zero,
    Finsupp.zero_apply] using h (D.s y)⁻¹

end MonomialInduction.Frame

namespace LocalWeil

open MonomialInduction BoundaryCharacterAction CubicEmbeddingRepresentation CubicNormalOverfield
open scoped Classical CubicNormalOverfield

variable (F E : Type) [Field F] [Field E]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [ValuativeExtension F E] [Module.Finite F E] [IsGalois F E]

/-- A character with trivial stabilizer under Galois pullback. -/
def Regular (ξ : ContinuousQuasiChar E) : Prop :=
  ∀ g : E ≃ₐ[F] E, g ≠ 1 → pull g ξ ≠ ξ

private theorem lift_conjugate (ξ : ContinuousQuasiChar E) (t : W F) (h : W E) :
    lift E (pull (projection F E (galoisEmbedding F E) t) ξ) h =
      lift E ξ (conjugation F E t h) := by
  rw [conjugation_lift, lift_apply, pull_apply]

/-- Irreducibility forces regularity for induction from any finite Galois field. -/
theorem regular_of_irreducible_induced (ξ : ContinuousQuasiChar E)
    (hi : Irreducible F (induced F E ξ)) : Regular F E ξ := by
  intro g hg hfix
  obtain ⟨t,rfl⟩ := projection_surjective F E (galoisEmbedding F E) g
  have ht : t ∈ (inclusion F E).range :=
    (frame F E).stabilizes_of_invariant (lift E ξ) hi.1 t (conjugation F E t)
      (inclusion_conjugation F E t) (fun h => by rw [← lift_conjugate, hfix])
  rw [inclusion_range_eq_ker, MonoidHom.mem_ker] at ht
  exact hg ht

variable (hdeg : Module.finrank F E = 3)

include hdeg in
/-- The irreducible inductions in cyclic degree three are precisely
the inductions of regular characters. -/
theorem irreducible_induced_iff (ξ : ContinuousQuasiChar E) :
    Irreducible F (induced F E ξ) ↔ Regular F E ξ := by
  refine ⟨regular_of_irreducible_induced F E ξ, fun hr => ⟨?_, ?_⟩⟩
  · apply (frame F E).irreducible_of_no_extension (lift E ξ)
      (card_embeddings_eq_three F E (overfield F E) hdeg)
    intro φ hφ
    change φ.comp (inclusion F E) = lift E ξ at hφ
    letI : Nontrivial (E ≃ₐ[F] E) := Finite.one_lt_card_iff_nontrivial.mp (by
      rw [IsGalois.card_aut_eq_finrank, hdeg]; decide)
    obtain ⟨g,hg⟩ := exists_ne (1 : E ≃ₐ[F] E)
    obtain ⟨t,rfl⟩ := projection_surjective F E (galoisEmbedding F E) g
    apply hr _ hg
    apply lift_injective E
    apply MonoidHom.ext
    intro h
    rw [lift_conjugate, ← hφ, MonoidHom.comp_apply, MonoidHom.comp_apply,
      inclusion_conjugation, map_mul, map_mul, map_inv, mul_comm (φ t), mul_inv_cancel_right]
  · rw [induced_finrank, hdeg]
    decide

/-- A nonzero eigenvector on restriction, transported to a nonzero
base coordinate, recovers a conjugate of the inducing character. -/
private theorem character_of_eigenvector (ξ ζ : ContinuousQuasiChar E)
    (v : induced F E ξ) (hv : v ≠ 0)
    (he : ∀ h, (induced F E ξ).ρ (inclusion F E h) v = (lift E ζ h : ℂ) • v) :
    ∃ g : E ≃ₐ[F] E, ζ = pull g ξ := by
  unfold induced at v hv he
  let D := frame F E
  let R := (D.rep (lift E ξ)).ρ
  obtain ⟨t,ht⟩ := D.exists_translate_coord (lift E ξ) v hv
  refine ⟨projection F E (galoisEmbedding F E) t, lift_injective E (MonoidHom.ext ?_)⟩
  intro h
  rw [lift_conjugate]
  apply Units.ext
  apply mul_right_cancel₀ ht
  have hm : D.i (conjugation F E t h) * t = t * D.i h := by
    change inclusion F E _ * t = t * inclusion F E h
    rw [inclusion_conjugation, inv_mul_cancel_right]
  have h' : R (D.i h) v = (lift E ζ h : ℂ) • v := he h
  change _ * D.baseCoord _ (R t v) = _ * D.baseCoord _ (R t v)
  rw [← D.baseCoord_rep_i (lift E ξ) (conjugation F E t h) (R t v),
    ← Module.End.mul_apply, ← map_mul, hm, map_mul, Module.End.mul_apply, h',
    map_smul, map_smul, smul_eq_mul]

/-- Conjugate inducing characters give the same induction. The converse
also holds without imposing regularity or a bound on the degree. -/
theorem induced_iso_iff_of_galois (ξ ζ : ContinuousQuasiChar E) :
    Nonempty (induced F E ξ ≅ induced F E ζ) ↔ ∃ g : E ≃ₐ[F] E, ζ = pull g ξ := by
  constructor
  · rintro ⟨i⟩
    let e := FDRep.isoToLinearEquiv i.symm
    let D := frame F E
    let v : induced F E ζ := D.basis (lift E ζ) D.x
    have hv : v ≠ 0 := (D.basis (lift E ζ)).ne_zero D.x
    apply character_of_eigenvector F E ξ ζ (e v) (e.map_ne_zero_iff.mpr hv)
    intro h
    have h' : (induced F E ζ).ρ (inclusion F E h) v = (lift E ζ h : ℂ) • v := by
      change (D.rep _).ρ (D.i h) (D.basis _ D.x) = _
      rw [D.rep_basis, D.i_smul_x, D.cocycle_i_x]
      rfl
    rw [FDRep.Iso.conj_ρ i.symm]
    change e ((induced F E ζ).ρ _ (e.symm (e v))) = _
    rw [e.symm_apply_apply, h', map_smul]
  · rintro ⟨g,rfl⟩
    obtain ⟨t,rfl⟩ := projection_surjective F E (galoisEmbedding F E) g
    exact (induced_conjugate F E ξ _ t (lift_conjugate F E ξ t)).map Iso.symm

/-- Isomorphism classes for cyclic cubic induction are the Galois orbits. -/
theorem induced_iso_iff (_hdeg : Module.finrank F E = 3) (ξ ζ : ContinuousQuasiChar E) :
    Nonempty (induced F E ξ ≅ induced F E ζ) ↔ ∃ g : E ≃ₐ[F] E, ζ = pull g ξ :=
  induced_iso_iff_of_galois F E ξ ζ

section Twist

variable [IsTopologicalRing F] [IsModuleTopology F E]

/-- Norm pullback is invariant under every automorphism of the inducing field. -/
theorem pull_compNorm (g : E ≃ₐ[F] E) (ν : ContinuousQuasiChar F) :
    pull g (ν.compNorm : ContinuousQuasiChar E) = ν.compNorm := by
  apply ContinuousMonoidHom.ext
  intro u
  rw [pull_apply, ContinuousQuasiChar.compNorm_apply, ContinuousQuasiChar.compNorm_apply]
  exact congrArg ν (Units.ext (Algebra.norm_eq_of_algEquiv g (u:E)))

/-- A character twist from the ground field preserves regularity. -/
theorem regular_mul_compNorm_iff (ξ : ContinuousQuasiChar E) (ν : ContinuousQuasiChar F) :
    Regular F E (ξ * ν.compNorm) ↔ Regular F E ξ := by
  unfold Regular
  simp only [map_mul, pull_compNorm]
  constructor
  · intro h g hg he
    exact h g hg (congrArg (· * ν.compNorm) he)
  · intro h g hg he
    apply h g hg
    apply ContinuousMonoidHom.ext
    intro u
    exact mul_right_cancel (b := (ν.compNorm : ContinuousQuasiChar E) u)
      (DFunLike.congr_fun he u)

end Twist

end LocalWeil
end GL3LLC
