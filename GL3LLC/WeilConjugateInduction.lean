import GL3LLC.DeligneHenniartWeil
import GL3LLC.CyclicWeilQuotient

/-!
# Conjugation invariance of induction and Weil local factors

Right translation of the chosen coset representatives gives a permutation
of the points and an element of the stabilizer on each fiber. The resulting
change of coordinates intertwines induction of the conjugate with induction
of the original representation. The common induction constants then cancel.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.LocalWeil

open CategoryTheory MonomialInduction FiniteGaloisRepresentations ArtinTraceCharacter
open CubicInductionConstant
open scoped Classical CubicNormalOverfield

section Coordinates

variable {G H X : Type} [Group G] [Group H] [Fintype X] [MulAction G X]

private theorem conjugate_frame (D : Frame G H X) (t : G) (e : H ≃* H)
    (he : ∀ h, D.i (e h) = t * D.i h * t⁻¹) :
    ∃ (p : Equiv.Perm X) (k : X → H),
      (∀ g : G, ∀ y, g • p y = p (g • y)) ∧
      ∀ g : G, ∀ y, D.cocycle g (p y) * k y = k (g • y) * e (D.cocycle g y) := by
  let f (y : X) := D.s y • (t⁻¹ • D.x)
  have hconj (h : H) : D.i h * t⁻¹ = t⁻¹ * D.i (e h) := by
    rw [he, ← mul_assoc, inv_mul_cancel_left]
  have hf (g : G) (y : X) : g • f y = f (g • y) := by
    unfold f
    rw [← mul_smul, ← D.s_mul_i_cocycle, mul_smul, ← mul_smul (D.i _), hconj,
      mul_smul t⁻¹, D.i_smul_x]
  have hs : Function.Surjective f := by
    intro y
    refine ⟨D.s y • t • D.x, ?_⟩
    rw [← hf, ← hf, show f D.x = t⁻¹ • D.x by simp [f, D.hs0],
      smul_inv_smul, D.hs]
  let k (y : X) := D.cocycle (D.s y * t⁻¹) D.x
  have hk (y : X) : D.s (f y) * D.i (k y) = D.s y * t⁻¹ := by
    simpa only [k, f, mul_smul, D.hs0, mul_one] using D.s_mul_i_cocycle (D.s y * t⁻¹) D.x
  refine ⟨Equiv.ofBijective f (Finite.surjective_iff_bijective.mp hs), k, hf, ?_⟩
  intro g y
  change D.cocycle g (f y) * k y = _
  apply D.inj
  apply mul_left_cancel (a := D.s (f (g • y)))
  rw [map_mul, map_mul, ← mul_assoc, ← hf, D.s_mul_i_cocycle, mul_assoc, hk, hf,
    ← mul_assoc (D.s (f _)), hk, mul_assoc (D.s _), ← hconj, ← mul_assoc (D.s (g • y)),
    D.s_mul_i_cocycle, mul_assoc]

end Coordinates

variable (F T : Type) [Field F] [Field T]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel T] [TopologicalSpace T] [IsNonarchimedeanLocalField T]
  [Algebra F T] [ValuativeExtension F T] [Module.Finite F T] [IsGalois F T]

/-- Pull back a basic open subgroup along conjugation in the larger Weil group. -/
theorem smooth_conjugate (U : FDRep ℂ (W T)) (hU : smooth T U) (t : W F) :
    smooth T (resRep (conjugation F T t).toMonoidHom U) := by
  obtain ⟨S, hS⟩ := hU
  obtain ⟨A, hA⟩ := small_for_extension F T S
  let B := A.map (t⁻¹).val.toEquiv.toEmbedding
  refine ⟨B.map (closureEquiv F T).symm.toEquiv.toEmbedding, fun h hh => ?_⟩
  change U.ρ (conjugation F T t h) = 1
  apply hS
  have ht := small_conj F t⁻¹ (inclusion F T h) A (small_inclusion F T B h hh)
  rw [inv_inv, ← inclusion_conjugation F T t h] at ht
  exact (hA _ ht).2 _ rfl

/-- Induction of the conjugate is isomorphic to the original induction.
The map permutes the cosets and acts on each fiber by a stabilizer element. -/
theorem vectorInduced_conjugate (U : FDRep ℂ (W T)) (t : W F) :
    Nonempty (vectorInduced F T (resRep (conjugation F T t).toMonoidHom U) ≅
      vectorInduced F T U) := by
  let D := frame F T
  let e := conjugation F T t
  obtain ⟨p, k, hp, hk⟩ := conjugate_frame D t e (inclusion_conjugation F T t)
  let L : (Points F T → U) ≃ₗ[ℂ] (Points F T → U) :=
    { toFun := fun v z => U.ρ (k (p.symm z)) (v (p.symm z))
      invFun := fun w y => U.ρ (k y)⁻¹ (w (p y))
      map_add' := by intro v w; funext z; exact map_add _ _ _
      map_smul' := by intro c v; funext z; exact map_smul _ _ _
      left_inv := by
        intro v
        funext y
        dsimp only
        rw [p.symm_apply_apply, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel,
          map_one, Module.End.one_apply]
      right_inv := by
        intro w
        funext z
        dsimp only
        rw [p.apply_symm_apply, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel,
          map_one, Module.End.one_apply] }
  have hL (v : Points F T → U) (y : Points F T) :
      L v (p y) = U.ρ (k y) (v y) := by
    change U.ρ (k (p.symm (p y))) (v (p.symm (p y))) = _
    rw [p.symm_apply_apply]
  refine ⟨Action.mkIso L.toFGModuleCatIso (fun g => ?_)⟩
  ext : 1
  change L.toLinearMap.comp ((vectorInduced F T (resRep e.toMonoidHom U)).ρ g) =
    ((vectorInduced F T U).ρ g).comp L.toLinearMap
  apply LinearMap.ext
  intro v
  funext z
  obtain ⟨y, rfl⟩ := p.surjective z
  change L ((vectorInduced F T (resRep e.toMonoidHom U)).ρ g v) (p y) =
    (vectorInduced F T U).ρ g (L v) (p y)
  rw [hL, vectorInduced_apply, vectorInduced_apply, hp, hL]
  change U.ρ (k y) (U.ρ (e (D.cocycle g (g⁻¹ • y))) (v (g⁻¹ • y))) =
    U.ρ (D.cocycle g (p (g⁻¹ • y))) (U.ρ (k (g⁻¹ • y)) (v (g⁻¹ • y)))
  rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul,
    hk, smul_inv_smul]

theorem epsilon_conjugate (U : FDRep ℂ (W T)) (hU : smooth T U) (t : W F)
    (ψ : LocalAddCharData F) (s : ℂ) :
    epsilon T (resRep (conjugation F T t).toMonoidHom U) (traceAddCharData F T ψ) s =
      epsilon T U (traceAddCharData F T ψ) s := by
  obtain ⟨i⟩ := vectorInduced_conjugate F T U t
  have hs := smooth_conjugate F T U hU t
  have h := epsilon_iso F _ _ (smooth_vectorInduced F T _ hs)
    (smooth_vectorInduced F T U hU) i ψ s
  rw [epsilon_vector_induced F T ψ _ hs, epsilon_vector_induced F T ψ _ hU] at h
  exact mul_left_cancel₀ (pow_ne_zero (Module.finrank ℂ U)
    (langlandsConstant F T ψ).ne_zero) h

/-- The same coordinate change on point bases for induction of a line. -/
theorem induced_conjugate (ν μ : ContinuousQuasiChar T) (t : W F)
    (he : ∀ x : W T, lift T μ x = lift T ν (conjugation F T t x)) :
    Nonempty (induced F T μ ≅ induced F T ν) := by
  let D := frame F T
  let e := conjugation F T t
  obtain ⟨p, k, hp, hk⟩ := conjugate_frame D t e (inclusion_conjugation F T t)
  let L := (D.basis (lift T μ)).equiv
    ((D.basis (lift T ν)).unitsSMul fun z => lift T ν (k (p.symm z))) p
  have hL (y : Points F T) : L (D.basis (lift T μ) y) =
      (lift T ν (k y) : ℂ) • D.basis (lift T ν) (p y) := by
    simp only [L, Module.Basis.equiv_apply, Module.Basis.unitsSMul_apply,
      p.symm_apply_apply, Units.smul_def]
  refine ⟨Action.mkIso L.toFGModuleCatIso (fun g => ?_)⟩
  ext : 1
  change L.toLinearMap.comp ((D.rep (lift T μ)).ρ g) =
    ((D.rep (lift T ν)).ρ g).comp L.toLinearMap
  apply (D.basis (lift T μ)).ext
  intro y
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, D.rep_basis, map_smul,
    hL, hp, ← mul_smul, ← Units.val_mul]
  rw [he, mul_comm (lift T ν (conjugation F T t _)), mul_comm (lift T ν (k y)),
    ← map_mul, ← map_mul, hk]

theorem lineEpsilon_conjugate (ν μ : LocalQuasiCharData T) (t : W F)
    (he : ∀ x : W T, lift T μ.character x = lift T ν.character (conjugation F T t x))
    (ψ : LocalAddCharData F)
    (Γν : AdmissibleGamma T ν (traceAddCharData F T ψ))
    (Γμ : AdmissibleGamma T μ (traceAddCharData F T ψ)) (s : ℂ) :
    lineEpsilon T μ (traceAddCharData F T ψ) Γμ s =
      lineEpsilon T ν (traceAddCharData F T ψ) Γν s := by
  obtain ⟨i⟩ := induced_conjugate F T ν.character μ.character t he
  have h := epsilon_iso F _ _ (smooth_induced F T μ.character)
    (smooth_induced F T ν.character) i ψ s
  rw [epsilon_induced F T ψ μ Γμ, epsilon_induced F T ψ ν Γν] at h
  exact mul_left_cancel₀ (langlandsConstant F T ψ).ne_zero h

end GL3LLC.LocalWeil
