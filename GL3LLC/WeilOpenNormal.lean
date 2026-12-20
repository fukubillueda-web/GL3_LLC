import GL3LLC.LocalWeilGalois
import GL3LLC.WeilSelfTwistSubgroup
import GL3LLC.BoundaryCompositum

/-!
# The extension cut out by an open normal subgroup

The only external input here is the open finite-index subgroup theorem
of local Weil theory. It is used with an arbitrary embedding into a
closure. The chosen inclusion, the field degree and the specialization
to cubic self-twists are treated below.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.LocalWeil

variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- Tate, Number theoretic background, (1.4.1) and (1.4.5), pp. 6–7.
https://www.math.ias.edu/~goresky/pdf/3-01Tate.pdf
Bushnell–Henniart, The local Langlands conjecture for GL(2),
§§28.4–28.5, pp. 182–183. Normal subgroups correspond to Galois
extensions. The basic open sets here are inside inertia. The extension
is separable, so its image in the algebraic closure lies in the
separable closure even in positive characteristic. -/
axiom open_normal_field (N : Subgroup (W F)) [N.Normal] (hn : N.index ≠ 0)
    (ho : ∃ S, ∀ g, small F S g → g ∈ N) :
    ∃ (T : Type) (_ : Field T) (_ : Algebra F T) (_ : Module.Finite F T) (_ : IsGalois F T)
      (j : T →ₐ[F] AlgebraicClosure F), ∀ g : W F, g ∈ N ↔ ∀ x, g.val (j x) = j x

private theorem fixes_other (T : Type) [Field T] [Algebra F T] [IsGalois F T]
    (j j' : T →ₐ[F] AlgebraicClosure F) (g : W F)
    (h : ∀ t, g.val (j t) = j t) (x : T) : g.val (j' x) = j' x := by
  letI := j.toAlgebra
  letI : IsScalarTower F T (AlgebraicClosure F) :=
    IsScalarTower.of_algebraMap_eq (fun t => (j.commutes t).symm)
  obtain ⟨σ,hσ⟩ := (Normal.algHomEquivAut F (AlgebraicClosure F) T).symm.surjective j'
  rw [← hσ, Normal.algHomEquivAut_symm_apply]
  exact h (σ x)

/-- The corresponding valued extension, with the given subgroup as the
image of the project's fixed inclusion and degree the subgroup index. -/
theorem exists_inclusion (N : Subgroup (W F)) [N.Normal] (hn : N.index ≠ 0)
    (ho : ∃ S, ∀ g, small F S g → g ∈ N) :
    ∃ (T : Type) (_ : Field T) (_ : ValuativeRel T) (_ : TopologicalSpace T)
      (_ : IsNonarchimedeanLocalField T) (_ : Algebra F T) (_ : ValuativeExtension F T)
      (_ : Module.Finite F T) (_ : IsGalois F T),
      (inclusion F T).range = N ∧ Module.finrank F T = N.index := by
  obtain ⟨T,f,a,d,hg,j,hj⟩ := open_normal_field F N hn ho
  obtain ⟨v,t,l,e⟩ := BoundaryCompositum.exists_local_structure F T
  have hr : (inclusion F T).range = N := by
    apply Subgroup.ext
    intro g
    rw [MonoidHom.mem_range, in_range_iff, hj]
    exact ⟨fixes_other F T (galoisEmbedding F T) j g, fixes_other F T j (galoisEmbedding F T) g⟩
  exact ⟨T,f,v,t,l,a,e,d,hg,hr,by rw [← hr, inclusion_range_index]⟩

/-- A nontrivial self-twist in rank three has kernel of index three. -/
theorem selfTwist_index (V : FDRep ℂ (W F)) (hd : Module.finrank ℂ V = 3)
    (χ : SelfTwist.X V) (hχ : χ ≠ 1) : χ.val.ker.index = 3 := by
  have hc := SelfTwist.pow_finrank V χ.val χ.property
  rw [hd] at hc
  have hle : χ.val.range ≤ rootsOfUnity 3 ℂ := by
    rintro _ ⟨x,rfl⟩
    rw [mem_rootsOfUnity, ← MonoidHom.pow_apply, hc, MonoidHom.one_apply]
  have hdv := Subgroup.card_dvd_of_le hle
  rw [(Complex.isPrimitiveRoot_exp 3 (by decide)).card_rootsOfUnity] at hdv
  rw [Subgroup.index_ker]
  exact (Nat.dvd_prime Nat.prime_three |>.mp hdv).resolve_left
    fun h => hχ (Subtype.ext (MonoidHom.range_eq_bot_iff.mp (Subgroup.card_eq_one.mp h)))

/-- The cyclic cubic extension defined by a nontrivial self-twist. -/
theorem selfTwist_field (V : FDRep ℂ (W F)) (hs : smooth F V) (hd : Module.finrank ℂ V = 3)
    (χ : SelfTwist.X V) (hχ : χ ≠ 1) :
    ∃ (M : Type) (_ : Field M) (_ : ValuativeRel M) (_ : TopologicalSpace M)
      (_ : IsNonarchimedeanLocalField M) (_ : Algebra F M) (_ : ValuativeExtension F M)
      (_ : Module.Finite F M) (_ : IsGalois F M),
      Module.finrank F M = 3 ∧ χ.val.ker = (inclusion F M).range := by
  have hidx := selfTwist_index F V hd χ hχ
  obtain ⟨M,f,v,t,l,a,e,d,hg,he,hn⟩ := exists_inclusion F χ.val.ker
    (by rw [hidx]; decide) (smoothChar_selfTwist F V hs (by omega) χ.val χ.property)
  exact ⟨M,f,v,t,l,a,e,d,hg,hn.trans hidx,he.symm⟩

end GL3LLC.LocalWeil
