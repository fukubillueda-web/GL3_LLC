import GL3LLC.OddGroupDual
import GL3LLC.FiniteGaloisRepresentations
import Mathlib.RepresentationTheory.Maschke

/-!
# Dual pairs in self-dual characters of groups of odd order

Maschke's theorem splits off an irreducible summand detected by any
nonvanishing additive test on the character. Inversion symmetry detects
the partner of each nontrivial summand in its complement.
-/

namespace GL3LLC.OddGroupPairs

open CategoryTheory FiniteGaloisRepresentations

noncomputable section

variable {G : Type} [Group G]

private theorem linear_iso (A B : FDRep ℂ G) (e : A ≃ₗ[ℂ] B)
    (he : ∀ g v, e (A.ρ g v) = B.ρ g (e v)) : Nonempty (A ≅ B) := by
  refine ⟨Action.mkIso e.toFGModuleCatIso (fun g => ?_)⟩
  ext : 1
  exact LinearMap.ext (he g)

/-- Complementary invariant subspaces give an actual representation isomorphism. -/
private theorem split_iso (P : FDRep ℂ G) (U V : Subrepresentation P.ρ) (h : IsCompl U V) :
    Nonempty (sumRep (FDRep.of U.toRepresentation) (FDRep.of V.toRepresentation) ≅ P) := by
  have h' : IsCompl U.toSubmodule V.toSubmodule := by
    rw [isCompl_iff, disjoint_iff, codisjoint_iff]
    exact ⟨congrArg Subrepresentation.toSubmodule h.inf_eq_bot,
      congrArg Subrepresentation.toSubmodule h.sup_eq_top⟩
  apply linear_iso _ _ (Submodule.prodEquivOfIsCompl _ _ h')
  intro g w
  change P.ρ g w.1.val + P.ρ g w.2.val = P.ρ g (w.1.val + w.2.val)
  rw [map_add]

theorem character_sum (A B : FDRep ℂ G) :
    (sumRep A B).character = A.character + B.character := by
  funext g
  exact LinearMap.trace_prodMap' (A.ρ g) (B.ρ g)

private theorem zero_char (V : FDRep ℂ G) [Subsingleton V] : V.character = 0 := by
  funext g
  rw [FDRep.character, Subsingleton.elim (V.ρ g) 0, map_zero]
  rfl

private theorem irr_pos (V : FDRep ℂ G) (hi : Representation.IsIrreducible V.ρ) : 0 < Module.finrank ℂ V :=
  FiniteIrreducible.Class.dim_pos (FiniteIrreducible.Irrep.cls { space := V, rep := V.ρ, irr := hi })

private theorem trivial_iso (V : FDRep ℂ G) (hi : Representation.IsIrreducible V.ρ) (ht : Representation.IsTrivial V.ρ) :
    Nonempty (V ≅ lineRep (1 : G →* ℂˣ)) := by
  obtain ⟨v, hv⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (irr_pos V hi)
  let L : Subrepresentation V.ρ :=
    ⟨ℂ ∙ v, fun g x hx => by rw [Representation.isTrivial_apply V.ρ]; exact hx⟩
  have hL : L ≠ ⊥ := by
    intro h
    exact hv (Submodule.span_singleton_eq_bot.mp (congrArg Subrepresentation.toSubmodule h))
  have hfull : (ℂ ∙ v) = ⊤ :=
    congrArg Subrepresentation.toSubmodule ((eq_bot_or_eq_top L).resolve_left hL)
  have hd := finrank_span_singleton (K := ℂ) hv
  rw [hfull, finrank_top] at hd
  apply linear_iso _ _ (LinearEquiv.ofFinrankEq _ _ (hd.trans (lineRep_finrank _).symm))
  intro g w
  rw [Representation.isTrivial_apply V.ρ]
  change _ = (((1 : G →* ℂˣ) g : ℂ) * _)
  simp

section Evaluation

variable (R : FDRep ℂ G → ℂˣ)
    (hiso : ∀ V W, Nonempty (V ≅ W) → R V = R W)
    (hsum : ∀ V W, R (sumRep V W) = R V * R W)

include hiso hsum in
private theorem zero_eval (V : FDRep ℂ G) [Subsingleton V] : R V = 1 := by
  haveI : Subsingleton (sumRep V V) := inferInstanceAs (Subsingleton (V × V))
  have h := hiso (sumRep V V) V
    (linear_iso _ _ (LinearEquiv.ofSubsingleton _ _) (fun _ _ => Subsingleton.elim _ _))
  rw [hsum] at h
  exact mul_left_cancel (h.trans (mul_one _).symm)

section Splitting

variable [Finite G]

include hiso hsum in
/-- Split off an irreducible summand detected by an additive character test. -/
private theorem detect (t : (G → ℂ) →+ ℂ) (n : ℕ) :
    ∀ P : FDRep ℂ G, Module.finrank ℂ P = n → t P.character ≠ 0 →
      ∃ A Q : FDRep ℂ G, Representation.IsIrreducible A.ρ ∧ t A.character ≠ 0 ∧
        P.character = A.character + Q.character ∧ R P = R A * R Q := by
  classical
  letI := Fintype.ofFinite G
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro P hn ht
    rcases subsingleton_or_nontrivial P with h0|hpos
    · exact (ht (by rw [zero_char, map_zero])).elim
    by_cases hi : Representation.IsIrreducible P.ρ
    · let Z := FDRep.of (⊥ : Subrepresentation P.ρ).toRepresentation
      haveI : Subsingleton Z := inferInstanceAs (Subsingleton (⊥ : Submodule ℂ P))
      exact ⟨P, Z, hi, ht, by rw [zero_char Z, add_zero], by
        rw [zero_eval R hiso hsum Z, mul_one]⟩
    have hproper : ∃ U : Subrepresentation P.ρ, U ≠ ⊥ ∧ U ≠ ⊤ := by
      by_contra! h
      apply hi
      refine (isSimpleOrder_iff _).mpr ⟨?_, fun U => or_iff_not_imp_left.mpr (h U)⟩
      exact ⟨⊥, ⊤, fun h => (bot_ne_top (α := Submodule ℂ P))
        (congrArg Subrepresentation.toSubmodule h)⟩
    obtain ⟨U, hU, hU'⟩ := hproper
    obtain ⟨V, hUV⟩ := exists_isCompl U
    have hV : V ≠ ⊤ := by
      intro he
      exact hU (by simpa only [he, inf_top_eq] using hUV.inf_eq_bot)
    have small (S : Subrepresentation P.ρ) (hS : S ≠ ⊤) :
        Module.finrank ℂ (FDRep.of S.toRepresentation) < n := by
      rw [← hn]
      exact Submodule.finrank_lt (fun he => hS (Subrepresentation.toSubmodule_injective he))
    let A := FDRep.of U.toRepresentation
    let B := FDRep.of V.toRepresentation
    obtain ⟨e⟩ := split_iso P U V hUV
    have hc : P.character = A.character + B.character :=
      (FDRep.char_iso e).symm.trans (character_sum _ _)
    have hr : R P = R A * R B := (hiso _ _ ⟨e⟩).symm.trans (hsum _ _)
    by_cases ha : t A.character = 0
    · rw [hc, map_add, ha, zero_add] at ht
      obtain ⟨S, Q, hS, htest, hchar, hR⟩ := ih _ (small V hV) B rfl ht
      refine ⟨S, sumRep A Q, hS, htest, ?_, ?_⟩
      · rw [hc, hchar, character_sum, add_left_comm]
      rw [hr, hR, hsum, mul_left_comm]
    obtain ⟨S, Q, hS, htest, hchar, hR⟩ := ih _ (small U hU') A rfl ha
    refine ⟨S, sumRep Q B, hS, htest, ?_, ?_⟩
    · rw [hc, hchar, character_sum, add_assoc]
    rw [hr, hR, hsum, mul_assoc]

end Splitting

end Evaluation

private theorem smaller {P A Q : FDRep ℂ G} (hi : Representation.IsIrreducible A.ρ)
    (hc : P.character = A.character + Q.character) :
    Module.finrank ℂ Q < Module.finrank ℂ P := by
  have he := congrFun hc 1
  rw [Pi.add_apply, FDRep.char_one, FDRep.char_one, FDRep.char_one] at he
  have hd : Module.finrank ℂ P = Module.finrank ℂ A + Module.finrank ℂ Q := by exact_mod_cast he
  rw [hd]
  exact lt_add_of_pos_left _ (irr_pos A hi)

section Pair

variable [Fintype G]

/-- Multiplicity of A in the dual of the argument. -/
private def test (A : FDRep ℂ G) : (G → ℂ) →+ ℂ where
  toFun f := (Nat.card G : ℂ)⁻¹ * ∑ g, f g⁻¹ * A.character g⁻¹
  map_zero' := by simp
  map_add' f h := by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add]

private theorem test_symm (A B : FDRep ℂ G) : test A B.character = test B A.character := by
  change (Nat.card G : ℂ)⁻¹ * _ = (Nat.card G : ℂ)⁻¹ * _
  exact congrArg (_ * ·) (Finset.sum_congr rfl (fun _ _ => mul_comm _ _))

omit [Fintype G] in
private theorem dual_dim (A : FDRep ℂ G) :
    Module.finrank ℂ (Module.Dual ℂ A) = Module.finrank ℂ A := by
  change Module.finrank ℂ (A →ₗ[ℂ] ℂ) = _
  rw [Module.finrank_linearMap ℂ ℂ, Module.finrank_self, mul_one]

private theorem injection (A B : FDRep ℂ G) (hi : Representation.IsIrreducible A.ρ)
    (h : test A B.character ≠ 0) :
    ∃ f : Representation.IntertwiningMap A.ρ (Representation.dual B.ρ), Function.Injective f := by
  letI : Invertible (Nat.card G : ℂ) := invertibleOfNonzero
    (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have he := Representation.card_inv_mul_sum_char_mul_char_eq_finrank A.ρ
    (Representation.dual B.ρ)
  simp only [Representation.char_dual] at he
  have hp : 0 < Module.finrank ℂ (Representation.IntertwiningMap A.ρ
      (Representation.dual B.ρ)) := by
    apply Nat.pos_of_ne_zero
    intro h0
    rw [h0, Nat.cast_zero] at he
    exact h he
  obtain ⟨f, hf⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hp
  exact ⟨f, (Representation.IsIrreducible.injective_or_eq_zero f).resolve_right hf⟩

/-- No irreducibility instance for the dual is needed. The nonzero test
gives injections in both directions, forcing equality of dimensions. -/
private theorem dual_equiv (A B : FDRep ℂ G) (ha : Representation.IsIrreducible A.ρ)
    (hb : Representation.IsIrreducible B.ρ) (h : test A B.character ≠ 0) :
    Nonempty (Representation.Equiv B.ρ (Representation.dual A.ρ)) := by
  obtain ⟨f, hf⟩ := injection A B ha h
  obtain ⟨g, hg⟩ := injection B A hb (by rwa [test_symm])
  have hle := LinearMap.finrank_le_finrank_of_injective (f := f.toLinearMap) hf
  have hge := LinearMap.finrank_le_finrank_of_injective (f := g.toLinearMap) hg
  rw [dual_dim] at hle
  have hd : Module.finrank ℂ B = Module.finrank ℂ (Module.Dual ℂ A) :=
    le_antisymm hge (by rw [dual_dim]; exact hle)
  exact ⟨g.ofBijective ⟨hg,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd (f := g.toLinearMap)).mp hg⟩⟩

private theorem detects_partner (ho : Odd (Nat.card G)) (P A Q : FDRep ℂ G)
    (hi : Representation.IsIrreducible A.ρ) (ht : ¬ Representation.IsTrivial A.ρ)
    (hP : ∀ g, P.character g = P.character g⁻¹)
    (hc : P.character = A.character + Q.character) : test A Q.character ≠ 0 := by
  have hz : test A A.character = 0 :=
    by_contra fun h => OddGroupDual.not_equiv_dual ho A.ρ hi ht (dual_equiv A A hi hi h)
  have hn : test A P.character ≠ 0 := by
    letI : Invertible (Nat.card G : ℂ) := invertibleOfNonzero
      (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
    change (Nat.card G : ℂ)⁻¹ * ∑ g, P.character g⁻¹ * A.character g⁻¹ ≠ 0
    simp_rw [← hP, hc, Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add]
    rw [show (Nat.card G : ℂ)⁻¹ * ∑ g, A.character g * A.character g⁻¹ = 1 by
      have he := Representation.card_inv_mul_sum_char_mul_char_eq_finrank A.ρ A.ρ
      rw [Representation.IsIrreducible.finrank_intertwiningMap_self, Nat.cast_one] at he
      exact he,
      show (Nat.card G : ℂ)⁻¹ * ∑ g, Q.character g * A.character g⁻¹ =
        (Module.finrank ℂ (Representation.IntertwiningMap A.ρ Q.ρ) : ℂ) from
        Representation.card_inv_mul_sum_char_mul_char_eq_finrank A.ρ Q.ρ]
    exact_mod_cast (by omega : 1 + Module.finrank ℂ (Representation.IntertwiningMap A.ρ Q.ρ) ≠ 0)
  rwa [hc, map_add, hz, zero_add] at hn

end Pair

/-- Any multiplicative, isomorphism-invariant evaluation normalized on the
trivial line and cancelling on dual pairs is trivial on every self-dual
character of a group of odd order. -/
theorem eval [Finite G] (ho : Odd (Nat.card G)) (R : FDRep ℂ G → ℂˣ)
    (hiso : ∀ V W, Nonempty (V ≅ W) → R V = R W)
    (hsum : ∀ V W, R (sumRep V W) = R V * R W)
    (hline : R (lineRep 1) = 1)
    (hdual : ∀ V, R V * R (FDRep.of (Representation.dual V.ρ)) = 1)
    (P : FDRep ℂ G) (hP : ∀ g, P.character g = P.character g⁻¹) : R P = 1 := by
  classical
  letI := Fintype.ofFinite G
  generalize hd : Module.finrank ℂ P = n
  induction n using Nat.strong_induction_on generalizing P with
  | h n ih =>
    rcases subsingleton_or_nontrivial P with h0|hpos
    · exact zero_eval R hiso hsum P
    have htest : (Pi.evalAddMonoidHom (fun _ : G => ℂ) 1) P.character ≠ 0 := by
      change P.character 1 ≠ 0
      rw [FDRep.char_one]
      exact Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
    obtain ⟨A, Q, ha, _, hc, hr⟩ := detect R hiso hsum _ _ P rfl htest
    have hq := (smaller ha hc).trans_eq hd
    by_cases ht : Representation.IsTrivial A.ρ
    · have he : R A = 1 := (hiso _ _ (trivial_iso A ha ht)).trans hline
      rw [hr, he, one_mul]
      refine ih _ hq Q ?_ rfl
      intro g
      have h := hP g
      rw [hc, Pi.add_apply, Pi.add_apply] at h
      have ht' : A.character g = A.character g⁻¹ := by
        rw [FDRep.character, FDRep.character, Representation.isTrivial_def A.ρ,
          Representation.isTrivial_def A.ρ]
      rw [ht'] at h
      exact add_left_cancel h
    have ht' := detects_partner ho P A Q ha ht hP hc
    obtain ⟨B, V, hb, hB, hc', hr'⟩ := detect R hiso hsum _ _ Q rfl ht'
    obtain ⟨e⟩ := dual_equiv A B ha hb hB
    have hBD : Nonempty (B ≅ FDRep.of (Representation.dual A.ρ)) :=
      linear_iso _ _ e.toLinearEquiv
        (Representation.IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap)
    rw [hr, hr', hiso _ _ hBD, ← mul_assoc, hdual, one_mul]
    refine ih _ ((smaller hb hc').trans hq) V ?_ rfl
    intro g
    have h := hP g
    rw [hc, hc', FDRep.char_iso hBD.some] at h
    simp only [Pi.add_apply, FDRep.char_dual, inv_inv] at h
    linear_combination h

/-- Inversion preserves the permutation character because each permutation
has the same fixed points as its inverse. -/
theorem perm_character (X : Type) [Fintype X] [MulAction G X] (g : G) :
    (permRep G X).character g = (permRep G X).character g⁻¹ := by
  classical
  let b : Module.Basis X ℂ (permRep G X) := MonoidAlgebra.basis X ℂ
  have he (s : G) (x : X) : (permRep G X).ρ s (b x) = b (s • x) :=
    Representation.ofMulAction_single s x 1
  rw [FDRep.character, FDRep.character, LinearMap.trace_eq_matrix_trace ℂ b,
    LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace, Matrix.trace]
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, he, Module.Basis.repr_self,
    Finsupp.single_apply]
  apply Finset.sum_congr rfl
  intro x _
  rw [inv_smul_eq_iff, eq_comm (a := x)]

theorem eval_perm [Finite G] (ho : Odd (Nat.card G)) (R : FDRep ℂ G → ℂˣ)
    (hiso : ∀ V W, Nonempty (V ≅ W) → R V = R W)
    (hsum : ∀ V W, R (sumRep V W) = R V * R W)
    (hline : R (lineRep 1) = 1)
    (hdual : ∀ V, R V * R (FDRep.of (Representation.dual V.ρ)) = 1)
    (X : Type) [Fintype X] [MulAction G X] : R (permRep G X) = 1 :=
  eval ho R hiso hsum hline hdual _ (perm_character X)

end

end GL3LLC.OddGroupPairs
