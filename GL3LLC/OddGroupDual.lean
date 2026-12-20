import GL3LLC.FiniteIrreducible

/-!
# Duality of irreducibles in odd order

On an invariant tensor square the interchange has trace given by the
average of the character on squares. For odd order this vanishes for
each nontrivial irreducible. An inversion-invariant character would then
give a symmetric invariant projector of trace one half.
-/

open scoped TensorProduct
open Module

namespace GL3LLC.OddGroupDual

variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V]

omit [FiniteDimensional ℂ V] in
theorem invariants_eq_bot (ρ : Representation ℂ G V) (hi : ρ.IsIrreducible)
    (hnt : ¬ ρ.IsTrivial) : ρ.invariants = ⊥ := by
  let W : Subrepresentation ρ := ⟨ρ.invariants, fun g v hv => by
    rw [(ρ.mem_invariants v).mp hv g]
    exact hv⟩
  rcases eq_bot_or_eq_top W with h|h
  · exact congrArg Subrepresentation.toSubmodule h
  have ht : ρ.invariants = ⊤ := congrArg Subrepresentation.toSubmodule h
  exfalso
  apply hnt
  refine ⟨fun g => LinearMap.ext fun v => ?_⟩
  exact (ρ.mem_invariants v).mp (by rw [ht]; trivial) g

theorem sum_character_eq_zero [Fintype G] (ρ : Representation ℂ G V)
    (hi : ρ.IsIrreducible) (hnt : ¬ ρ.IsTrivial) :
    ∑ g, ρ.character g = 0 := by
  have hg : (Nat.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  letI : Invertible (Nat.card G : ℂ) := invertibleOfNonzero hg
  have h := ρ.card_inv_mul_sum_char_eq_finrank
  rw [invariants_eq_bot ρ hi hnt, finrank_bot, Nat.cast_zero] at h
  exact (mul_eq_zero.mp h).resolve_left (inv_ne_zero hg)

theorem sum_square_eq_zero [Fintype G] (ho : Odd (Nat.card G))
    (ρ : Representation ℂ G V) (hi : ρ.IsIrreducible) (hnt : ¬ ρ.IsTrivial) :
    ∑ g : G, ρ.character (g^2) = 0 :=
  ((powCoprime (G := G) (Nat.coprime_two_right.mpr ho)).sum_comp ρ.character).trans
    (sum_character_eq_zero ρ hi hnt)

private noncomputable def flip (V : Type) [AddCommGroup V] [Module ℂ V] :
    End ℂ (V ⊗[ℂ] V) := (TensorProduct.comm ℂ V V).toLinearMap

omit [FiniteDimensional ℂ V] in
private theorem flip_square : flip V * flip V = 1 := by
  apply TensorProduct.ext'
  intro v w
  simp [flip]

omit [FiniteDimensional ℂ V] in
private theorem flip_commutes (ρ : Representation ℂ G V) (g : G) :
    flip V * ρ.tprod ρ g = ρ.tprod ρ g * flip V := by
  apply TensorProduct.ext'
  intro v w
  simp [flip]

/-- In the tensor product basis the diagonal entries sum to the trace
of the square of the operator on the original space. -/
theorem trace_interchange (ρ : Representation ℂ G V) (g : G) :
    LinearMap.trace ℂ _ ((TensorProduct.comm ℂ V V).toLinearMap * ρ.tprod ρ g) =
      ρ.character (g^2) := by
  let b := Module.finBasis ℂ V
  rw [LinearMap.trace_eq_matrix_trace ℂ (b.tensorProduct b),
    Representation.character, LinearMap.trace_eq_matrix_trace ℂ b,
    sq, map_mul ρ, LinearMap.toMatrix_mul b]
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, Matrix.mul_apply,
    LinearMap.toMatrix_apply, Basis.tensorProduct_apply, End.mul_apply,
    Representation.tprod_apply, TensorProduct.map_tmul, LinearEquiv.coe_coe,
    TensorProduct.comm_tmul, Basis.tensorProduct_repr_tmul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _

private theorem trace_obstruction {W : Type} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] (P S : End ℂ W) (hp : IsIdempotentElem P)
    (hs : S * S = 1) (hc : Commute S P) (htr : LinearMap.trace ℂ W (S * P) = 0) :
    LinearMap.trace ℂ W P ≠ 1 := by
  let Q : End ℂ W := (2 : ℂ)⁻¹ • (1 + S)
  have hq : IsIdempotentElem Q := by
    change Q * Q = Q
    have h : (1+S)*(1+S) = (2 : ℂ) • (1+S) := by
      rw [mul_add, mul_one, add_mul, one_mul, hs, two_smul, add_comm S 1]
    unfold Q
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, h, inv_smul_smul₀ (by norm_num)]
  have hqp : Commute Q P := ((Commute.one_left P).add_left hc).smul_left _
  have hsym := IsIdempotentElem.mul_of_commute hqp hq hp
  have ht := (LinearMap.IsIdempotentElem.isProj_range _ hsym).trace
  intro hP
  have hb : (2 : ℂ) * (finrank ℂ (LinearMap.range (Q*P)) : ℂ) = 1 := by
    rw [← ht, show Q * P = (2 : ℂ)⁻¹ • (P + S * P) by
      unfold Q; rw [Algebra.smul_mul_assoc, add_mul, one_mul],
      map_smul, map_add, htr, hP, smul_eq_mul]
    norm_num
  have ha : 2 * finrank ℂ (LinearMap.range (Q*P)) = 1 := by exact_mod_cast hb
  omega

omit [FiniteDimensional ℂ V] in
private theorem average_eq [Fintype G] [Invertible (Fintype.card G : ℂ)]
    (ρ : Representation ℂ G V) :
    ρ.averageMap = (Nat.card G : ℂ)⁻¹ • ∑ g : G, ρ g := by
  simp [GroupAlgebra.average, map_sum]

/-- The Frobenius–Schur trace for a nontrivial irreducible of odd order. -/
theorem trace_interchange_average [Fintype G] [Invertible (Fintype.card G : ℂ)]
    (ho : Odd (Nat.card G)) (ρ : Representation ℂ G V)
    (hi : ρ.IsIrreducible) (hnt : ¬ ρ.IsTrivial) :
    LinearMap.trace ℂ _ ((TensorProduct.comm ℂ V V).toLinearMap * (ρ.tprod ρ).averageMap) = 0 := by
  rw [average_eq, Algebra.mul_smul_comm, Finset.mul_sum, map_smul, map_sum]
  simp_rw [trace_interchange, sum_square_eq_zero ho ρ hi hnt, smul_zero]

/-- A nontrivial irreducible character of an odd-order group is not
invariant under inversion. -/
theorem character_ne_inverse [Finite G] (ho : Odd (Nat.card G)) (ρ : Representation ℂ G V)
    (hi : ρ.IsIrreducible) (hnt : ¬ ρ.IsTrivial) :
    ∃ g : G, ρ.character g ≠ ρ.character g⁻¹ := by
  classical
  letI := Fintype.ofFinite G
  letI : Invertible (Nat.card G : ℂ) := invertibleOfNonzero
    (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  letI : Invertible (Fintype.card G : ℂ) := invertibleOfNonzero
    (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')
  by_contra! h
  have hc : Commute (flip V) (ρ.tprod ρ).averageMap := by
    rw [average_eq]
    exact (Commute.sum_right _ _ _ fun g _ => flip_commutes ρ g).smul_right _
  apply trace_obstruction _ _ (ρ.tprod ρ).isProj_averageMap.isIdempotentElem
    flip_square hc (trace_interchange_average ho ρ hi hnt)
  rw [average_eq, map_smul, map_sum, smul_eq_mul]
  change (Nat.card G : ℂ)⁻¹ * ∑ g, (ρ.tprod ρ).character g = 1
  have he := Representation.char_orthonormal ρ ρ
  rw [if_pos (show Nonempty (Representation.Equiv ρ ρ) from
    ⟨Representation.Equiv.refl ρ⟩)] at he
  rw [Representation.char_tensor]
  refine Eq.trans (congrArg ((Nat.card G : ℂ)⁻¹ * ·) ?_) he
  exact Finset.sum_congr rfl (fun g _ => congrArg (ρ.character g * ·) (h g))

/-- Every nontrivial irreducible complex representation of a finite
odd-order group is distinct from its contragredient. -/
theorem not_equiv_dual [Finite G] (ho : Odd (Nat.card G)) (ρ : Representation ℂ G V)
    (hi : ρ.IsIrreducible) (hnt : ¬ ρ.IsTrivial) :
    ¬ Nonempty (Representation.Equiv ρ ρ.dual) := by
  rintro ⟨e⟩
  obtain ⟨g, hg⟩ := character_ne_inverse ho ρ hi hnt
  exact hg ((congrFun (Representation.char_iso e) g).trans (ρ.char_dual g))

end GL3LLC.OddGroupDual
