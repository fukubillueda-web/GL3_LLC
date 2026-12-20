import GL3LLC.LocalSkewLevel

/-!
# The finite induced representation in a basis indexed by cosets

The action of the untwisted representation and the determinant factor
are separated. We compute the character by taking the diagonal blocks.
-/

namespace GL3LLC.LocalUnram.Skew

noncomputable section

open scoped Classical

variable {G : Type} [Group G] (H : Subgroup G)
  (N : Type) [Group N] (red : G →* N)
  (δ : G →* ℂ) (V : FDRep ℂ G)

/-- Basis form of the dual of an inflated induced type with a twist.
The representation on H is constant on fibers of reduction. -/
structure Induced (H : Subgroup G) {N : Type} [Group N] (red : G →* N)
    (δ : G →* ℂ) (V : FDRep ℂ G) where
  I : Type
  [fi : Fintype I]
  rep : I → G
  cosets : Function.Bijective (fun p : I × H => rep p.1 * p.2.val)
  n : ℕ
  τ : H →* Matrix (Fin n) (Fin n) ℂ
  basis : Module.Basis (I × Fin n) ℂ V
  level : ∀ x y : H, red x.val = red y.val → τ x = τ y
  action : ∀ a i j u v,
    LinearMap.toMatrix basis basis (V.ρ a) (i,u) (j,v) =
      if h : (rep i)⁻¹ * a * rep j ∈ H then
        δ a * τ ⟨(rep i)⁻¹ * a * rep j, h⟩ u v
      else 0

attribute [instance] Induced.fi

namespace Induced
variable {H N red δ V} (D : Induced H red δ V)

def character (h : H) := (D.τ h).trace

def diagonal (a : G) (i : D.I) :=
  if h : (D.rep i)⁻¹ * a * D.rep i ∈ H then
    D.character ⟨(D.rep i)⁻¹ * a * D.rep i,h⟩
  else 0

include D in
theorem block : ∀ a, V.character a = δ a * ∑ i, D.diagonal a i := by
  intro a
  rw [FDRep.character,LinearMap.trace_eq_matrix_trace ℂ D.basis,Matrix.trace,Fintype.sum_prod_type,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Matrix.diag_apply,D.action,diagonal]
  split
  · simp [character,Matrix.trace,Finset.mul_sum]
  · simp

theorem descends (kernel : ∀ x, red x = 1 → x ∈ H) {a b : G} (he : red a = red b) (i : D.I) :
    D.diagonal a i = D.diagonal b i := by
  have h : red ((D.rep i)⁻¹ * a * D.rep i) = red ((D.rep i)⁻¹ * b * D.rep i) := by
    simp only [map_mul,he]
  have hm {x y : G} (hxy : red x = red y) (hx : x ∈ H) : y ∈ H := by
    have hh : y * x⁻¹ ∈ H := kernel _ (by rw [map_mul,map_inv,hxy,mul_inv_cancel])
    exact (H.mul_mem_cancel_right (H.inv_mem hx)).mp hh
  unfold diagonal
  split
  · rename_i ha
    rw [dif_pos (hm h ha)]
    exact congrArg Matrix.trace (D.level _ _ h)
  · rename_i ha
    rw [dif_neg (fun hb => ha (hm h.symm hb))]

include D in
theorem twist (kernel : ∀ x, red x = 1 → x ∈ H) (a k : G) (hk : red k = 1) :
    V.character (a*k) = δ k * V.character a := by
  rw [D.block,D.block,map_mul]
  simp_rw [D.descends kernel (a := a*k) (b := a) (by rw [map_mul,hk,mul_one])]
  ring

theorem formula [Fintype G] (a : G) :
    V.character a = classFunction Finset.univ Finset.univ
      (fun i h => D.rep i * h.val * (D.rep i)⁻¹)
      (fun _ (h : H) => D.character h * δ h.val) a := by
  rw [D.block, classFunction, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have he (h : H) : D.rep i * h.val * (D.rep i)⁻¹ = a ↔
      h.val = (D.rep i)⁻¹ * a * D.rep i := by
    rw [mul_inv_eq_iff_eq_mul,mul_assoc,eq_inv_mul_iff_mul_eq]
  unfold diagonal
  split
  · rename_i hh
    let u : H := ⟨(D.rep i)⁻¹ * a * D.rep i,hh⟩
    rw [Finset.sum_eq_single u]
    · rw [if_pos ((he u).mpr rfl)]
      have ht : δ a = δ u.val := by
        conv_lhs => rw [← (he u).mpr rfl]
        rw [map_mul,map_mul,mul_comm (δ (D.rep i)),mul_assoc,← map_mul,
          mul_inv_cancel,map_one,mul_one]
      rw [ht,mul_comm]
    · intro h _ hn
      exact if_neg (fun eq => hn (Subtype.ext ((he h).mp eq)))
    · simp
  · rename_i hh
    rw [mul_zero]
    symm
    apply Finset.sum_eq_zero
    intro h _
    exact if_neg (fun eq => hh (((he h).mp eq) ▸ h.property))

end Induced
end
end GL3LLC.LocalUnram.Skew

