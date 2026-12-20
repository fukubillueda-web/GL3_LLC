import GL3LLC.FourierJetTrace

/-!
# The polynomial phase of an effective cycle

The roots of the monic polynomial obtained by dividing the cycle
polynomial by its leading coefficient are the reciprocals of the
geometric points. Enumerating the multiset of roots retains all
multiplicities, including those of inseparable factors.
-/

open Polynomial
namespace GL3LLC.FourierNewton

noncomputable section

variable {k K : Type} [Field k] [Field K]

variable (m : ℕ) (p : Fin m → k) (a : kˣ)
  (Q : k[X]) (hQ : Q.Monic) (hd : Q.natDegree = m+1)
  (hc : ∀ j, Q.coeff j = coeffs m p a j / (a : k))

include hQ hd hc

/-- Enumerate the geometric points in any splitting field and recover
the given polynomial with constant coefficient one. -/
theorem inverse_root_tuple (ι : k →+* K) (hs : (Q.map ι).Splits) :
    ∃ x : Fin (m+1) → K, (∀ i, x i ≠ 0) ∧
      (Q.map ι).roots = (Finset.univ : Finset (Fin (m+1))).val.map (fun i => (x i)⁻¹) ∧
      ∀ j, (P x).coeff j = ι (coeffs m p a j) := by
  classical
  let R := (Q.map ι).roots
  have hcard : Fintype.card R = m+1 := by
    rw [Multiset.card_coe, ← hs.natDegree_eq_card_roots,natDegree_map,hd]
  let e : Fin (m+1) ≃ R := (Fintype.equivFinOfCardEq hcard).symm
  let u (i : Fin (m+1)) : K := (e i : K)
  have hu (i : Fin (m+1)) : u i ≠ 0 := by
    intro h
    have hmem : u i ∈ (Q.map ι).roots := Multiset.coe_mem (x := e i)
    rw [h,mem_roots (hQ.map ι).ne_zero,IsRoot,← coeff_zero_eq_eval_zero,coeff_map,hc,
      coeffs_zero,one_div,map_inv₀] at hmem
    exact inv_ne_zero ((map_ne_zero ι).mpr a.ne_zero) hmem
  have hr : (Q.map ι).roots = (Finset.univ : Finset (Fin (m+1))).val.map u := by
    have h := Multiset.map_univ_coe R
    rw [← Finset.map_univ_equiv e,Finset.map_val,Multiset.map_map] at h
    exact h.symm
  let x (i : Fin (m+1)) := (u i)⁻¹
  refine ⟨x,fun i => inv_ne_zero (hu i),by simpa only [x,inv_inv] using hr,?_⟩
  have hprod : Q.map ι = ∏ i, (X - C (u i)) := by
    have h := hs.eq_prod_roots_of_monic (hQ.map ι)
    rw [hr,Multiset.map_map] at h
    exact h
  let b := ∏ i, -(x i)
  have he : P x = C b * Q.map ι := by
    rw [P, hprod, show b = ∏ i, -(x i) from rfl, map_prod, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    have h1 : C (x i) * C (u i) = 1 := by
      rw [← map_mul,show x i = (u i)⁻¹ from rfl,inv_mul_cancel₀ (hu i),map_one]
    rw [map_neg,mul_sub,neg_mul,neg_mul,h1]
    ring
  have hb := P_coeff_zero x
  rw [he,coeff_C_mul,coeff_map,hc,coeffs_zero,one_div,map_inv₀,← div_eq_mul_inv,
    div_eq_iff ((map_ne_zero ι).mpr a.ne_zero),one_mul] at hb
  intro j
  rw [he,hb,coeff_C_mul,coeff_map,hc,map_div₀,mul_div_cancel₀ _ ((map_ne_zero ι).mpr a.ne_zero)]

/-- The sum over a split cycle descends to the Newton phase over the base. -/
theorem sum_roots_phase_of_splits (ι : k →+* K) (hs : (Q.map ι).Splits)
    (f : ℕ → k) (n : ℕ) (hn : n ≤ m+1) :
    ((Q.map ι).roots.map (fun u => ((poly f n).map ι).eval u)).sum =
      ι (phase f (normalized m p a) n) := by
  obtain ⟨x,hx,hr,hp⟩ := inverse_root_tuple m p a Q hQ hd hc ι hs
  rw [hr,Multiset.map_map]
  have h := sum_eval_inv_map x hx ι (coeffs m p a) (fun j _ => (hp j).symm) f n hn
  rw [coeffs_top] at h
  exact h

/-- Sum over the algebraic closure, counting each root with multiplicity. -/
theorem sum_roots_phase (f : ℕ → k) (n : ℕ) (hn : n ≤ m+1) :
    ((Q.aroots (AlgebraicClosure k)).map (fun u => aeval u (poly f n))).sum =
      algebraMap k (AlgebraicClosure k) (phase f (normalized m p a) n) := by
  simp only [aeval_def,← eval_map]
  exact sum_roots_phase_of_splits m p a Q hQ hd hc _ (IsAlgClosed.splits _) f n hn

end
end GL3LLC.FourierNewton
