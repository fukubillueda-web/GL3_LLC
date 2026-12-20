import GL3LLC.ArtinBlocks

/-!
# Local standard factors in rational-function normal form

For `X = q^(-s)` the numerator of gamma contains factors `1 - r X`.
A dual denominator factor `1 - r⁻¹ X⁻¹` contributes a pole at the same
point and the unit `-r X`. Record the two multisets *before* cancellation
and the value of epsilon separately. Thus gamma equality compares the
divisors on the punctured line and the remaining monomials. In
particular it can be used even at an exceptional value of `s`.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.Full.LocalStandard

noncomputable section

structure Factor where
  roots : Multiset ℂ
  dual : Multiset ℂ
  eps : ℂ

namespace Factor

def L (D : Factor) (X : ℂ) : ℂ :=
  ((D.roots.map fun r => 1 - r * X).prod)⁻¹

def monomial (D : Factor) (X : ℂ) : ℂ :=
  D.eps * (D.dual.map fun r => -X * r).prod

/-- The second equality compares orders with multiplicity. -/
def GammaEq (D E : Factor) (X : ℂ) : Prop :=
  D.monomial X = E.monomial X ∧ D.roots + E.dual = E.roots + D.dual

/-- Divisibility on the two sides and equality of the gamma factors. -/
structure Subquotient (D E : Factor) (X : ℂ) : Prop where
  primal : D.roots ≤ E.roots
  contra : D.dual ≤ E.dual
  gamma : GammaEq D E X

def product (D E : Factor) : Factor :=
  ⟨D.roots + E.roots, D.dual + E.dual, D.eps * E.eps⟩

theorem L_product (D E : Factor) (X : ℂ) :
    (D.product E).L X = D.L X * E.L X := by
  simp [product, L, mul_comm]

theorem monomial_product (D E : Factor) (X : ℂ) :
    (D.product E).monomial X = D.monomial X * E.monomial X := by
  simp only [product, monomial, Multiset.map_add, Multiset.prod_add]
  ring

variable {D E H : Factor} {X : ℂ}

theorem GammaEq.symm (h : D.GammaEq E X) : E.GammaEq D X :=
  ⟨h.1.symm, h.2.symm⟩

theorem GammaEq.trans (h : D.GammaEq E X) (k : E.GammaEq H X) : D.GammaEq H X := by
  refine ⟨h.1.trans k.1, ?_⟩
  apply add_right_cancel (b := E.dual)
  calc
    _ = D.roots + E.dual + H.dual := by ac_rfl
    _ = E.roots + H.dual + D.dual := by rw [h.2]; ac_rfl
    _ = _ := by rw [k.2]; ac_rfl

/-- Matching primal divisors determine dual divisors and epsilon.
This cancels only nonzero monomials, never a factor that can vanish. -/
theorem GammaEq.eq_of_roots (h : D.GammaEq E X) (hX : X ≠ 0)
    (hdual : 0 ∉ E.dual) (hr : D.roots = E.roots) : D = E := by
  have hd : D.dual = E.dual := by
    have he := h.2
    rw [hr] at he
    exact add_left_cancel he.symm
  have hu := h.1
  rw [monomial,monomial,hd] at hu
  have hn : (E.dual.map fun r => -X * r).prod ≠ 0 := by
    apply Multiset.prod_ne_zero
    rw [Multiset.mem_map]
    rintro ⟨r,hr',hz⟩
    exact hdual (((mul_eq_zero.mp hz).resolve_left (neg_ne_zero.mpr hX)) ▸ hr')
  have he := mul_right_cancel₀ hn hu
  cases D
  cases E
  congr

/-- If both pairs of divisors are disjoint, their signed difference
recovers the primal divisor. This is the no-cancellation step. -/
theorem GammaEq.eq_of_disjoint (h : D.GammaEq E X) (hX : X ≠ 0)
    (hdual : 0 ∉ E.dual)
    (hd : ∀ r ∈ D.roots, r ∉ D.dual) (he : ∀ r ∈ E.roots, r ∉ E.dual) : D = E := by
  classical
  apply h.eq_of_roots hX hdual
  ext r
  have hc := congrArg (Multiset.count r) h.2
  simp only [Multiset.count_add] at hc
  have hd' : D.roots.count r = 0 ∨ D.dual.count r = 0 := by
    by_cases hr : r ∈ D.roots
    · exact .inr (Multiset.count_eq_zero.mpr (hd _ hr))
    · exact .inl (Multiset.count_eq_zero.mpr hr)
  have he' : E.roots.count r = 0 ∨ E.dual.count r = 0 := by
    by_cases hr : r ∈ E.roots
    · exact .inr (Multiset.count_eq_zero.mpr (he _ hr))
    · exact .inl (Multiset.count_eq_zero.mpr hr)
  omega

/-- A possible missing primal root must also be a dual root.
A zeta witness at each such point rules out any loss for simple roots. -/
theorem Subquotient.eq_of_poles (h : D.Subquotient E X) (hX : X ≠ 0)
    (hdual : 0 ∉ E.dual)
    (hp : ∀ r ∈ E.roots, r ∈ E.dual → r ∈ D.roots ∧ E.roots.count r ≤ 1) :
    D = E := by
  apply h.gamma.eq_of_roots hX hdual
  apply le_antisymm h.primal
  apply Multiset.le_iff_count.mpr
  intro r
  have hc := congrArg (Multiset.count r) h.gamma.2
  simp only [Multiset.count_add] at hc
  by_cases hr : r ∈ E.roots
  · by_cases hd : r ∈ E.dual
    · obtain ⟨hm,hle⟩ := hp r hr hd
      exact hle.trans (Multiset.count_pos.mpr hm)
    · have hz := Multiset.count_eq_zero.mpr hd
      omega
  · simp [Multiset.count_eq_zero.mpr hr]

end Factor

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

def point (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (s : ℂ) : ℂ :=
  (residueCard F : ℂ) ^ (-s)

theorem point_ne (s : ℂ) : point F s ≠ 0 :=
  Complex.cpow_ne_zero_iff.mpr (.inl (residue_ne_zero F))

open scoped Classical in
/-- Reciprocal roots for one Tate factor, including its unramified shift. -/
def line (χ : ContinuousQuasiChar F) (π : Fˣ) (ψ : LocalAddCharData F)
    (s z : ℂ) : Factor :=
  ⟨if Unram χ then {(χ π : ℂ) * (residueCard F : ℂ) ^ (-z)} else 0,
   if Unram χ then {(χ π : ℂ) * (residueCard F : ℂ) ^ (1-z)} else 0,
   characterEps χ ψ (s + z)⟩

theorem line_L (χ : ContinuousQuasiChar F) (π : Fˣ) (ψ : LocalAddCharData F)
    (s z : ℂ) : (line χ π ψ s z).L (point F s) = characterL χ π (s + z) := by
  simp only [Factor.L,line,characterL,point]
  split_ifs <;> simp [Complex.cpow_add _ _ (residue_ne_zero F), mul_assoc, mul_comm]

/-- The product of the shifted Tate factors in the induction of a
character segment of length `m+1`. -/
def principal (χ : ContinuousQuasiChar F) (m : ℕ) (π : Fˣ) (ψ : LocalAddCharData F)
    (s : ℂ) : Factor :=
  let d := fun j : Fin (m+1) => line χ π ψ s (weight m j.val)
  ⟨(List.ofFn fun j => (d j).roots).sum,
   (List.ofFn fun j => (d j).dual).sum,
   ∏ j, (d j).eps⟩

/-- The proposed reduced pair of divisors. -/
def specialFactor (χ : ContinuousQuasiChar F) (m : ℕ) (π : Fˣ)
    (ψ : LocalAddCharData F) (s : ℂ) : Factor :=
  ⟨(line χ π ψ s ((m : ℂ)/2)).roots,
   (line χ π ψ s (-(m : ℂ)/2)).dual,
   segmentEps χ m π ψ s⟩

theorem specialFactor_L (χ : ContinuousQuasiChar F) (m : ℕ) (π : Fˣ)
    (ψ : LocalAddCharData F) (s : ℂ) :
    (specialFactor χ m π ψ s).L (point F s) = characterL χ π (s + (m : ℂ)/2) :=
  line_L _ _ ψ _ _

theorem singleton_sum {n : ℕ} (f : Fin n → ℂ) :
    (List.ofFn fun j => ({f j} : Multiset ℂ)).sum = (List.ofFn f : Multiset ℂ) := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.ofFn_succ,List.ofFn_succ, List.sum_cons, ih]; simp

/-- The consecutive numerator and dual factors agree as multisets.
The product of the units left after cancellation is `characterCorrection`. -/
theorem specialFactor_gamma (χ : ContinuousQuasiChar F) (m : ℕ) (π : Fˣ)
    (ψ : LocalAddCharData F) (s : ℂ) :
    (specialFactor χ m π ψ s).GammaEq (principal χ m π ψ s) (point F s) := by
  classical
  by_cases hu : Unram χ
  · let t : Multiset ℂ :=
      List.ofFn fun j : Fin m => (χ π : ℂ) * (residueCard F : ℂ) ^ (-weight m j.val)
    let D := specialFactor χ m π ψ s
    let E := principal χ m π ψ s
    have hr : E.roots = t + D.roots := by
      simp only [E,principal,D,specialFactor,line,if_pos hu]
      rw [List.ofFn_succ',List.concat_eq_append,List.sum_append,List.sum_singleton,
        Fin.val_last,weight_last]
      exact congrArg (· + _) (singleton_sum _)
    have hd : E.dual = D.dual + t := by
      simp only [E,principal,D,specialFactor,line,if_pos hu]
      rw [List.ofFn_succ,List.sum_cons]
      simp only [Fin.val_succ,weight_succ,show ∀ a : ℂ, 1 - (a + 1) = -a by intro a; ring,
        Fin.val_zero,show weight m 0 = -(m : ℂ) / 2 by simp [weight,neg_div]]
      exact congrArg (_ + ·) (singleton_sum _)
    have hc : (t.map fun r => -point F s * r).prod = characterCorrection χ π m s := by
      rw [characterCorrection, if_pos hu]
      unfold t
      rw [Multiset.map_coe, Multiset.prod_coe, List.map_ofFn, Fin.prod_ofFn]
      exact correction_prod _ _ _ _ (residue_ne_zero F)
    change D.GammaEq E _
    constructor
    · rw [Factor.monomial,Factor.monomial,hd,Multiset.map_add,Multiset.prod_add,hc]
      simp only [D,specialFactor,segmentEps,E,principal,line]
      ring
    · rw [hr,hd]; ac_rfl
  · simp [Factor.GammaEq, Factor.monomial, specialFactor, principal, line,
      hu, segmentEps,characterCorrection]

theorem specialFactor_bounded (χ : ContinuousQuasiChar F) (m : ℕ) (π : Fˣ)
    (ψ : LocalAddCharData F) (s : ℂ) :
    (∀ r ∈ (specialFactor χ m π ψ s).roots, ‖r‖ ≤ ‖(χ π : ℂ)‖) ∧
    ∀ r ∈ (specialFactor χ m π ψ s).dual, ‖(χ π : ℂ)‖ < ‖r‖ := by
  have hq := one_lt_residueCard F
  have hq' : 1 < (residueCard F : ℝ) := by exact_mod_cast hq
  by_cases hu : Unram χ
  · simp only [specialFactor,line,if_pos hu,Multiset.mem_singleton,forall_eq,
      norm_mul,Complex.norm_natCast_cpow_of_pos (Nat.zero_lt_of_lt hq)]
    constructor
    · apply mul_le_of_le_one_right (norm_nonneg _)
      apply Real.rpow_le_one_of_one_le_of_nonpos hq'.le
      simp
      positivity
    · apply lt_mul_of_one_lt_right (norm_pos_iff.mpr (χ π).ne_zero)
      apply Real.one_lt_rpow hq'
      simp only [Complex.add_re, Complex.one_re, Complex.div_ofNat_re,
        Complex.natCast_re, neg_div, sub_neg_eq_add]
      positivity
  · simp [specialFactor,line,hu]

theorem specialFactor_dual_ne (χ : ContinuousQuasiChar F) (m : ℕ) (π : Fˣ)
    (ψ : LocalAddCharData F) (s : ℂ) : 0 ∉ (specialFactor χ m π ψ s).dual := by
  intro h
  have ht := (specialFactor_bounded χ m π ψ s).2 _ h
  rw [norm_zero] at ht
  exact (norm_nonneg _).not_gt ht

/-- The segment calculation from the functional equation and the
unitary convergence region, after rescaling by the common twist. -/
theorem steinberg_of_convergence (χ : ContinuousQuasiChar F) (m : ℕ) (π : Fˣ)
    (ψ : LocalAddCharData F) (s : ℂ) (D : Factor)
    (h : D.GammaEq (principal χ m π ψ s) (point F s))
    (hr : ∀ r ∈ D.roots, ‖r‖ ≤ ‖(χ π : ℂ)‖)
    (hd : ∀ r ∈ D.dual, ‖(χ π : ℂ)‖ < ‖r‖) :
    D = specialFactor χ m π ψ s := by
  obtain ⟨hu,hv⟩ := specialFactor_bounded χ m π ψ s
  exact (h.trans (specialFactor_gamma χ m π ψ s).symm).eq_of_disjoint (point_ne _)
    (specialFactor_dual_ne _ _ _ _ _) (fun r a b => (hr r a).not_gt (hd r b))
      (fun r a b => (hu r a).not_gt (hv r b))

end
end GL3LLC.Full.LocalStandard

