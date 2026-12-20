import GL3LLC.WittGhost

/-!
# Polar Witt characters on parameter powers and constants

The ghost of the coefficientwise lift has strictly negative exponents.
The logarithmic differential of a lifted monomial is an integral
multiple of dt/t, so its product with the ghost has zero residue.
-/

open LanglandsFirstMainLemma
open scoped LaurentSeries GL3LLC.CloseFields

namespace GL3LLC.WittPolar
open WittLift HahnSeries
variable {k : Type} [Field k] [Finite k] [CharP k 3] {n : ℕ}

private theorem negative_pow {R : Type} [CommRing R] (f : R⸨X⸩)
    (hf : ∀ i ∈ f.support, i < (0 : ℤ)) (r : ℕ) (hr : 0 < r) :
    ∀ i ∈ (f^r).support, i < (0 : ℤ) := by
  induction r with
  | zero => omega
  | succ r ih =>
    rcases Nat.eq_zero_or_pos r with rfl | hr'
    · simpa using hf
    intro i hi
    rw [pow_succ] at hi
    have h := support_mul_subset hi
    rw [Set.mem_add] at h
    obtain ⟨j,hj,l,hl,rfl⟩ := h
    exact add_neg (ih hr' j hj) (hf l hl)

omit [Finite k] [CharP k 3] in
/-- Positive powers preserve strict negativity of the Laurent exponents
in the lifted polar coordinates. -/
theorem polar_ghost (a : Vector k n) (ha : Standard a) (j : ℤ) (hj : 0 ≤ j) :
    (ghost fun i => WittLift.lift (a.coeff i)).coeff j = 0 := by
  rw [ghost, coeff_sum]
  apply Finset.sum_eq_zero
  intro i _
  have hf : ∀ l ∈ (WittLift.lift (a.coeff i)).support, l < (0:ℤ) := by
    rw [lift_support]
    exact fun l hl => (ha i l ((mem_support _ _).mp hl)).1
  have hpow := negative_pow _ hf (3^(n-i.val)) (by positivity)
  have hz : ((WittLift.lift (a.coeff i))^(3^(n-i.val))).coeff j = 0 := by
    by_contra hn
    exact (hpow j ((mem_support _ _).mpr hn)).not_ge hj
  rw [← show HahnSeries.C (Γ := ℤ) ((3 : WittVector 3 k)^i.val) = 3^i.val by
    rw [map_pow, map_ofNat], C_apply, coeff_single_mul, sub_zero, hz, mul_zero]

private theorem derivative_single {R : Type} [CommRing R] (j : ℤ) (b : R) :
    WittLift.derivation R (single j b) = single (j-1) ((j:R) * b) := by
  ext i
  rw [derivation_coeff,coeff_single,coeff_single]
  by_cases h : i+1 = j
  · subst j
    simp
  rw [if_neg h, if_neg (by omega),mul_zero]

private theorem character_monomial_aux (a : Vector k n) (j : ℤ) (hj : j = 0 ∨ Standard a)
    (b : k) (u : k⸨X⸩ˣ) (hu : (u : k⸨X⸩) = single j b) :
    character a u = 1 := by
  have hb : b ≠ 0 := by
    intro he
    exact u.ne_zero (by rw [hu, he]; simp)
  let c := WittVector.teichmuller 3 b
  let d := WittVector.teichmuller 3 b⁻¹
  let X := single j c
  let Y := single (-j) d
  let A := fun i => WittLift.lift (a.coeff i)
  have hx : red k X = (u : k⸨X⸩) := by
    rw [hu]
    ext i
    rw [red_coeff]
    by_cases h : i = j <;> simp [X,c,h]
  have hy : X * Y = 1 := by
    unfold X Y
    rw [single_mul_single, add_neg_cancel, show c*d = 1 by
        unfold c d
        rw [← map_mul, mul_inv_cancel₀ hb, map_one], single_zero_one]
  have hz : (ghost A * WittLift.derivation (WittVector 3 k) X * Y).coeff (-1) =
      ((3 : (WittVector 3 k)⸨X⸩)^n * 0).coeff (-1) := by
    unfold X Y
    rw [derivative_single, coeff_mul_single, coeff_mul_single, mul_zero, coeff_zero,
      show -1 - -j - (j-1) = 0 by omega]
    rcases hj with rfl | ha
    · simp
    rw [show (ghost A).coeff 0 = 0 from polar_ghost a ha 0 le_rfl, zero_mul, zero_mul]
  rw [ghost_residue _ _ (character_spec a) A (fun _ => red_lift _) u X Y 0 hx hy hz,
    map_zero, coeff_zero, AddChar.map_zero_eq_one]

/-- No constant term of the ghost survives against the logarithmic
derivative of a monomial. -/
theorem character_monomial (a : Vector k n) (ha : Standard a) (j : ℤ)
    (b : k) (u : k⸨X⸩ˣ) (hu : (u : k⸨X⸩) = single j b) :
    character a u = 1 :=
  character_monomial_aux a j (Or.inr ha) b u hu

theorem character_uniformizer (a : Vector k n) (ha : Standard a)
    (u : k⸨X⸩ˣ) (hu : (u : k⸨X⸩) = single 1 1) : character a u = 1 :=
  character_monomial a ha 1 1 u hu

/-- For a constant the logarithmic derivative itself vanishes. -/
theorem character_constant (a : Vector k n) (b : k)
    (u : k⸨X⸩ˣ) (hu : (u : k⸨X⸩) = HahnSeries.C b) : character a u = 1 :=
  character_monomial_aux a 0 (Or.inl rfl) b u (hu.trans (C_apply b))

/-- Standard polar characters are trivial on the product of the
parameter powers and the constant units. -/
theorem character_tame_part (a : Vector k n) (ha : Standard a)
    (u : k⸨X⸩ˣ) (hu : (u : k⸨X⸩) = single 1 1) (j : ℤ)
    (b : k) (v : k⸨X⸩ˣ) (hv : (v : k⸨X⸩) = HahnSeries.C b) :
    character a (u^j * v) = 1 := by
  rw [map_mul, map_zpow, character_uniformizer a ha u hu, character_constant a b v hv,
    one_zpow, mul_one]

end GL3LLC.WittPolar
