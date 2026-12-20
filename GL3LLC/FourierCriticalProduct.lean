import GL3LLC.FourierJetTrace

/-!
# Polynomial evaluation and the product over nonzero critical points

The normalized irreducible factors give the closed points, with their
multiplicities. The factor X contributes one to the character product.
The scalar from the other factors can therefore be evaluated on the entire
polynomial using only its degree and its leading coefficient.
-/

open LanglandsFirstMainLemma
open scoped Polynomial Classical
open scoped LaurentSeries GL3LLC.CloseFields

namespace GL3LLC.Fourier

open UniqueFactorizationMonoid

noncomputable section

variable {k : Type} [Field k]

/-- Evaluation at the Laurent parameter. -/
def polynomialEval (k : Type) [Field k] : k[X] →+* k⸨X⸩ :=
  Polynomial.eval₂RingHom HahnSeries.C (parameterUnit k : k⸨X⸩)

theorem polynomialEval_injective : Function.Injective (polynomialEval k) := by
  have he : polynomialEval k =
      (HahnSeries.ofPowerSeries ℤ k).comp Polynomial.coeToPowerSeries.ringHom := by
    apply Polynomial.ringHom_ext
    · intro a
      rw [polynomialEval, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, RingHom.comp_apply,
        Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C, HahnSeries.ofPowerSeries_C]
    · rw [polynomialEval, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, RingHom.comp_apply,
        Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X, HahnSeries.ofPowerSeries_X,
        parameterUnit_val]
  rw [he]
  exact (HahnSeries.ofPowerSeries_injective (Γ := ℤ)).comp (Polynomial.coe_injective k)

theorem polynomialEval_ne_zero (P : k[X]) (hp : P ≠ 0) : polynomialEval k P ≠ 0 :=
  (map_ne_zero_iff (polynomialEval k) polynomialEval_injective).mpr hp

/-- Evaluation as a Laurent unit on nonzero polynomials, extended by one at zero.
All polynomials indexing the product below are irreducible, hence nonzero. -/
def polynomialUnit (P : k[X]) : k⸨X⸩ˣ :=
  if h : P = 0 then 1 else Units.mk0 (polynomialEval k P) (polynomialEval_ne_zero P h)

theorem polynomialUnit_val (P : k[X]) (hp : P ≠ 0) :
    (polynomialUnit P : k⸨X⸩) = polynomialEval k P := by
  rw [polynomialUnit, dif_neg hp]
  rfl

theorem polynomialUnit_mul (P Q : k[X]) (hp : P ≠ 0) (hq : Q ≠ 0) :
    polynomialUnit (P * Q) = polynomialUnit P * polynomialUnit Q := by
  apply Units.ext
  rw [Units.val_mul, polynomialUnit_val _ (mul_ne_zero hp hq), polynomialUnit_val _ hp,
    polynomialUnit_val _ hq, map_mul]

theorem polynomialUnit_X : polynomialUnit (Polynomial.X : k[X]) = parameterUnit k := by
  apply Units.ext
  rw [polynomialUnit_val _ Polynomial.X_ne_zero, polynomialEval, Polynomial.coe_eval₂RingHom,
    Polynomial.eval₂_X]

theorem polynomialUnit_C (a : k) (ha : a ≠ 0) :
    polynomialUnit (Polynomial.C a) = constantUnit k (Units.mk0 a ha) := by
  apply Units.ext
  rw [polynomialUnit_val _ (Polynomial.C_ne_zero.mpr ha), polynomialEval,
    Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
  rfl

def criticalFactors (H : k[X]) : Finset k[X] :=
  (normalizedFactors H).toFinset.erase Polynomial.X

def criticalMultiplicity (H P : k[X]) : ℕ := (normalizedFactors H).count P

theorem criticalFactors_spec {H P : k[X]} (hP : P ∈ criticalFactors H) :
    P.Monic ∧ Irreducible P ∧ P ∣ H ∧ P ≠ Polynomial.X ∧ 0 < criticalMultiplicity H P := by
  obtain ⟨hn,h⟩ := Finset.mem_erase.mp hP
  have hp := Multiset.mem_toFinset.mp h
  have hi := irreducible_of_normalized_factor P hp
  exact ⟨(Polynomial.normalize_eq_self_iff_monic hi.ne_zero).mp (normalize_normalized_factor P hp),
    hi, dvd_of_mem_normalizedFactors hp, hn, Multiset.count_pos.mpr hp⟩

theorem mem_criticalFactors_iff {H P : k[X]} (hH : H ≠ 0) :
    P ∈ criticalFactors H ↔ P.Monic ∧ Irreducible P ∧ P ∣ H ∧ P ≠ Polynomial.X := by
  rw [criticalFactors, Finset.mem_erase, Multiset.mem_toFinset, mem_normalizedFactors_iff' hH]
  exact ⟨fun ⟨hne,hi,hn,hp⟩ =>
    ⟨(Polynomial.normalize_eq_self_iff_monic hi.ne_zero).mp hn, hi, hp, hne⟩,
    fun ⟨hm,hi,hp,hne⟩ =>
    ⟨hne, hi, (Polynomial.normalize_eq_self_iff_monic hi.ne_zero).mpr hm, hp⟩⟩

/-- Separating the leading scalar from the monic factors. -/
theorem polynomial_factorization (H : k[X]) (hH : H ≠ 0) :
    H = Polynomial.C H.leadingCoeff * (normalizedFactors H).prod := by
  have hm : (normalizedFactors H).prod.Monic := by
    rw [prod_normalizedFactors_eq hH]
    exact Polynomial.monic_normalize hH
  obtain ⟨u,hu⟩ := prod_normalizedFactors hH
  obtain ⟨a,_,ha⟩ := Polynomial.isUnit_iff.mp u.isUnit
  rw [← ha, mul_comm] at hu
  have hc := congrArg Polynomial.leadingCoeff hu
  rw [Polynomial.leadingCoeff_mul, hm.leadingCoeff, mul_one, Polynomial.leadingCoeff_C] at hc
  rw [← hc]
  exact hu.symm

variable (φ : k⸨X⸩ˣ →* ℂˣ)

/-- Contributions of all nonzero closed points, weighted by multiplicity. -/
def criticalProduct (H : k[X]) : ℂˣ :=
  ∏ P ∈ criticalFactors H, (φ (parameterUnit k)^P.natDegree / φ (polynomialUnit P)) ^
    criticalMultiplicity H P

private theorem factor_product (s : Multiset k[X]) (hs : 0 ∉ s) :
    (s.map (fun P => φ (parameterUnit k)^P.natDegree / φ (polynomialUnit P))).prod =
      φ (parameterUnit k)^s.prod.natDegree / φ (polynomialUnit s.prod) := by
  induction s using Multiset.induction_on with
  | empty =>
    have h1 : polynomialUnit (1 : k[X]) = 1 := by
      apply Units.ext
      rw [polynomialUnit_val _ one_ne_zero, map_one, Units.val_one]
    simp [h1]
  | @cons P s ih =>
    have hp : P ≠ 0 := fun h => hs (h ▸ Multiset.mem_cons_self P s)
    have hs' : 0 ∉ s := fun h => hs (Multiset.mem_cons_of_mem h)
    have hprod := Multiset.prod_ne_zero hs'
    rw [Multiset.map_cons, Multiset.prod_cons, ih hs', Multiset.prod_cons,
      Polynomial.natDegree_mul hp hprod, polynomialUnit_mul _ _ hp hprod,
      map_mul, pow_add, div_mul_div_comm]

theorem criticalProduct_eq (H : k[X]) (hH : H ≠ 0) :
    criticalProduct φ H =
      φ (constantUnit k (Units.mk0 H.leadingCoeff (Polynomial.leadingCoeff_ne_zero.mpr hH)) *
        parameterUnit k ^ H.natDegree) / φ (polynomialUnit H) := by
  have h0 : 0 ∉ normalizedFactors H := fun h => (irreducible_of_normalized_factor 0 h).ne_zero rfl
  have hp := Multiset.prod_ne_zero h0
  have hc := Polynomial.leadingCoeff_ne_zero.mpr hH
  have hP : polynomialUnit H =
      constantUnit k (Units.mk0 H.leadingCoeff hc) * polynomialUnit (normalizedFactors H).prod := by
    exact (congrArg polynomialUnit (polynomial_factorization H hH)).trans
      ((polynomialUnit_mul _ _ (Polynomial.C_ne_zero.mpr hc) hp).trans
        (by rw [polynomialUnit_C _ hc]))
  have hd : H.natDegree = (normalizedFactors H).prod.natDegree :=
    (congrArg Polynomial.natDegree (polynomial_factorization H hH)).trans
      (Polynomial.natDegree_C_mul hc)
  have he := factor_product φ _ h0
  rw [Finset.prod_multiset_map_count] at he
  unfold criticalProduct criticalFactors criticalMultiplicity
  rw [Finset.prod_erase _ (by
      rw [polynomialUnit_X, Polynomial.natDegree_X, pow_one, div_self', one_pow]),
    he, hP, hd, map_mul, map_mul, map_pow, mul_div_mul_left_eq_div]

theorem critical_leading_nonzero (f : k[X]) (n : ℕ) (hn : 0 < n) (hd : f.natDegree = n)
    (hp : ¬ ringChar k ∣ n) : (n : k) * f.leadingCoeff ≠ 0 :=
  mul_ne_zero ((CharP.cast_eq_zero_iff k (ringChar k) n).not.mpr hp)
    (Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.ne_zero_of_natDegree_gt (show 0 < f.natDegree by omega)))

theorem critical_derivative_spec (f : k[X]) (n : ℕ) (hn : 0 < n) (hd : f.natDegree = n)
    (hp : ¬ ringChar k ∣ n) :
    Polynomial.derivative f ≠ 0 ∧ (Polynomial.derivative f).natDegree = n - 1 ∧
    (Polynomial.derivative f).leadingCoeff = (n : k) * f.leadingCoeff := by
  have hc : (Polynomial.derivative f).coeff (n - 1) = (n : k) * f.leadingCoeff := by
    rw [Polynomial.coeff_derivative, Nat.sub_add_cancel hn, ← Nat.cast_add_one,
      Nat.sub_add_cancel hn, ← hd, mul_comm]
    rfl
  have hdeg := Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    (show (Polynomial.derivative f).natDegree ≤ n - 1 by
      rw [← hd]; exact Polynomial.natDegree_derivative_le f)
    (hc.symm ▸ critical_leading_nonzero f n hn hd hp)
  have hl : (Polynomial.derivative f).leadingCoeff = (n : k) * f.leadingCoeff := by
    rw [Polynomial.leadingCoeff, hdeg, hc]
  exact ⟨Polynomial.leadingCoeff_ne_zero.mp
    (hl.symm ▸ critical_leading_nonzero f n hn hd hp), hdeg, hl⟩

theorem criticalProduct_derivative (f : k[X]) (n : ℕ) (hn : 0 < n) (hd : f.natDegree = n)
    (hp : ¬ ringChar k ∣ n) :
    criticalProduct φ (Polynomial.derivative f) =
      φ (constantUnit k (Units.mk0 ((n : k) * f.leadingCoeff)
        (critical_leading_nonzero f n hn hd hp)) * parameterUnit k ^ (n - 1)) /
          φ (polynomialUnit (Polynomial.derivative f)) := by
  obtain ⟨hz,hd',hl⟩ := critical_derivative_spec f n hn hd hp
  have hu : Units.mk0 _ (Polynomial.leadingCoeff_ne_zero.mpr hz) =
      Units.mk0 _ (critical_leading_nonzero f n hn hd hp) := Units.ext hl
  rw [criticalProduct_eq φ _ hz, hu, hd']

/-- Cancellation in the polynomial derivative formula when the local line
ratios at each nonzero closed point are known. -/
theorem derivative_ratio (f : k[X]) (n : ℕ) (hn : 0 < n) (hd : f.natDegree = n)
    (hp : ¬ ringChar k ∣ n) (η : k[X] → ℂˣ)
    (hη : ∀ P ∈ criticalFactors (Polynomial.derivative f),
      η P = φ (parameterUnit k)^P.natDegree / φ (polynomialUnit P)) :
    φ (constantUnit k (Units.mk0 ((n : k) * f.leadingCoeff)
        (critical_leading_nonzero f n hn hd hp)) * parameterUnit k ^ (n - 1)) /
      (∏ P ∈ criticalFactors (Polynomial.derivative f),
        η P ^ criticalMultiplicity (Polynomial.derivative f) P) =
      φ (polynomialUnit (Polynomial.derivative f)) := by
  have he : (∏ P ∈ criticalFactors (Polynomial.derivative f),
        η P ^ criticalMultiplicity (Polynomial.derivative f) P) =
      criticalProduct φ (Polynomial.derivative f) :=
    Finset.prod_congr rfl fun P hP => congrArg (fun x : ℂˣ => x ^ _) (hη P hP)
  rw [he, criticalProduct_derivative φ f n hn hd hp, div_div_cancel]

end

end GL3LLC.Fourier
