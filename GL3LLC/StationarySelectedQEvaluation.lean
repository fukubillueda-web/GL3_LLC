import GL3LLC.StationaryFieldFormalEvaluation
import Mathlib.Tactic

open LanglandsFirstMainLemma

namespace GL3LLC.StationaryFieldFormalEvaluation

open GL3LLC.LocalCorrectionCharacter

set_option maxHeartbeats 1000000

theorem exists_stationary_teich_representative
    (K : Type*) [Field K] [CharZero K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (e : ℤ) (he : 0 < e)
    (h3 : ord K (3 : K) = (e : WithTop ℤ))
    (j d : ℕ) (hjd : j ≤ d)
    (hprec : (((d - j + 1 : ℕ) : ℤ)) ≤ e)
    (pi : ringOfIntegers K)
    (hpi : (ValuativeRel.valuation K).IsUniformizer (pi : K))
    (x : K) (hx : x ∈ lattice K (j : ℤ)) :
    ∃ p : Polynomial (ResidueField K),
      p.natDegree < d - j + 1 ∧
      x -
        (ringPolynomialOfPolynomial K (d - j + 1) pi p : K) *
          (pi : K) ^ j ∈
        lattice K ((d + 1 : ℕ) : ℤ) := by
  let N : ℕ := d - j + 1
  have hNpos : 0 < N := by
    dsimp [N]
    omega
  have hpiord : ord K (pi : K) = (1 : WithTop ℤ) := ord_uniformizer K hpi
  have hpi0 : (pi : K) ≠ 0 :=
    (ord_ne_top_iff K).1 (by rw [hpiord]; simp)
  have hinv :
      ((pi : K) ^ j)⁻¹ ∈ lattice K (-(j : ℤ)) := by
    rw [mem_lattice, ord_inv, ord_pow, hpiord]
    simp
  have hy0 :
      x * ((pi : K) ^ j)⁻¹ ∈ lattice K 0 := by
    have hmul := mul_mem_lattice K hx hinv
    have hdepth : (j : ℤ) + (-(j : ℤ)) = 0 := by ring
    rw [hdepth] at hmul
    exact hmul
  let y : ringOfIntegers K :=
    ⟨x * ((pi : K) ^ j)⁻¹, (mem_lattice_zero_iff K).1 hy0⟩
  obtain ⟨p, hp, hdiff⟩ :=
    exists_ringPolynomial_congruent_to_integral
      K e he h3 N hNpos (by simpa [N] using hprec) pi hpi y
  have hnum :
      ((y : ringOfIntegers K) : K) -
          (ringPolynomialOfPolynomial K N pi p : K) ∈
        lattice K (N : ℤ) := by
    exact (mem_maximalIdeal_pow_iff_mem_lattice K N
      (y - ringPolynomialOfPolynomial K N pi p)).1 hdiff
  have hpipow :
      (pi : K) ^ j ∈ lattice K (j : ℤ) := by
    rw [mem_lattice, ord_pow, hpiord]
    simp
  have hmul := mul_mem_lattice K hnum hpipow
  have hdepth :
      (N : ℤ) + (j : ℤ) = ((d + 1 : ℕ) : ℤ) := by
    dsimp [N]
    push_cast
    omega
  rw [hdepth] at hmul
  refine ⟨p, by simpa [N] using hp, ?_⟩
  have hy :
      ((y : ringOfIntegers K) : K) =
        x * ((pi : K) ^ j)⁻¹ := rfl
  rw [hy] at hmul
  have hid :
      (x * ((pi : K) ^ j)⁻¹ -
          (ringPolynomialOfPolynomial K N pi p : K)) *
          (pi : K) ^ j =
        x -
          (ringPolynomialOfPolynomial K N pi p : K) *
            (pi : K) ^ j := by
    field_simp [hpi0]
  rw [hid] at hmul
  simpa [N] using hmul

theorem phase_agreement_finset_sum
    (K : Type*) [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (j : Int)
    {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (term : ι → K)
    (phi psi : K → Complex)
    (hphi0 : phi 0 = 1) (hpsi0 : psi 0 = 1)
    (hphiAdd : ∀ x y : K,
      x ∈ lattice K j → y ∈ lattice K j →
        phi (x + y) = phi x * phi y)
    (hpsiAdd : ∀ x y : K,
      x ∈ lattice K j → y ∈ lattice K j →
        psi (x + y) = psi x * psi y)
    (hterm : ∀ i ∈ s, term i ∈ lattice K j)
    (hagrees : ∀ i ∈ s, phi (term i) = psi (term i)) :
    phi (∑ i ∈ s, term i) = psi (∑ i ∈ s, term i) := by
  classical
  have hpair :
      (∑ i ∈ s, term i) ∈ lattice K j ∧
        phi (∑ i ∈ s, term i) = psi (∑ i ∈ s, term i) := by
    revert hterm hagrees
    refine Finset.induction_on s ?_ ?_
    · intro _ _
      constructor
      · simp [mem_lattice]
      · simp [hphi0, hpsi0]
    · intro a t ha ih hterm' hagrees'
      have haMem : term a ∈ lattice K j :=
        hterm' a (by simp)
      have hrest := ih
        (fun i hi => hterm' i (by simp [hi]))
        (fun i hi => hagrees' i (by simp [hi]))
      have hsumMem : term a + ∑ i ∈ t, term i ∈ lattice K j :=
        add_mem_lattice K haMem hrest.1
      have hphi :=
        hphiAdd (term a) (∑ i ∈ t, term i) haMem hrest.1
      have hpsi :=
        hpsiAdd (term a) (∑ i ∈ t, term i) haMem hrest.1
      have haEq : phi (term a) = psi (term a) :=
        hagrees' a (by simp)
      constructor
      · simpa [Finset.sum_insert ha] using hsumMem
      · simp only [Finset.sum_insert ha]
        rw [hphi, hpsi, haEq, hrest.2]
  exact hpair.2

theorem phase_agreement_of_deep_remainder
    (K : Type*) [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (j n : Int) (hjn : j ≤ n)
    (phi psi : K → Complex)
    (hphiAdd : ∀ x y : K,
      x ∈ lattice K j → y ∈ lattice K j →
        phi (x + y) = phi x * phi y)
    (hpsiAdd : ∀ x y : K,
      x ∈ lattice K j → y ∈ lattice K j →
        psi (x + y) = psi x * psi y)
    (hphiTriv : ∀ z : K, z ∈ lattice K n → phi z = 1)
    (hpsiTriv : ∀ z : K, z ∈ lattice K n → psi z = 1)
    (x model : K)
    (hx : x ∈ lattice K j)
    (hmodel : model ∈ lattice K j)
    (herr : x - model ∈ lattice K n)
    (hmodelEq : phi model = psi model) :
    phi x = psi x := by
  let err := x - model
  have herrj : err ∈ lattice K j :=
    lattice_antitone K hjn herr
  have hxEq : model + err = x := by
    dsimp [err]
    ring
  have hphi := hphiAdd model err hmodel herrj
  have hpsi := hpsiAdd model err hmodel herrj
  rw [hxEq, hphiTriv err herr, mul_one] at hphi
  rw [hxEq, hpsiTriv err herr, mul_one] at hpsi
  exact hphi.trans (hmodelEq.trans hpsi.symm)

theorem phase_agreement_on_stationary_lattice_of_monomials
    (K : Type*) [Field K] [CharZero K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (e : Int) (he : 0 < e)
    (h3 : ord K (3 : K) = (e : WithTop Int))
    (j d : Nat) (hjd : j ≤ d)
    (hprec : (((d - j + 1 : Nat) : Int)) ≤ e)
    (pi : ringOfIntegers K)
    (hpi : (ValuativeRel.valuation K).IsUniformizer (pi : K))
    (phi psi : K → Complex)
    (hphi0 : phi 0 = 1) (hpsi0 : psi 0 = 1)
    (hphiAdd : ∀ x y : K,
      x ∈ lattice K (j : Int) → y ∈ lattice K (j : Int) →
        phi (x + y) = phi x * phi y)
    (hpsiAdd : ∀ x y : K,
      x ∈ lattice K (j : Int) → y ∈ lattice K (j : Int) →
        psi (x + y) = psi x * psi y)
    (hphiTriv : ∀ z : K,
      z ∈ lattice K ((d + 1 : Nat) : Int) → phi z = 1)
    (hpsiTriv : ∀ z : K,
      z ∈ lattice K ((d + 1 : Nat) : Int) → psi z = 1)
    (hmono : ∀ (i : Nat), i < d - j + 1 → ∀ z : ResidueField K,
      phi ((teichmuller K z : K) * (pi : K) ^ (j + i)) =
        psi ((teichmuller K z : K) * (pi : K) ^ (j + i))) :
    ∀ x : K, x ∈ lattice K (j : Int) → phi x = psi x := by
  intro x hx
  obtain ⟨p, hp, herr⟩ :=
    exists_stationary_teich_representative
      K e he h3 j d hjd hprec pi hpi x hx
  let N : Nat := d - j + 1
  let term : Nat → K := fun i =>
    (teichmuller K (p.coeff i) : K) * (pi : K) ^ (j + i)
  let model : K :=
    (ringPolynomialOfPolynomial K N pi p : K) * (pi : K) ^ j
  have hNpos : 0 < N := by
    dsimp [N]
    omega
  have hterm : ∀ i ∈ Finset.range N,
      term i ∈ lattice K (j : Int) := by
    intro i hi
    have hiN : i < N := Finset.mem_range.mp hi
    have hteich : (teichmuller K (p.coeff i) : K) ∈ lattice K 0 := by
      exact (mem_lattice_zero_iff K).2 (teichmuller K (p.coeff i)).property
    have hpipow :
        (pi : K) ^ (j + i) ∈ lattice K (((j + i : Nat) : Int)) := by
      rw [mem_lattice, ord_pow, ord_uniformizer K hpi]
      simp
    have hm := mul_mem_lattice K hteich hpipow
    have hjle : (j : Int) ≤ ((j + i : Nat) : Int) := by
      exact_mod_cast Nat.le_add_right j i
    exact lattice_antitone K hjle (by simpa [term] using hm)
  have hmodelEqSum :
      model = ∑ i ∈ Finset.range N, term i := by
    dsimp [model, term, N]
    unfold ringPolynomialOfPolynomial
    push_cast
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    rw [pow_add]
    ring
  have hmodelMem : model ∈ lattice K (j : Int) := by
    rw [hmodelEqSum]
    have hsum :
        ∀ s : Finset Nat,
          (∀ i ∈ s, term i ∈ lattice K (j : Int)) →
            (∑ i ∈ s, term i) ∈ lattice K (j : Int) := by
      intro s hs
      induction s using Finset.induction_on with
      | empty =>
          simp [mem_lattice]
      | @insert a s ha ih =>
          rw [Finset.sum_insert ha]
          exact add_mem_lattice K
            (hs a (by simp))
            (ih (fun i hi => hs i (by simp [hi])))
    exact hsum (Finset.range N) hterm
  have hmodelAgreement : phi model = psi model := by
    rw [hmodelEqSum]
    exact phase_agreement_finset_sum
      K (j : Int) (Finset.range N) term phi psi
      hphi0 hpsi0 hphiAdd hpsiAdd hterm
      (by
        intro i hi
        exact hmono i (by simpa [N] using Finset.mem_range.mp hi) (p.coeff i))
  have herr' : x - model ∈ lattice K ((d + 1 : Nat) : Int) := by
    dsimp [model, N]
    simpa using herr
  exact phase_agreement_of_deep_remainder
    K (j : Int) ((d + 1 : Nat) : Int)
      (by exact_mod_cast Nat.le_trans hjd (Nat.le_succ d))
      phi psi hphiAdd hpsiAdd hphiTriv hpsiTriv
      x model hx hmodelMem herr' hmodelAgreement

end GL3LLC.StationaryFieldFormalEvaluation
