import Lean.Elab.Tactic.Omega

namespace GL3LLC.CubicStationaryArithmetic

def S (m d : Nat) : Nat := max m (3*d)
def nstar (m w d : Nat) : Nat := S m d - w
def kstar (m w d : Nat) : Nat := S m d - w - d
def statDepth (m w d : Nat) : Nat :=
  min (kstar m w d) ((nstar m w d + 1) / 2)
def jmin (m w : Nat) : Nat := (2*m + 2) / 3 - w
def corrR (m w : Nat) : Nat := (3*w - m) / 3

theorem three_not_dvd_neq_three_mul
    {m d : Nat} (hprime : ¬ 3 ∣ m) : m ≠ 3*d := by
  intro h
  apply hprime
  exact ⟨d, by omega⟩

theorem stationary_basic
    {m w d : Nat}
    (hm : 0 < m) (hw : 0 < w)
    (hmw : 2*w ≤ m) (hprime : ¬ 3 ∣ m) :
    d < nstar m w d ∧
    0 < statDepth m w d ∧
    nstar m w d < 3 * statDepth m w d ∧
    d < 2 * statDepth m w d := by
  have hneq : m ≠ 3*d := three_not_dvd_neq_three_mul hprime
  by_cases hlo : 3*d < m
  · have hS : S m d = m := by
      unfold S
      exact Nat.max_eq_left (by omega)
    rw [statDepth, kstar, nstar, hS]
    by_cases hk :
        m - w - d ≤ (m - w + 1) / 2
    · rw [Nat.min_eq_left hk]
      omega
    · rw [Nat.min_eq_right (by omega)]
      omega
  · have hhi : m < 3*d := by omega
    have hS : S m d = 3*d := by
      unfold S
      exact Nat.max_eq_right (by omega)
    rw [statDepth, kstar, nstar, hS]
    by_cases hk :
        3*d - w - d ≤ (3*d - w + 1) / 2
    · rw [Nat.min_eq_left hk]
      omega
    · rw [Nat.min_eq_right (by omega)]
      omega

theorem stationary_trace_bound
    {m w d : Nat}
    (hm : 0 < m) (hw : 0 < w)
    (hmw : 2*w ≤ m) (hprime : ¬ 3 ∣ m) :
    d / 2 + 1 ≤ (statDepth m w d + w + 2) / 3 := by
  have hneq : m ≠ 3*d := three_not_dvd_neq_three_mul hprime
  by_cases hlo : 3*d < m
  · have hS : S m d = m := by
      unfold S
      exact Nat.max_eq_left (by omega)
    rw [statDepth, kstar, nstar, hS]
    by_cases hk :
        m - w - d ≤ (m - w + 1) / 2
    · rw [Nat.min_eq_left hk]
      omega
    · rw [Nat.min_eq_right (by omega)]
      omega
  · have hhi : m < 3*d := by omega
    have hS : S m d = 3*d := by
      unfold S
      exact Nat.max_eq_right (by omega)
    rw [statDepth, kstar, nstar, hS]
    by_cases hk :
        3*d - w - d ≤ (3*d - w + 1) / 2
    · rw [Nat.min_eq_left hk]
      omega
    · rw [Nat.min_eq_right (by omega)]
      omega

theorem normalized_depth
    {m w d : Nat}
    (hw : 0 < w)
    (hmw : 2*w ≤ m) (hm3w : m < 3*w)
    (hprime : ¬ 3 ∣ m) :
    jmin m w ≤ statDepth m w d ∧
    2 * jmin m w ≤ m - w + 1 ∧
    m - w + 1 ≤ nstar m w d + 1 := by
  have hneq : m ≠ 3*d := three_not_dvd_neq_three_mul hprime
  have hm : 0 < m := by omega
  by_cases hlo : 3*d < m
  · have hS : S m d = m := by
      unfold S
      exact Nat.max_eq_left (by omega)
    rw [statDepth, kstar, nstar, jmin, hS]
    by_cases hk :
        m - w - d ≤ (m - w + 1) / 2
    · rw [Nat.min_eq_left hk]
      omega
    · rw [Nat.min_eq_right (by omega)]
      omega
  · have hhi : m < 3*d := by omega
    have hS : S m d = 3*d := by
      unfold S
      exact Nat.max_eq_right (by omega)
    rw [statDepth, kstar, nstar, jmin, hS]
    by_cases hk :
        3*d - w - d ≤ (3*d - w + 1) / 2
    · rw [Nat.min_eq_left hk]
      omega
    · rw [Nat.min_eq_right (by omega)]
      omega

theorem low_stationary_implies_kstar
    {m w d : Nat}
    (hm : 0 < m) (hw : 0 < w)
    (hmw : 2*w ≤ m) (hprime : ¬ 3 ∣ m)
    (hj : statDepth m w d ≤ d) :
    statDepth m w d = kstar m w d := by
  have hneq : m ≠ 3*d := three_not_dvd_neq_three_mul hprime
  unfold statDepth at hj ⊢
  by_cases hk : kstar m w d ≤ (nstar m w d + 1)/2
  · exact Nat.min_eq_left hk
  · have hmin : min (kstar m w d) ((nstar m w d + 1)/2) =
        (nstar m w d + 1)/2 := Nat.min_eq_right (by omega)
    rw [hmin] at hj
    exfalso
    by_cases hlo : 3*d < m
    · have hS : S m d = m := by
        unfold S
        exact Nat.max_eq_left (by omega)
      unfold kstar nstar at hk
      unfold nstar at hj
      rw [hS] at hk hj
      omega
    · have hhi : m < 3*d := by omega
      have hS : S m d = 3*d := by
        unfold S
        exact Nat.max_eq_right (by omega)
      unfold kstar nstar at hk
      unfold nstar at hj
      rw [hS] at hk hj
      omega

theorem corrR_lt_ceil_third
    {m w : Nat}
    (_hw : 0 < w) (hmw : 2*w ≤ m) (hm3w : m < 3*w)
    (hprime : ¬ 3 ∣ m) :
    corrR m w < (w + 2) / 3 := by
  have hmod0 : m % 3 ≠ 0 := by
    intro hz
    apply hprime
    exact Nat.dvd_iff_mod_eq_zero.mpr hz
  have hmod : m % 3 = 1 ∨ m % 3 = 2 := by omega
  unfold corrR
  rcases hmod with h1 | h2
  · omega
  · omega

theorem low_stationary_correction_range
    {m w d : Nat}
    (hm : 0 < m) (hw : 0 < w)
    (hmw : 2*w ≤ m) (hm3w : m < 3*w)
    (hprime : ¬ 3 ∣ m)
    (hj : statDepth m w d ≤ d) :
    d ≤ w ∧
    d - statDepth m w d ≤ corrR m w ∧
    corrR m w < (w + 2) / 3 := by
  have hneq : m ≠ 3*d := three_not_dvd_neq_three_mul hprime
  have hmod0 : m % 3 ≠ 0 := by
    intro hz
    apply hprime
    exact Nat.dvd_iff_mod_eq_zero.mpr hz
  have hmod : m % 3 = 1 ∨ m % 3 = 2 := by omega
  have hjk := low_stationary_implies_kstar hm hw hmw hprime hj
  have hjle : kstar m w d ≤ d := by
    rw [← hjk]
    exact hj
  have hR : corrR m w < (w + 2) / 3 :=
    corrR_lt_ceil_third hw hmw hm3w hprime
  by_cases hlo : 3*d < m
  · have hS : S m d = m := by
      unfold S
      exact Nat.max_eq_left (by omega)
    have hjle' := hjle
    unfold kstar at hjle'
    rw [hS] at hjle'
    rw [hjk, kstar, hS]
    refine ⟨?_, ?_, hR⟩
    · omega
    · unfold corrR
      rcases hmod with h1 | h2 <;> omega
  · have hhi : m < 3*d := by omega
    have hS : S m d = 3*d := by
      unfold S
      exact Nat.max_eq_right (by omega)
    have hjle' := hjle
    unfold kstar at hjle'
    rw [hS] at hjle'
    rw [hjk, kstar, hS]
    refine ⟨?_, ?_, hR⟩
    · omega
    · unfold corrR
      rcases hmod with h1 | h2 <;> omega

end GL3LLC.CubicStationaryArithmetic
