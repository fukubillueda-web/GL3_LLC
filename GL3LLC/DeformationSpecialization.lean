import GL3LLC.DeformationRatio
import GL3LLC.WittDeformationFamily

/-!
# Specialization of the polynomial cubic deformation

The distinguished coefficient is a unit throughout the family. The
relative Witt differential specializes to a logarithmic differential
even at points outside the principal open. On that open the derivative
has order three and the residual vector reaches filtration `m-1` exactly.
-/

open LanglandsFirstMainLemma
open scoped LaurentSeries Polynomial GL3LLC.CloseFields

namespace GL3LLC.WittPolar

open HahnSeries

noncomputable section

variable {k K : Type} [Field k] [Field K] {n : ℕ}

section Definitions

variable (a : Vector k n) (m e l : ℕ) (c : kˣ)

theorem deformedBeta_eq_familyBeta :
    deformedBeta a m e l = familyBeta (critical a m) m (3^e) ((l : k) / m) := rfl

/-- The base parameter attached to the relative critical coefficient. -/
def deformedT : k[X]⸨X⸩ := familyT (critical a m) m (3^e) ((l : k) / m) c

/-- The polynomial cutting out the exceptional fibers. -/
def deformedL : k[X] :=
  let g := -(critical a m).coeff (-(m : ℤ))
  Polynomial.C ((critical a m).coeff (1 - (m : ℤ)) / g) -
    Polynomial.C (((l : k) / m) / g) * Polynomial.X ^ (3^e : ℕ)

theorem deformedL_eq_familyL (g : kˣ) (hg : (critical a m).coeff (-(m : ℤ)) = -(g : k)) :
    deformedL a m e l = familyL (critical a m) m (3^e) ((l : k) / m) g := by
  simp only [deformedL, hg, neg_neg, familyL]

/-- After specialization the parameter still solves the critical equation.
No hypothesis on the vanishing of the derivative of the base parameter
is needed for this algebraic identity. -/
theorem logarithmic_of_monomial [CharP k 3] (β t : k⸨X⸩) (ht : t ≠ 0)
    (hb : β * t = criticalB m c) (hcrit : single 1 1 * D a = (m : k⸨X⸩) * β) :
    D (a + last n β) = -β * LaurentSeries.derivative k t / t := by
  have hdb : LaurentSeries.derivative k (criticalB m c) = -D a * t := by
    apply mul_left_cancel₀ (single_ne_zero (a := (1 : ℤ)) (one_ne_zero : (1 : k) ≠ 0))
    calc
      _ = -(m : k⸨X⸩) * criticalB m c := euler_criticalB m c
      _ = -(single 1 1 * D a) * t := by rw [hcrit, ← hb]; ring
      _ = _ := by ring
  rw [← hb, LaurentSupport.derivative_mul] at hdb
  rw [D_add_last, eq_div_iff ht]
  linear_combination hdb

end Definitions

variable [CharP k 3] (a : Vector k n) (m e l : ℕ) (c : kˣ)
  (ha : Standard a) (hm : m = weight a) (hpos : 3 < m) (hp : ¬ 3 ∣ m)

include ha hm hpos hp

/-- The coefficient `g` of the leading pole of the original Witt vector
is the negative of the leading coefficient of the critical series. -/
theorem exists_critical_leading :
    ∃ g : kˣ, (critical a m).coeff (-(m : ℤ)) = -(g : k) := by
  have hn := critical_ne_zero a m ha hm (by omega) hp
  have h : (critical a m).coeff (-(m : ℤ)) ≠ 0 := by
    rw [← order_critical a m ha hm (by omega) hp]
    exact coeff_order_eq_zero.not.mpr hn
  exact ⟨Units.mk0 _ (neg_ne_zero.mpr h), (neg_neg _).symm⟩

theorem deformedBeta_isUnit : IsUnit (deformedBeta a m e l) := by
  obtain ⟨g, hg⟩ := exists_critical_leading a m ha hm hpos hp
  exact familyBeta_isUnit _ _ _ _ g (order_critical a m ha hm (by omega) hp) hg

theorem deformedL_open (hlp : ¬ 3 ∣ l) :
    ∃ z : k, (z = 0 ∨ z = 1) ∧ (deformedL a m e l).eval z ≠ 0 := by
  obtain ⟨g, hg⟩ := exists_critical_leading a m ha hm hpos hp
  rw [deformedL_eq_familyL a m e l g hg]
  exact familyL_open _ _ _ _ g (by positivity)
    (div_ne_zero ((CharP.cast_eq_zero_iff k 3 l).not.mpr hlp)
      ((CharP.cast_eq_zero_iff k 3 m).not.mpr hp))

theorem deformedT_zero :
    WittLift.map (Polynomial.evalRingHom 0) (deformedT a m e l c) = criticalT a m c := by
  obtain ⟨g, hg⟩ := exists_critical_leading a m ha hm hpos hp
  exact familyT_zero _ _ _ _ c g (order_critical a m ha hm (by omega) hp) hg (by positivity)

/-- At the origin the Witt vector, critical coefficient and image of the
base parameter recover the initial critical normalization. -/
theorem deformed_zero_fiber :
    let f := Polynomial.evalRingHom (0 : k)
    mapW (n + 1) (WittLift.map f) (deformed a e l) = a ∧
    WittLift.map f (deformedBeta a m e l) = critical a m ∧
    WittLift.map f (deformedT a m e l c) = criticalT a m c :=
  ⟨deformed_zero a e l, deformedBeta_zero a m e l, deformedT_zero a m e l c ha hm hpos hp⟩

variable (he : e ≤ n) (hml : m - 1 = 3^e * l) (hl : 0 < l)

include he hml hl

omit ha hm hpos in
theorem deformed_identity_specialize (f : k[X] →+* K) :
    single 1 1 * D (mapW (n + 1) (WittLift.map f) (deformed a e l)) =
      (m : K⸨X⸩) * WittLift.map f (deformedBeta a m e l) := by
  have h := congrArg (WittLift.map f) (deformed_identity a m e l hp he hml hl)
  rw [map_mul, map_mul, map_single, map_one, map_natCast, ← relativeD_map] at h
  exact h

/-- The two exact orders on the open set follow from the first correction
to the cubic parameter and the critical logarithmic differential. -/
theorem deformed_specialization [Finite K] [CharP K 3] (f : k[X] →+* K) :
    let A := mapW (n + 1) (WittLift.map f) (deformed a e l)
    let B := WittLift.map f (deformedBeta a m e l)
    let T := WittLift.map f (deformedT a m e l c)
    ord K⸨X⸩ B = ↑(-(m : ℤ)) ∧
    ord K⸨X⸩ T = 3 ∧
    B * T = criticalB m (Units.map (f.comp Polynomial.C).toMonoidHom c) ∧
    Fil m A ∧ Fil (m - 1) (A + last n B) ∧
    D (A + last n B) = -B * LaurentSeries.derivative K T / T ∧
    (f (deformedL a m e l) ≠ 0 →
      ord K⸨X⸩ (LaurentSeries.derivative K T) = 3 ∧
      ord K⸨X⸩ (D (A + last n B)) = ↑(-((m - 1 : ℕ) : ℤ) - 1)) := by
  let A := mapW (n + 1) (WittLift.map f) (deformed a e l)
  let B := WittLift.map f (deformedBeta a m e l)
  let T := WittLift.map f (deformedT a m e l c)
  let C := Units.map (f.comp Polynomial.C).toMonoidHom c
  obtain ⟨g, hg⟩ := exists_critical_leading a m ha hm hpos hp
  have hβ := order_critical a m ha hm (by omega) hp
  have hB : ord K⸨X⸩ B = ↑(-(m : ℤ)) :=
    familyBeta_specialize_ord _ _ _ _ g hβ hg f
  have hT : ord K⸨X⸩ T = 3 :=
    familyT_specialize_ord _ _ _ _ c g hβ hg f
  have hBT : B * T = criticalB m C := by
    rw [mul_comm]
    exact (familyT_specialize _ m (3^e) ((l : k) / m) c g hβ hg f).2
  have hT0 : T ≠ 0 := (ord_ne_top_iff _).mp (by rw [hT]; simp)
  have hfil := ((deformed_residual_fil a m e l ha hm (by omega) hp he hml).map f).fil
  rw [map_add, ringLast_map, ringLast_eq_last] at hfil
  have hD := logarithmic_of_monomial A m C B T hT0 hBT
    (deformed_identity_specialize a m e l hp he hml hl f)
  refine ⟨hB, hT, hBT, ((deformed_fil a m e l hm he hml).map f).fil, hfil, hD, ?_⟩
  intro hf
  rw [deformedL_eq_familyL a m e l g hg] at hf
  have ht : ord K⸨X⸩ (LaurentSeries.derivative K T) = 3 :=
    familyT_derivative_ord _ _ _ _ c g hβ hg f hf
  refine ⟨ht, ?_⟩
  change ord K⸨X⸩ (D (A + last n B)) = _
  rw [hD, ord_div, ord_mul, ord_neg, hB, ht, hT]
  change (↑(-(m : ℤ) + 3 - 3) : WithTop ℤ) = ↑(-((m - 1 : ℕ) : ℤ) - 1)
  rw [WithTop.coe_inj]
  omega

end

end GL3LLC.WittPolar
