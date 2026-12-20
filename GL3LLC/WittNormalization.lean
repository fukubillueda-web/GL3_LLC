import GL3LLC.WittUnitRule
import GL3LLC.LaurentEmbedding

/-!
# Critical normalization on the Laurent field and its characters

This is the character and parameter portion of the critical
normalization. The hypothesis on ξ is exactly the half-depth field
unit restriction in residue coordinates. The conclusion includes the
new embedding, the explicit change of ξ, agreement of the two Γ,
and the exact residual ramification alternatives. Transport of the
matrix type is a separate assertion.
-/

open LanglandsFirstMainLemma
open scoped LaurentSeries GL3LLC.CloseFields GL3LLC.Fourier

namespace GL3LLC.WittPolar

open Fourier HahnSeries

noncomputable section

variable {k : Type} [Field k] [Finite k] [CharP k 3] {n : ℕ}

theorem critical_residual (a : Vector k n) (m : ℕ) (c : kˣ) (ha : Standard a)
    (hm : m = weight a) (hp : ¬ 3 ∣ m)
    (ξ : ContinuousQuasiChar k⸨X⸩) (hr : Represents (a + last n (critical a m)) ξ) :
    let dt := LaurentSeries.derivative k (criticalT a m c)
    (dt = 0 ∧ QuasiCharTrivialOnUnitFiltration _ ξ 1) ∨
      ∃ w : ℕ, 1 ≤ w ∧ w ≤ m-1 ∧ ord k⸨X⸩ dt = ↑((w:ℤ)+2) ∧ sw ξ = m-w := by
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun he => hp (by simp [he])
  rcases critical_cases a m c ha hm hm0 hp with ⟨ht,hz⟩|⟨w,hw,hwm,ht,hf,hd⟩
  · refine Or.inl ⟨ht,?_⟩
    rw [hz] at hr
    intro u hu
    rw [(represents_iff _ _).mp hr u hu,character_zero]
    rfl
  exact Or.inr ⟨w,hw,hwm,ht,hr.exact hf (by omega) hd⟩

omit [CharP k 3] in
theorem order_of_cubic_parameter (t : k⸨X⸩) (ht : ord k⸨X⸩ t = 3) : t.order = 3 := by
  have hn : t ≠ 0 := (ord_ne_top_iff _).mp (by rw [ht];simp)
  rw [ord_laurent hn] at ht
  exact WithTop.coe_eq_coe.mp (by simpa using ht : (t.order : WithTop ℤ) = ↑(3:ℤ))

omit [CharP k 3] in
theorem ord_initial (m : ℕ) (c : kˣ) (t : k⸨X⸩) (ht : ord k⸨X⸩ t = 3) :
    ord k⸨X⸩ (criticalB m c / t) = ↑(-(m:ℤ)) := by
  rw [ord_div, ord_criticalB,ht]
  change (↑(3 - (m:ℤ) - 3) : WithTop ℤ) = ↑(-(m:ℤ))
  rw [WithTop.coe_inj]
  omega

omit [CharP k 3] in
theorem initial_ne_zero (m : ℕ) (c : kˣ) (t : k⸨X⸩) (ht : ord k⸨X⸩ t = 3) :
    criticalB m c / t ≠ 0 := (ord_ne_top_iff _).mp (by rw [ord_initial _ _ _ ht];simp)

/-- The two alternatives are given in terms of the actual derivative
of the image of the base parameter. -/
theorem critical_normalization (m : ℕ) (hp : ¬ 3 ∣ m) (c : kˣ)
    (t : k⸨X⸩) (ht : ord k⸨X⸩ t = 3) (ξ : ContinuousQuasiChar k⸨X⸩)
    (had : UnitRule m t (criticalB m c / t) ξ) :
    let β := criticalB m c / t
    let Γ := gamma m hp β (initial_ne_zero m c t ht) ξ
    ∃ (a : Vector k m) (ι : k⸨X⸩ →ₐ[k] k⸨X⸩) (χ : ContinuousQuasiChar k⸨X⸩)
      (hn : critical a m ≠ 0),
      let z := a + last m (critical a m)
      let T := criticalT a m c
      let B := critical a m
      let dt := LaurentSeries.derivative k T
      Standard a ∧ weight a = m ∧ Represents a Γ ∧
      ι (single 1 1) = T ∧ (∀ x, (ι x).order = 3*x.order) ∧
      ord k⸨X⸩ T = 3 ∧ ord k⸨X⸩ B = ↑(-(m:ℤ)) ∧ T*B = criticalB m c ∧
      T/t-1 ∈ lattice k⸨X⸩ (↑(m/2:ℕ)+1) ∧
      (∃ y : unitFiltration k⸨X⸩ 1, (y.val : k⸨X⸩)^2 = B/β) ∧
      χ = ξ * asChar k (B-β) ∧ gamma m hp B hn χ = Γ ∧
      Fil (m-1) z ∧ Represents z χ ∧ D z = -B*dt/T ∧ UnitRule m T B χ ∧
      ((dt = 0 ∧ QuasiCharTrivialOnUnitFiltration _ χ 1) ∨
        ∃ w : ℕ, 1 ≤ w ∧ w ≤ m-1 ∧ ord k⸨X⸩ dt = ↑((w:ℤ)+2) ∧ sw χ = m-w) := by
  let β := criticalB m c / t
  have hb : β ≠ 0 := initial_ne_zero m c t ht
  have ho := ord_initial m c t ht
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun h => hp (by simp [h])
  let Γ := gamma m hp β hb ξ
  obtain ⟨a,ha,hf,hm,hr⟩ := gamma_standard m hp β hb ho ξ (had.trivial hm0 ht ho)
  have he := critical_estimate a m c hf hm0 t ht ξ _ (kummer_sq m hp β hb) hr
    (had.exponential hm0 ht ho)
  obtain ⟨hclose,_,y,hy⟩ := critical_close a m c ha hm hm0 hp t ht he
  let T := criticalT a m c
  let B := critical a m
  have hB : B ≠ 0 := critical_ne_zero a m ha hm hm0 hp
  have hT : ord k⸨X⸩ T = 3 := ord_criticalT a m c ha hm hm0 hp
  have ht3 := order_of_cubic_parameter T hT
  have htpos : 0 < T.order := by omega
  let χ := recover m hp B hB Γ
  have hχ : Represents (a + last m B) χ := represents_recover m hp B hB a Γ hr
  have hd := D_criticalT a m c ha hm hm0 hp
  have hs := residual_weight_lt a m ha hm hm0 hp
  have hfil : Fil (m-1) (a + last m B) := (fil_iff_weight_le _ _).mpr (Nat.le_sub_one_of_lt hs)
  have hbo := ord_critical a m ha hm hm0 hp
  exact ⟨a,LaurentEmbedding.embed T htpos,χ,hB,ha,hm.symm,hr,
    LaurentEmbedding.embed_X T htpos,
    fun x => (LaurentEmbedding.embed_order T htpos x).trans (by rw [ht3]),
    hT,hbo,criticalT_mul a m c ha hm hm0 hp,hclose,⟨y,hy⟩,
    recover_change m hp β hb ξ B hB y.val hy,gamma_recover m hp B hB Γ,
    hfil,hχ,hd,hχ.unitRule ((fil_iff_weight_le _ _).mpr hs.le) hm0 hT hbo hd,
    critical_residual a m c ha hm hp χ hχ⟩

end
end GL3LLC.WittPolar
