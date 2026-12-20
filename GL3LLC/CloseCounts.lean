import GL3LLC.ClassicalCloseFields
import GL3LLC.CloseUniformizer

/-!
# Transport of the normalized counts

Restrict each of the two classical equivalences independently, first to
the given Swan exponent and then to the prescribed action at a uniformizer.
In equal characteristic three we can compare with a sufficiently ramified
field of characteristic zero.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.CloseFields

open RankThree

variable {F K : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {n M : ℕ}

/-- A positive-precision isomorphism detects the residue characteristic. -/
theorem residue_three [CharP F 3] (σ : Trunc F n ≃+* Trunc K n) (hn : 0 < n) :
    CharP (ResidueField K) 3 := by
  have hzero : ((3 : ℕ) : ringOfIntegers F) = 0 := by
    apply Subtype.ext
    simpa only [SubringClass.coe_natCast, ZeroMemClass.coe_zero] using CharP.cast_eq_zero F 3
  have h := congrArg (fun x => σ (reduce F n x)) hzero
  rw [map_natCast, map_natCast, map_zero, map_zero, ← map_natCast (reduce K n)] at h
  have hh : ((3 : ℕ) : ringOfIntegers K) ∈ IsLocalRing.maximalIdeal (ringOfIntegers K) :=
    Ideal.pow_le_self hn.ne' ((Ideal.Quotient.eq_zero_iff_mem).mp h)
  have hu := (IsLocalRing.residue_eq_zero_iff _).mpr hh
  rw [map_natCast] at hu
  have hd : residueCharacteristic K ∣ 3 :=
    (CharP.cast_eq_zero_iff (ResidueField K) (residueCharacteristic K) 3).mp hu
  have he := ((Nat.dvd_prime Nat.prime_three).mp hd).resolve_left (by
    intro h1
    have hc := CharP.cast_eq_zero (ResidueField K) (residueCharacteristic K)
    rw [h1, Nat.cast_one] at hc
    exact one_ne_zero hc)
  exact he ▸ (inferInstance : CharP (ResidueField K) (residueCharacteristic K))

theorem exists_pointed_approximation [CharP F 3] (π : Fˣ) (hπ : ord F (π:F) = 1)
    (n : ℕ) (hn : 2 ≤ n) :
    ∃ (K : Type) (_ : Field K) (_ : ValuativeRel K) (_ : TopologicalSpace K)
      (_ : IsNonarchimedeanLocalField K) (_ : CharZero K) (_ : CharP (ResidueField K) 3)
      (C : Proximity F K n), C.leftUnit = π := by
  obtain ⟨K,_,_,_,_,hz,⟨σ⟩⟩ := approximation F n (by omega)
  obtain ⟨C,_,hc⟩ := exists_proximity σ hn π hπ
  exact ⟨K,_,_,_,_,hz,residue_three σ (by omega),C,hc⟩

private def restrict {α β : Type*} {p : α → Prop} {q : β → Prop}
    (e : Subtype p ≃ Subtype q) (a : α → Prop) (b : β → Prop)
    (ha : ∀ x, a x → p x) (hb : ∀ y, b y → q y)
    (h : ∀ x, a x.val ↔ b (e x).val) : Subtype a ≃ Subtype b :=
  let f : Subtype a ≃ {x : Subtype p // a x.val} :=
    ⟨fun x => ⟨⟨x.val, ha _ x.property⟩,x.property⟩,fun x => ⟨x.val.val,x.property⟩,
      fun _ => rfl,fun _ => rfl⟩
  let g : Subtype b ≃ {y : Subtype q // b y.val} :=
    ⟨fun y => ⟨⟨y.val, hb _ y.property⟩,y.property⟩,fun y => ⟨y.val.val,y.property⟩,
      fun _ => rfl,fun _ => rfl⟩
  f.trans ((e.subtypeEquiv h).trans g.symm)

namespace Proximity

theorem normalizedWeil (C : Proximity F K n) (m : ℕ) (hm : m < 3 * n) :
    Nonempty (NormalizedWeil C.leftUnit m ≃ NormalizedWeil C.rightUnit m) := by
  obtain ⟨e,hs,hd,_⟩ := deligne C (by omega)
  refine ⟨restrict e (fun r => r.swan = m ∧ r.det C.leftUnit = 1)
    (fun r => r.swan = m ∧ r.det C.rightUnit = 1)
    (fun _ h => h.1.symm ▸ hm) (fun _ h => h.1.symm ▸ hm) ?_⟩
  intro r
  rw [hs,hd r _ _ C.rel_uniformizer]

theorem normalizedAuto (C : Proximity F K (precision M)) (hM : 1 ≤ M)
    (m : ℕ) (hm : m ≤ 3 * M) :
    Nonempty (NormalizedAuto C.leftUnit m ≃ NormalizedAuto C.rightUnit m) := by
  obtain ⟨e,hs,ho,_⟩ := kazhdan C hM
  let f := restrict e (fun a => a.swan = m ∧ a.ScalarAt C.leftUnit 1)
    (fun a => a.swan = m ∧ a.ScalarAt C.rightUnit 1)
    (fun _ h => h.1.symm ▸ hm) (fun _ h => h.1.symm ▸ hm)
    (fun a => by rw [hs,ho a _ _ _ C.rel_uniformizer])
  simpa only [NormalizedAuto, AutoClass.ScalarAt,Units.val_one,one_smul] using
    (show Nonempty _ from ⟨f⟩)

end Proximity

theorem finite_counts [CharP F 3] (π : Fˣ) (hπ : ord F (π:F) = 1) (m : ℕ) (hm : 0 < m) :
    Nat.card (NormalizedAuto π m) = Nat.card (NormalizedWeil π m) ∧
      Finite (NormalizedWeil π m) ∧ Finite (NormalizedAuto π m) := by
  obtain ⟨K,_,_,_,_,_,_,C,rfl⟩ :=
    exists_pointed_approximation π hπ (precision m) (by unfold precision; omega)
  obtain ⟨a⟩ := C.normalizedAuto hm m (by omega)
  obtain ⟨r⟩ := C.normalizedWeil m (by unfold precision; omega)
  obtain ⟨h,hg,ha⟩ := mixed_finite_counts C.rightUnit C.ord_rightUnit m hm
  exact ⟨(Nat.card_congr a).trans (h.trans (Nat.card_congr r.symm)),
    Finite.of_equiv _ r.symm,Finite.of_equiv _ a.symm⟩

end GL3LLC.CloseFields
