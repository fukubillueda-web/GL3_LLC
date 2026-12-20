import GL3LLC.ClassicalDivisionComparison
import GL3LLC.RankThreeCorrespondence

/-!
# Mixed-characteristic bijectivity

The two finite counts needed for bijectivity can be compared before
evaluating either cardinal. The common auxiliary set consists of
irreducible representations of the multiplicative group of a division
algebra of index three. This uses the numerical result and the classical
division-algebra correspondence, independently of a GL₃ Weil matching.

The separate evaluation of the two cardinalities and the direct
Iwahori count are different assertions.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.RankThree

open LocalWeil

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- At positive Swan conductor m the Artin exponent is m + 3. -/
theorem WeilClass.exponent_eq_iff (r : WeilClass F) (m : ℕ) (hm : 0 < m) :
    artinConductor F r.out.rep = m + 3 ↔ r.swan = m := by
  change _ ↔ LocalWeil.swan F r.out.rep = _
  rw [swan_of_irreducible F _ r.out.irr (by rw [r.out.dim]; decide),r.out.dim]
  omega

def normalizedWeilEquiv (π : Fˣ) (m : ℕ) (hm : 0 < m) :
    WeilFiber π (m+3) 1 ≃ NormalizedWeil π m :=
  Equiv.subtypeEquivRight fun r => and_congr_left' (r.exponent_eq_iff m hm)

theorem division_normalized (B : Division F) (π : Fˣ) (m : ℕ) :
    Nonempty (B.Fiber π (m+3) 1 ≃ NormalizedAuto π m) := by
  obtain ⟨e,he,hs⟩ := B.jacquet_langlands
  refine ⟨e.subtypeEquiv fun x => ?_⟩
  rw [← he, Nat.add_right_cancel_iff, hs]
  simp only [AutoClass.ScalarAt,Units.val_one,one_smul]

/-- Rank-one terms in Koch's scaled-index set cannot occur here. -/
theorem scaled_rank_three {m r j : ℕ} (h : ¬ 3 ∣ m) (hr : r ∣ 3)
    (hj : j * (3 / r) = m) : r = 3 ∧ j = m := by
  rcases (Nat.dvd_prime Nat.prime_three).mp hr with rfl|rfl
  · exact (h ⟨j,by rw [← hj,Nat.div_one,Nat.mul_comm]⟩).elim
  · exact ⟨rfl,by simpa using hj⟩

/-- In rank three the normalized class has an actual finite Galois
realization, so using Weil classes in the numerical theorem does not
introduce extra classes. -/
theorem NormalizedWeil.galois {π : Fˣ} {m : ℕ} (r : NormalizedWeil π m)
    (hπ : ord F (π:F) = 1) (R : Weil F) (hR : R.cls = r.val) :
    ∃ (T : Type) (_ : Field T) (_ : ValuativeRel T) (_ : TopologicalSpace T)
      (_ : IsNonarchimedeanLocalField T) (_ : Algebra F T) (_ : ValuativeExtension F T)
      (_ : Module.Finite F T) (_ : IsGalois F T) (U : FDRep ℂ (T ≃ₐ[F] T)),
      Nonempty (CategoryTheory.Iso (FiniteGaloisRepresentations.resRep
        (projection F T (galoisEmbedding F T)) U) R.rep) :=
  exists_galois_inflation F R.rep R.sm (r.finite_image hπ R hR)

variable [CharZero F] [CharP (ResidueField F) 3]

theorem mixed_finite_counts (π : Fˣ) (hπ : ord F (π:F) = 1) (m : ℕ) (hm : 0 < m) :
    Nat.card (NormalizedAuto π m) = Nat.card (NormalizedWeil π m) ∧
      Finite (NormalizedWeil π m) ∧ Finite (NormalizedAuto π m) := by
  obtain ⟨B⟩ := division_exists F
  obtain ⟨e⟩ := division_normalized B π m
  obtain ⟨hd,hg,hc⟩ := B.koch π hπ (m+3) 1
  let f := normalizedWeilEquiv π m hm
  exact ⟨(Nat.card_congr e.symm).trans (hc.trans (Nat.card_congr f)),
    Finite.of_equiv _ f,Finite.of_equiv _ e⟩

variable (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1)
    (hψ₀ : CubicResidueData.NormalizedPsi F ψ)

include hψ hψ₀

theorem mixed_prime_correspondence (m : ℕ) (hp : ¬ 3 ∣ m) :
    (∀ a : AutoClass F, a.swan = m → ∃! r, Match ψ a r) ∧
      (∀ r : WeilClass F, r.swan = m → ∃! a, Match ψ a r) := by
  obtain ⟨x,hx⟩ := exists_ord_eq F 1
  let π : Fˣ := Units.mk0 x ((ord_ne_top_iff F).mp (by simp [hx]))
  have hm : 0 < m := Nat.pos_of_ne_zero (fun e => hp (e ▸ dvd_zero 3))
  have hc := mixed_finite_counts π hx m hm
  exact prime_correspondence ψ hψ π hx m hp
    (fun a ha => mixed_prime a hψ hψ₀ (ha.symm ▸ hp)) hc.1 hc.2.1

/-- The supercuspidal correspondence for mixed characteristic at
residue characteristic three, for the character in the introduction. -/
theorem mixed_correspondence :
    ∃! e : AutoClass F ≃ WeilClass F, (∀ a r, Match ψ a r ↔ e a = r) ∧
      ∀ a ν, e (a.twist ν) = (e a).twist ν := by
  obtain ⟨x,hx⟩ := exists_ord_eq F 1
  let π : Fˣ := Units.mk0 x ((ord_ne_top_iff F).mp (by simp [hx]))
  refine correspondence_of_counts ψ hψ π hx (fun a => mixed_prime a hψ hψ₀) ?_
  intro m hp
  have hm : 0 < m := Nat.pos_of_ne_zero (fun e => hp (e ▸ dvd_zero 3))
  have h := mixed_finite_counts π hx m hm
  exact ⟨h.1,h.2.1⟩

end GL3LLC.RankThree
