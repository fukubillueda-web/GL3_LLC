import GL3LLC.RelativeTransfer

/-!
# Signed Kummer covers of the relative punctured disk

The degree is chosen uniformly using the finite image of a discrete
character. On every vertical Laurent field the substitution induces
restriction to the symbol extension.
-/

open LanglandsFirstMainLemma
open scoped LaurentSeries PowerSeries Polynomial GL3LLC.CloseFields GL3LLC.Fourier

namespace GL3LLC.Fourier.RelativeBasis

open AffineEtale LocalWeil LaurentEmbedding

noncomputable section

variable {k : Type} [Field k] {B : Type*} [CommGroup B] [TopologicalSpace B]

theorem germ_pow {R K : Type} [CommRing R] [IsDomain R] [Field K] [Finite K]
    (y : R →+* K) (g : W K⸨X⸩) (n : ℕ) :
    germ y (g ^ n) = germ y g ^ n := by
  rw [germ, germ, Subgroup.coe_pow, map_pow, map_pow]

/-- A uniform even exponent prime to three for the unit part of all
the vertical characters, assuming they are tame. -/
theorem uniform_kummer [DiscreteTopology B]
    (χ : Character (genericPoint (Punctured k[X])) B)
    (h : ∀ (K : Type) [Field K] [Finite K] [CharP K 3] (y : k[X] →+* K) (g : W K⸨X⸩),
      recMap K⸨X⸩ g ∈ unitFiltration K⸨X⸩ 1 → χ.val (germ y g) = 1) :
    ∃ n : ℕ, 0 < n ∧ Even n ∧ ¬ 3 ∣ n ∧
      ∀ (K : Type) [Field K] [Finite K] [CharP K 3] (y : k[X] →+* K) (g : W K⸨X⸩),
        recMap K⸨X⸩ g ∈ unitGroup K⸨X⸩ → χ.val (germ y g) ^ n = 1 := by
  haveI : Finite χ.val.range := χ.finite_range.to_subtype
  obtain ⟨e,d,hd,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd
    (Nat.card_pos (α := χ.val.range)).ne' 3 (by decide)
  refine ⟨d*2, by omega, ⟨d,by omega⟩, by omega, ?_⟩
  intro K _ _ _ y g hg
  let F := K⸨X⸩
  let v : unitFiltration F 0 := ⟨recMap _ g,hg⟩
  have hh := pow_card_eq_one' (x := unitFiltrationQuotientMk F (Nat.zero_le 1) v)
  rw [unitFiltrationQuotient_card_zero F (show 0 < 1 by decide), Nat.sub_self,
    pow_zero, mul_one, ← map_pow, unitFiltrationQuotientMk_eq_one_iff, Subgroup.coe_pow] at hh
  have hu := h K y (g ^ (residueCard F - 1)) (by rw [map_pow]; exact hh)
  rw [germ_pow, map_pow] at hu
  have hq : 3 ∣ residueCard F := by
    letI := residueFieldFintype F
    exact (prime_dvd_char_iff_dvd_card (R := ResidueField F) 3).mp (by rw [ringChar.eq _ 3])
  have hp : (residueCard F - 1).Coprime 3 := by
    have := one_lt_residueCard F
    exact (Nat.prime_three.coprime_iff_not_dvd.mpr (by omega)).symm
  have hc := (Nat.Coprime.of_dvd_left (orderOf_dvd_of_pow_eq_one hu) hp).pow_right e
  have ha : χ.val (germ y g) ^ Nat.card χ.val.range = 1 :=
    congrArg Subtype.val (pow_card_eq_one' (x := χ.val.rangeRestrict (germ y g)))
  rw [he] at ha
  obtain ⟨l,hl⟩ := hc.dvd_of_dvd_mul_left (orderOf_dvd_of_pow_eq_one ha)
  rw [hl,pow_mul,pow_mul,pow_orderOf_eq_one,one_pow,one_pow]

variable [CharP k 3] {K : Type} [Field K]

/-- The signed Kummer map specializes to the Laurent coordinate of the symbol extension. -/
theorem specialize_kummer (n : ℕ) (hn : 0 < n) (hp : ¬ 3 ∣ n)
    (y : k[X] →+* K) (r : Punctured k[X]) :
    specialize y (substMap n hn (-1 : k[X]⟦X⟧) isUnit_one.neg (invertible_degree _ n hp) r) =
      embed (symbolParameter K n) (symbolParameter_pos K n hn) (specialize y r) := by
  have he : (PowerSeries.map y (PowerSeries.X ^ n * (-1 : k[X]⟦X⟧)) : K⸨X⸩) =
      symbolParameter K n := by
    rw [mul_neg_one, map_neg, map_pow, PowerSeries.map_X, map_neg, map_pow,
      HahnSeries.ofPowerSeries_X, monomial_pow, symbolParameter]
  rw [specialize_subst y n hn (-1 : k[X]⟦X⟧) isUnit_one.neg _
    (substMap_apply n hn _ _ (invertible_degree _ n hp))]
  congr 2

/-- Transport of a specialized character along a commuting square of
affine charts and a finite separable extension of local fields. -/
private theorem pull_at_extension {R S F E : Type} [CommRing R] [CommRing S] [IsDomain R]
    [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [Algebra F E] [ValuativeExtension F E] [Module.Finite F E] [Algebra.IsSeparable F E]
    {x : Point R} {z : Point S} (χ : Character x B) (f : R →+* S)
    (u : R →+* F) (v : S →+* E) (hv : ∀ r, v (f r) = algebraMap F E (u r))
    (p : AffineEtale.Path x (geometricPoint u)) (q : AffineEtale.Path z (geometricPoint v))
    (g : W E) :
    (χ.pull f z).val (Loop.transport q (galoisLoop v g.val)) =
      χ.val (Loop.transport p (galoisLoop u (inclusion F E g).val)) := by
  letI := f.toAlgebra
  let w := v.comp (algebraMap R S)
  let e : (geometricPoint w).Ω ≃ₐ[R] (geometricPoint u).Ω :=
    { (closureEquiv F E).toRingEquiv with
      commutes' := by
        intro r
        change closureEquiv F E (algebraMap E (AlgebraicClosure E) (v (f r))) =
          algebraMap F (AlgebraicClosure F) (u r)
        rw [hv r, ← IsScalarTower.algebraMap_apply, AlgEquiv.commutes] }
  let t := AffineEtale.Path.ofEquiv e
  have ht : Loop.transport t (galoisLoop u (inclusion F E g).val) = galoisLoop w g.val := by
    apply AffineEtale.Path.ext
    intro A b
    apply (t.app A).injective
    change t.app A ((t.app A).symm _) = _
    rw [Equiv.apply_symm_apply]
    apply AlgHom.ext
    intro a
    exact inclusion_apply F E g (b a)
  let p₀ := (path_exists x (z.over R)).some
  change χ.val (Loop.transport p₀ (Loop.restrict R z (Loop.transport q (galoisLoop v g.val)))) = _
  rw [Loop.restrict_transport, restrict_galois, Loop.transport_trans]
  let p' : AffineEtale.Path x (geometricPoint w) := p₀.trans (AffineEtale.Path.over R q)
  change χ.val (Loop.transport p' (galoisLoop w g.val)) = _
  rw [← ht, Loop.transport_trans]
  exact Loop.transport_independent χ.val _ _ _

variable [Finite K] [CharP K 3]

/-- The vertical germ of the signed Kummer pullback is Weil restriction. -/
theorem germ_kummer (χ : Character (genericPoint (Punctured k[X])) B)
    (n : ℕ) (hn : 0 < n) (hp : ¬ 3 ∣ n) (y : k[X] →+* K) (g : W K⸨X⸩) :
    letI := symbol_separable K n hn hp
    (χ.pull (substMap n hn (-1 : k[X]⟦X⟧) isUnit_one.neg (invertible_degree _ n hp))
      (genericPoint (Punctured k[X]))).val (germ y g) =
      χ.val (germ y (inclusion K⸨X⸩ (SymbolExtension K n hn) g)) := by
  letI := symbol_separable K n hn hp
  letI : IsNonarchimedeanLocalField (SymbolExtension K n hn) :=
    Extension.localField _ (symbolParameter_pos K n hn)
  let v : Punctured k[X] →+* SymbolExtension K n hn := specialize y
  exact pull_at_extension (E := SymbolExtension K n hn) (z := genericPoint (Punctured k[X])) χ
    (substMap n hn (-1 : k[X]⟦X⟧) isUnit_one.neg (invertible_degree _ n hp))
    (specialize y) v (specialize_kummer n hn hp y)
    (path_exists _ (geometricPoint (specialize y))).some
    (path_exists _ (geometricPoint v)).some (show W (SymbolExtension K n hn) from g)

end
end GL3LLC.Fourier.RelativeBasis
