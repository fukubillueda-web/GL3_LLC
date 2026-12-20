import GL3LLC.LaurentRamification
import GL3LLC.FourierDt
import GL3LLC.FourierWeilLine

/-!
# The tame symbol on the cover vⁿ = −z

For even n the norm of v is z. At prime-to-three degree the pullback
of a character whose unit part is killed by n is unramified. The value
of its geometric Frobenius is independent of the chosen cover.
-/

open LanglandsFirstMainLemma
open scoped LaurentSeries GL3LLC.CloseFields

namespace GL3LLC.Fourier

open HahnSeries LaurentEmbedding LocalWeil

noncomputable section

variable (k : Type) [Field k] (n : ℕ) (hn : 0 < n)

/-- The base parameter z in the cover coordinate v. -/
def symbolParameter : k⸨X⸩ := -single (n : ℤ) 1

theorem symbolParameter_order : (symbolParameter k n).order = n := by
  rw [symbolParameter, order_neg, order_single one_ne_zero]

include hn in
theorem symbolParameter_pos : 0 < (symbolParameter k n).order := by
  rw [symbolParameter_order]
  exact_mod_cast hn

abbrev SymbolExtension (k : Type) [Field k] (n : ℕ) (hn : 0 < n) :=
  Extension (symbolParameter k n) (symbolParameter_pos k n hn)

/-- The parameter v regarded as a unit of the extension field. -/
def symbolUnit (k : Type) [Field k] (n : ℕ) (hn : 0 < n) : (SymbolExtension k n hn)ˣ :=
  Units.map (Extension.identify _ (symbolParameter_pos k n hn)).toMonoidHom (parameterUnit k)

theorem symbol_degree : Module.finrank k⸨X⸩ (SymbolExtension k n hn) = n := by
  rw [Extension.degree, symbolParameter_order, Int.toNat_natCast]

theorem symbol_separable [CharP k 3] (hp : ¬ 3 ∣ n) :
    Algebra.IsSeparable k⸨X⸩ (SymbolExtension k n hn) :=
  Extension.separable_of_tame _ _ n (symbolParameter_order k n) hp

theorem symbol_minpoly :
    minpoly k⸨X⸩ (symbolUnit k n hn : SymbolExtension k n hn) =
      Polynomial.X ^ n + Polynomial.C (single 1 1) := by
  let T := symbolParameter k n
  let hT := symbolParameter_pos k n hn
  let pb := powerBasis T hT (Extension.identify T hT) (Extension.algebraMap_apply T hT)
  change minpoly k⸨X⸩ pb.gen = _
  symm
  apply Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic pb.isIntegral_gen)
    (Polynomial.monic_X_pow_add_C _ hn.ne')
  · apply minpoly.dvd
    rw [map_add, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, Extension.parameter]
    change (Extension.identify T hT (single 1 1)) ^ n + Extension.identify T hT T = 0
    rw [← map_pow, monomial_pow, ← map_add]
    rw [show single (n : ℤ) (1 : k) + T = 0 from add_neg_cancel _, map_zero]
  · rw [Polynomial.natDegree_X_pow_add_C, pb.natDegree_minpoly, ← pb.finrank,
      symbol_degree k n hn]

/-- In even degree the sign from the polynomial constant term is positive. -/
theorem symbol_norm (heven : Even n) :
    normUnits k⸨X⸩ (SymbolExtension k n hn) (symbolUnit k n hn) = parameterUnit k := by
  let T := symbolParameter k n
  let hT := symbolParameter_pos k n hn
  let pb := powerBasis T hT (Extension.identify T hT) (Extension.algebraMap_apply T hT)
  apply Units.ext
  rw [coe_normUnits, norm_apply, parameterUnit_val]
  change Algebra.norm k⸨X⸩ pb.gen = _
  have hm : minpoly k⸨X⸩ pb.gen = Polynomial.X ^ n + Polynomial.C (single 1 1) :=
    symbol_minpoly k n hn
  rw [Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly, hm, ← pb.finrank,
    symbol_degree k n hn, heven.neg_one_pow, one_mul, Polynomial.coeff_add,
    Polynomial.coeff_X_pow, if_neg hn.ne, zero_add, Polynomial.coeff_C_zero]

variable [Finite k]

theorem symbolUnit_ord :
    ord (SymbolExtension k n hn) (symbolUnit k n hn : SymbolExtension k n hn) = 1 :=
  parameterUnit_ord k

theorem symbol_value (heven : Even n) (χ : ContinuousQuasiChar k⸨X⸩) :
    χ.compNorm (symbolUnit k n hn) = χ (parameterUnit k) :=
  congrArg χ (symbol_norm k n hn heven)

/-- For a valuation-zero Laurent series, substitution leaves the
constant coefficient unchanged. The quotient is a principal unit. -/
private theorem principal_quotient (T : k⸨X⸩) (hT : 0 < T.order)
    (u : k⸨X⸩ˣ) (hu : u ∈ unitGroup k⸨X⸩) :
    u / Units.map (embed T hT).toMonoidHom u ∈ unitFiltration k⸨X⸩ 1 := by
  have ho : (u : k⸨X⸩).order = 0 := by
    apply WithTop.coe_injective
    rw [← WittPolar.ord_laurent u.ne_zero, WithTop.coe_zero]
    exact (mem_unitGroup_iff_ord_eq_zero _ _).mp hu
  have hv : (embed T hT (u : k⸨X⸩)).order = 0 := by rw [embed_order, ho, mul_zero]
  have hvn := (map_ne_zero_iff (embed T hT) (embed T hT).injective).mpr u.ne_zero
  have hvo : ord k⸨X⸩ (embed T hT (u : k⸨X⸩)) = ↑(0 : ℤ) := by
    rw [WittPolar.ord_laurent hvn, hv]
  rw [mem_unitFiltration_succ_iff_sub_mem_lattice, Units.val_div_eq_div_val]
  change (u : k⸨X⸩) / embed T hT (u : k⸨X⸩) - 1 ∈ lattice k⸨X⸩ 1
  rw [← div_self hvn, ← sub_div, div_mem_lattice_iff _ _ _ _ _ hvo, zero_add,
    laurent_mem_lattice_iff]
  intro i hi
  rw [coeff_sub, sub_eq_zero]
  by_cases hi0 : i = 0
  · have he := embed_leading T hT (u : k⸨X⸩)
    rw [leadingCoeff_eq, hv, ho, zpow_zero, one_mul, leadingCoeff_eq, ho] at he
    exact hi0.symm ▸ he.symm
  rw [coeff_eq_zero_of_lt_order (by omega), coeff_eq_zero_of_lt_order (by omega)]

variable [CharP k 3]

/-- At prime-to-three degree, every unit is the product of a scalar
unit and an nth power of a principal unit. -/
private theorem unit_decomposition (hp : ¬ 3 ∣ n)
    (u : (SymbolExtension k n hn)ˣ) (hu : u ∈ unitGroup (SymbolExtension k n hn)) :
    ∃ (x : k⸨X⸩ˣ) (y : (SymbolExtension k n hn)ˣ),
      x ∈ unitGroup k⸨X⸩ ∧ y ∈ unitGroup (SymbolExtension k n hn) ∧
      u = y ^ n * Units.map (algebraMap k⸨X⸩ (SymbolExtension k n hn)).toMonoidHom x := by
  let x : k⸨X⸩ˣ := u
  have hx : x ∈ unitGroup k⸨X⸩ := hu
  let T := symbolParameter k n
  let hT := symbolParameter_pos k n hn
  let U : unitFiltration k⸨X⸩ 1 := ⟨_, principal_quotient k T hT x hx⟩
  obtain ⟨y, hy⟩ := (principal_pow_bijective k⸨X⸩ (ringChar.eq _ 3) n hp).2 U
  refine ⟨x, y.val, hx, unitFiltration_le_unitGroup k⸨X⸩ 1 y.property, ?_⟩
  have he : y.val ^ n = x / Units.map (embed T hT).toMonoidHom x :=
    congrArg Subtype.val hy
  change x = y.val ^ n * Units.map (embed T hT).toMonoidHom x
  rw [he, div_mul_cancel]

theorem symbol_unramified_map {B : Type*} [CommGroup B] (hp : ¬ 3 ∣ n) (χ : k⸨X⸩ˣ →* B)
    (hkill : ∀ u ∈ unitGroup k⸨X⸩, χ u ^ n = 1) :
    ∀ u ∈ unitGroup (SymbolExtension k n hn), χ (normUnits k⸨X⸩ (SymbolExtension k n hn) u) = 1 := by
  intro u hu
  obtain ⟨x, y, hx, hy, rfl⟩ := unit_decomposition k n hn hp u hu
  let E := SymbolExtension k n hn
  have hy' : normUnits k⸨X⸩ E y ∈ unitGroup k⸨X⸩ := by
    rw [mem_unitGroup_iff_ord_eq_zero, coe_normUnits, ord_norm,
      (mem_unitGroup_iff_ord_eq_zero _ _).mp hy, smul_zero]
  have he : normUnits k⸨X⸩ E (Units.map (algebraMap k⸨X⸩ E).toMonoidHom x) = x ^ n := by
    apply Units.ext
    rw [coe_normUnits, norm_apply, Units.val_pow_eq_pow_val]
    change Algebra.norm k⸨X⸩ (algebraMap k⸨X⸩ E (x : k⸨X⸩)) = _
    rw [Algebra.norm_algebraMap, symbol_degree k n hn]
  rw [map_mul, map_pow, he, map_mul, map_pow, map_pow, hkill _ hy', hkill _ hx, one_mul]

theorem symbol_unramified (hp : ¬ 3 ∣ n) (χ : ContinuousQuasiChar k⸨X⸩)
    (hkill : ∀ u ∈ unitGroup k⸨X⸩, χ u ^ n = 1) :
    ∀ u ∈ unitGroup (SymbolExtension k n hn), χ.compNorm u = 1 := by
  exact symbol_unramified_map k n hn hp χ.toMonoidHom hkill

theorem symbol_lift_unramified (hp : ¬ 3 ∣ n) (χ : ContinuousQuasiChar k⸨X⸩)
    (hkill : ∀ u ∈ unitGroup k⸨X⸩, χ u ^ n = 1) :
    unramified (SymbolExtension k n hn) (lift _ χ.compNorm) := by
  intro g hg
  exact symbol_unramified k n hn hp χ hkill _ (recMap_mem_unitGroup_of_mem_inertia _ g hg)

/-- Evaluation at any geometric Frobenius lift above the cover. -/
theorem symbol_geometric (heven : Even n) (hp : ¬ 3 ∣ n)
    (χ : ContinuousQuasiChar k⸨X⸩) (hkill : ∀ u ∈ unitGroup k⸨X⸩, χ u ^ n = 1)
    (g : W (SymbolExtension k n hn))
    (hg : ord (SymbolExtension k n hn) (recMap _ g : SymbolExtension k n hn) = 1) :
    lift (SymbolExtension k n hn) χ.compNorm g = χ (parameterUnit k) := by
  have hu : recMap _ g / symbolUnit k n hn ∈ unitGroup (SymbolExtension k n hn) := by
    rw [mem_unitGroup_iff_ord_eq_zero, Units.val_div_eq_div_val, ord_div, hg, symbolUnit_ord]
    norm_num
  have he := symbol_unramified k n hn hp χ hkill _ hu
  rw [map_div, div_eq_one, symbol_value k n hn heven] at he
  exact he

/-- Twice the order of the residue multiplicative group works for every
tame character. -/
theorem exists_symbol_degree (χ : ContinuousQuasiChar k⸨X⸩)
    (hχ : QuasiCharTrivialOnUnitFiltration k⸨X⸩ χ 1) :
    ∃ n : ℕ, 0 < n ∧ Even n ∧ ¬ 3 ∣ n ∧ ∀ u ∈ unitGroup k⸨X⸩, χ u ^ n = 1 := by
  let F := k⸨X⸩
  have hq := one_lt_residueCard F
  have hd : 3 ∣ residueCard F := by
    letI := residueFieldFintype F
    exact (prime_dvd_char_iff_dvd_card (R := ResidueField F) 3).mp (by rw [ringChar.eq _ 3])
  refine ⟨(residueCard F - 1) * 2, by omega, ⟨residueCard F - 1, by omega⟩,
    by omega, ?_⟩
  intro u hu
  let v : unitFiltration F 0 := ⟨u, hu⟩
  have hh := pow_card_eq_one' (x := unitFiltrationQuotientMk F (Nat.zero_le 1) v)
  rw [unitFiltrationQuotient_card_zero F (show 0 < 1 by decide), Nat.sub_self,
    pow_zero, mul_one, ← map_pow, unitFiltrationQuotientMk_eq_one_iff, Subgroup.coe_pow] at hh
  rw [pow_mul, ← map_pow, hχ _ hh, one_pow]

/-- The restricted Weil character on a single cover has trivial inertia
and the specified value at every geometric Frobenius lift. -/
theorem tame_symbol (χ : ContinuousQuasiChar k⸨X⸩)
    (hχ : QuasiCharTrivialOnUnitFiltration k⸨X⸩ χ 1) :
    ∃ (n : ℕ) (hn : 0 < n) (_ : Even n) (hp : ¬ 3 ∣ n),
      let E := SymbolExtension k n hn
      letI := symbol_separable k n hn hp
      let μ := (lift k⸨X⸩ χ).comp (inclusion k⸨X⸩ E)
      unramified E μ ∧ ∀ g : W E, ord E (recMap E g : E) = 1 → μ g = χ (parameterUnit k) := by
  obtain ⟨n, hn, heven, hp, hkill⟩ := exists_symbol_degree k χ hχ
  refine ⟨n, hn, heven, hp, ?_⟩
  letI := symbol_separable k n hn hp
  dsimp only
  rw [← lift_compNorm]
  exact ⟨symbol_lift_unramified k n hn hp χ hkill,
    symbol_geometric k n hn heven hp χ hkill⟩

end

end GL3LLC.Fourier
