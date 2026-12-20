import GL3LLC.CubicIwahoriBasis
import LanglandsFirstMainLemma.Basic.CharacterConductorExistence

/-!
# Cubic source congruences

In the uniformizer basis the norm of a uniformizer is exactly the constant
coordinate of its cube. The other two coordinates give the extra digit of
congruence, including for inseparable cubic extensions.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.CubicSourceUnits

open CubicIwahoriBasis

variable (F E : Type) [Field F] [Field E]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [ValuativeExtension F E] [Module.Finite F E]
  (hdeg : Module.finrank F E = 3) (hres : residueDegree F E = 1)

local notation "ι" => algebraMap F E
local notation "ιˣ" => Units.map (RingHom.toMonoidHom (algebraMap F E))

include hdeg hres in
private theorem uniformizer_congruence (pi : ringOfIntegers E)
    (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E)) :
    (pi : E)^3 - ι (Algebra.norm F (pi : E)) ∈ lattice E 4 := by
  set b := basis F E hdeg hres pi hpi with hb
  have h0 : (pi : E) * b 0 = (pi : E)^3 := by simp [hb, basis_apply, pow_succ']
  have h1 : (pi : E) * b 1 = b 0 := by simp [hb, basis_apply, pow_two]
  have h2 : (pi : E) * b 2 = b 1 := by simp [hb, basis_apply]
  have he : b.repr ((pi : E)^3) 2 = Algebra.norm F (pi : E) := by
    rw [← det_emb F E hdeg hres pi hpi, Matrix.det_fin_three]
    simp [emb_apply, ← hb, h0, h1, h2]
  have hx : (pi : E)^3 ∈ lattice E 3 := by
    rw [mem_lattice, ord_pow, ord_uniformizer E hpi]
    norm_num
  have hx' := (CubicIwahoriBasis.mem_lattice_iff F E hdeg hres pi hpi _ _).mp hx
  have hu : ι (Algebra.norm F (pi : E)) = Algebra.norm F (pi : E) • b 2 := by
    simp [hb, basis_apply, Algebra.smul_def]
  rw [hu, CubicIwahoriBasis.mem_lattice_iff F E hdeg hres pi hpi, ← hb]
  intro i
  rw [map_sub, map_smul, Module.Basis.repr_self, Finsupp.sub_apply, Finsupp.smul_apply]
  fin_cases i
  · simpa [hb] using hx' 0
  · simpa [hb] using hx' 1
  · simp [he]

include hdeg hres in
private theorem uniformizer_mem (x : Eˣ) (hx : ord E (x : E) = 1) :
    x ^ 3 / ιˣ (normUnits F E x) ∈ unitFiltration E 1 := by
  let p : ringOfIntegers E := ⟨(x : E), (ord_nonneg_iff_mem_integer E _).mp (by rw [hx]; simp)⟩
  have hp := (ord_eq_one_iff_isUniformizer E _).mp hx
  have ha : ord E (ι (Algebra.norm F (x : E))) = ((3 : ℤ) : WithTop ℤ) := by
    have hram := finrank_eq_ramificationIndex_mul_residueDegree F E
    rw [hdeg, hres, mul_one] at hram
    have hn : ord F (Algebra.norm F (x : E)) = 1 := by
      exact (ord_norm F E (x : E)).trans (by rw [hres, one_nsmul, hx])
    rw [ord_algebraMap, ← hram, hn]
    norm_num
  have hne : ι (Algebra.norm F (x : E)) ≠ 0 := (ιˣ (normUnits F E x)).ne_zero
  rw [mem_unitFiltration_succ_iff_sub_mem_lattice E 0, Units.val_div_eq_div_val,
    Units.val_pow_eq_pow_val]
  change (x : E)^3 / (ι (Algebra.norm F (x : E))) - 1 ∈ lattice E 1
  rw [show (x : E)^3 / (ι (Algebra.norm F (x : E))) - 1 =
      ((x : E)^3 - ι (Algebra.norm F (x : E))) / (ι (Algebra.norm F (x : E))) by
        rw [sub_div, div_self hne], div_mem_lattice_iff E _ _ 3 1 ha]
  exact uniformizer_congruence F E hdeg hres p hp

include hdeg hres in
/-- The cube of every nonzero element agrees with its norm modulo principal units. -/
theorem cube_div_norm_mem (x : Eˣ) :
    x ^ 3 / ιˣ (normUnits F E x) ∈ unitFiltration E 1 := by
  obtain ⟨p, hp⟩ := exists_ord_eq E 1
  have hu := (ord_eq_one_iff_isUniformizer E p).mp hp
  let t := Units.mk0 p hu.ne_zero
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp ((ord_ne_top_iff E).mpr x.ne_zero)
  let y := x / t ^ (n - 1)
  have hy : ord E (y : E) = 1 := by
    unfold y
    rw [Units.val_div_eq_div_val, Units.val_zpow_eq_zpow_val, ord_div, ← hn,
      show ord E ((t : E)^(n - 1)) = ((n - 1 : ℤ) : WithTop ℤ) from ord_uniformizer_zpow E hu _]
    norm_cast
    ring
  let Q : Eˣ →* Eˣ := powMonoidHom 3 / (ιˣ.comp (normUnits F E))
  change Q x ∈ unitFiltration E 1
  have he : x = y * t^(n - 1) := (div_mul_cancel _ _).symm
  rw [he, map_mul, map_zpow]
  exact (unitFiltration E 1).mul_mem (uniformizer_mem F E hdeg hres y hy)
    ((unitFiltration E 1).zpow_mem (uniformizer_mem F E hdeg hres t hp) _)

variable (hchar : residueCharacteristic F = 3)

include hchar in
private theorem three_mem : (3 : F) ∈ lattice F 1 := by
  haveI : CharP (ResidueField F) 3 := by
    rw [← hchar]
    exact ringChar.charP _
  have ht := (residueMap_eq_zero_iff F ((3 : ℕ) : ringOfIntegers F)).mp
    (by rw [map_natCast, CharP.cast_eq_zero (ResidueField F) 3])
  rwa [Subring.coe_natCast, Nat.cast_three] at ht

include hchar in
private theorem cube_mem (n : ℕ) (u : Fˣ) (hu : u ∈ unitFiltration F (n + 1)) :
    u ^ 3 ∈ unitFiltration F (n + 1 + 1) := by
  have hu₀ : (u : F) ∈ lattice F 0 := by
    rw [mem_lattice, (mem_unitGroup_iff_ord_eq_zero F _).mp (unitFiltration_le_unitGroup F _ hu)]
    simp
  rw [mem_unitFiltration_succ_iff_sub_mem_lattice] at hu ⊢
  have hh : ((u : F) - 1)^2 + 3 * (u : F) ∈ lattice F 1 := by
    rw [pow_two]
    exact (lattice F 1).add_mem
      (lattice_antitone F (by omega) (mul_mem_lattice F hu hu))
      (mul_mem_lattice F (three_mem F hchar) hu₀)
  rw [Units.val_pow_eq_pow_val, show (u : F)^3 - 1 =
      ((u : F) - 1) * (((u : F) - 1)^2 + 3 * (u : F)) by ring]
  push_cast at hu ⊢
  exact mul_mem_lattice F hu hh

include hchar in
/-- Every continuous quasicharacter takes principal units to roots of 3-power order. -/
theorem principal_pow (ξ : ContinuousQuasiChar F) (u : Fˣ) (hu : u ∈ unitFiltration F 1) :
    ∃ k : ℕ, ξ u ^ (3^k : ℕ) = 1 := by
  have h (k : ℕ) : u ^ (3^k : ℕ) ∈ unitFiltration F (k + 1) := by
    induction k with
    | zero => simpa using hu
    | succ k ih =>
      rw [pow_succ, pow_mul]
      exact cube_mem F hchar _ _ ih
  let n := (canonicalLocalQuasiCharData F ξ).conductor
  refine ⟨n, ?_⟩
  rw [← map_pow]
  exact (canonicalLocalQuasiCharData F ξ).isConductor.trivial _
    (unitFiltration_antitone F (Nat.le_succ n) (h n))

include hdeg hres hchar in
theorem quasiChar_pow (x : Eˣ) (ξ : ContinuousQuasiChar E) :
    ∃ k : ℕ, ξ (x ^ 3 / ιˣ (normUnits F E x)) ^ (3^k : ℕ) = 1 := by
  haveI : CharP (ResidueField F) 3 := by
    rw [← hchar]
    exact ringChar.charP _
  haveI : CharP (ResidueField E) 3 :=
    CharP.of_ringHom_of_ne_zero (extensionResidueMap F E) 3 (by decide)
  exact principal_pow E (ringChar.eq _ 3) ξ _ (cube_div_norm_mem F E hdeg hres x)

include hchar in
/-- The values of a local additive character have 3-power order. -/
theorem addChar_pow (ψ : LocalAddCharData F) (y : F) :
    ∃ k : ℕ, ψ.character y ^ (3^k : ℕ) = 1 := by
  obtain ⟨r, hr⟩ : ∃ r : ℤ, y ∈ lattice F r := by
    by_cases hy : y = 0
    · exact ⟨0, hy ▸ (lattice F 0).zero_mem⟩
    obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp ((ord_ne_top_iff F).mpr hy)
    exact ⟨r, (mem_lattice F).mpr hr.le⟩
  have hm (k : ℕ) : (3 : F)^k * y ∈ lattice F ((k : ℤ) + r) := by
    induction k with
    | zero => simpa using hr
    | succ k ih =>
      rw [pow_succ', mul_assoc, show (↑(k + 1) : ℤ) + r = 1 + ((k : ℤ) + r) by omega]
      exact mul_mem_lattice F (three_mem F hchar) ih
  let k := (-ψ.conductor - r).toNat
  refine ⟨k, ?_⟩
  change ψ.character.toAddChar y ^ (3^k : ℕ) = 1
  rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  exact ((ψ.trivialOnLattice_iff ((k : ℤ) + r)).mpr (by unfold k; omega)) _ (hm k)

end GL3LLC.CubicSourceUnits
