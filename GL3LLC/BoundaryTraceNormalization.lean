import GL3LLC.BoundaryTraceResidue
import GL3LLC.TameHighCoefficient

/-!
# Normalizing the character after tame base change

The ramification index is a unit when the degree is prime to three.
Dilating the trace character by its inverse gives the normalized residue
character and retains conductor minus one.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.BoundaryTraceNormalization

open ArtinTraceCharacter CubicResidueData BoundaryTraceResidue ResidualCharThree

section Unit

variable (T : Type) [Field T] [ValuativeRel T] [TopologicalSpace T]
  [IsNonarchimedeanLocalField T]

/-- Precomposing with division by a unit preserves the exact conductor. -/
noncomputable def divideByUnit (η : LocalAddCharData T) (v : T) (hv : ord T v = 0) :
    LocalAddCharData T := by
  let χ : ContinuousAddChar T := ⟨η.character.toAddChar.mulShift v⁻¹,
    η.character.continuous.comp (continuous_const.mul continuous_id)⟩
  refine ⟨χ, η.conductor, IsAdditiveConductor.of_boundary ?_ ?_⟩
  · intro x hx
    apply η.isConductor.trivial (v⁻¹*x)
    rwa [mem_lattice, ord_mul, ord_inv, hv, neg_zero, zero_add, ← mem_lattice]
  · intro htriv
    have hv0 : v ≠ 0 := (ord_ne_top_iff T).mp (by simp [hv])
    obtain ⟨x, hx, hn⟩ := η.isConductor.exists_ne_one_of_lt
      (r := -η.conductor-1) (by omega)
    have he : η.character (v⁻¹ * (v*x)) = 1 :=
      htriv (v*x) (by rwa [mem_lattice, ord_mul, hv, zero_add, ← mem_lattice])
    exact hn (by rwa [inv_mul_cancel_left₀ hv0] at he)

theorem divideByUnit_apply (η : LocalAddCharData T) (v : T) (hv : ord T v = 0) (x : T) :
    (divideByUnit T η v hv).character x = η.character (v⁻¹*x) := rfl

end Unit

variable (F T : Type) [Field F] [Field T]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel T] [TopologicalSpace T] [IsNonarchimedeanLocalField T]
  [Algebra F T] [ValuativeExtension F T] [Module.Finite F T]
  (ht : ¬ 3 ∣ Module.finrank F T)

include ht in
theorem index_prime : ¬ 3 ∣ ramificationIndex F T := by
  rw [finrank_eq_ramificationIndex_mul_residueDegree] at ht
  exact fun hd => ht (dvd_mul_of_dvd_left hd _)

variable [CharP (ResidueField F) 3]

include ht in
theorem ord_index : ord F (ramificationIndex F T : F) = 0 := by
  let e := ramificationIndex F T
  have hnn : 0 ≤ ord F (e:F) :=
    (ord_nonneg_iff_mem_integer F _).mpr (show (e:F) ∈ ringOfIntegers F by simp)
  have hnot : ¬ (e:F) ∈ lattice F 1 := by
    intro h
    have hr := (residueMap_eq_zero_iff F (e : ringOfIntegers F)).mpr h
    rw [map_natCast, CharP.cast_eq_zero_iff (ResidueField F) 3] at hr
    exact index_prime F T ht hr
  rw [mem_lattice, not_le] at hnot
  obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt (hnot.trans_le le_top))
  change ord F (e:F) = 0
  rw [← ha] at hnn hnot ⊢
  norm_cast at hnn hnot ⊢
  omega

include ht in
theorem ord_index_top : ord T (ramificationIndex F T : T) = 0 := by
  rw [← map_natCast (algebraMap F T), ord_algebraMap, ord_index F T ht, smul_zero]

variable [CharP (ResidueField T) 3]

omit [CharP (ResidueField F) 3] in
include ht in
theorem index_square : (ramificationIndex F T : ResidueField T)^2 = 1 := by
  have he := index_prime F T ht
  have hm : (ramificationIndex F T)^2 % 3 = 1 := by
    rw [Nat.pow_mod]
    rcases (show ramificationIndex F T % 3 = 1 ∨ ramificationIndex F T % 3 = 2 by omega)
      with h | h <;> rw [h]
  rw [← Nat.cast_pow, CharP.cast_eq_mod (ResidueField T) 3, hm, Nat.cast_one]

variable [IsGalois F T] (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1)
  (hψ₀ : NormalizedPsi F ψ)

include ht hψ hψ₀ in
/-- Construct the normalized additive character on the extension by
dividing the input of the trace character by the ramification index. -/
theorem exists_normalized :
    ∃ u : ringOfIntegers T, (u:T) = (ramificationIndex F T : T) ∧
      ord T (u:T) = 0 ∧ residueMap T u ^ 2 = 1 ∧
      ∃ φ : LocalAddCharData T, φ.conductor = -1 ∧ NormalizedPsi T φ ∧
        ∀ x : T, φ.character x = (traceAddCharData F T ψ).character ((u:T)⁻¹ * x) := by
  let u : ringOfIntegers T := ramificationIndex F T
  have hu : ord T (u:T) = 0 := ord_index_top F T ht
  have hu0 : (u:T) ≠ 0 := (ord_ne_top_iff T).mp (by simp [hu])
  have hr : residueMap T u = (ramificationIndex F T : ResidueField T) :=
    map_natCast (residueMap T) _
  let φ := divideByUnit T (traceAddCharData F T ψ) (u:T) hu
  refine ⟨u, rfl, hu, by rw [hr, index_square F T ht], φ, ?_, ?_, fun _ => rfl⟩
  · exact TameHighCoefficient.trace_conductor F T (ringChar.eq _ 3) ht ψ hψ
  · intro x
    let v : ringOfIntegers T := ⟨(u:T)⁻¹, (ord_nonneg_iff_mem_integer T _).mp
      (by rw [ord_inv, hu, neg_zero])⟩
    have hv : u * (v*x) = x := Subtype.ext (mul_inv_cancel_left₀ hu0 (x:T))
    have he := trace_character F T ψ hψ₀ (v*x)
    rw [← hr, ← map_mul, hv] at he
    exact congrArg Units.val he

end GL3LLC.BoundaryTraceNormalization
