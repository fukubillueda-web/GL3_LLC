import GL3LLC.CloseFieldData
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.RingTheory.Ideal.Quotient.PowTransition

/-!
# The Deligne triple attached to a pointed truncated ring

The module at level `n` is the image of the maximal ideal in the
truncation at level `n + 1`. Reducing once more gives the structural map.
Each chosen uniformizer identifies this module with the regular module
of the level-`n` truncation.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.CloseFields

noncomputable section

variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] (n : ℕ)

/-- The image of the maximal ideal modulo its `(n + 1)`st power. -/
def tripleIdeal : Ideal (Trunc F (n + 1)) :=
  Ideal.map (reduce F (n + 1)) (IsLocalRing.maximalIdeal (ringOfIntegers F))

/-- The module of the level-`n` Deligne triple. -/
abbrev TripleModule := ↥(tripleIdeal F n)

theorem triple_rep (x : TripleModule F n) :
    ∃ a ∈ IsLocalRing.maximalIdeal (ringOfIntegers F), reduce F (n + 1) a = x.val :=
  Ideal.mem_image_of_mem_map_of_surjective _ (reduce_surjective F (n + 1)) x.property

/-- The maximal ideal in the truncation at level `n + 1` is annihilated by
the `n`th power of the maximal ideal of the ring of integers. -/
instance : Module (Trunc F n) (TripleModule F n) := by
  apply Module.IsTorsionBySet.module (R := ringOfIntegers F)
    (I := IsLocalRing.maximalIdeal (ringOfIntegers F) ^ n)
  intro x a
  obtain ⟨b, hb, he⟩ := triple_rep F n x
  apply Subtype.ext
  change reduce F (n + 1) a.val * x.val = 0
  rw [← he, ← map_mul, reduce, Ideal.Quotient.eq_zero_iff_mem, pow_succ]
  exact Ideal.mul_mem_mul a.property hb

theorem triple_smul (a : ringOfIntegers F) (x : TripleModule F n) :
    (reduce F n a • x).val = reduce F (n + 1) a * x.val := rfl

/-- Projection from level `n + 1` to level `n`, restricted to the maximal ideal. -/
def tripleEpsilon : TripleModule F n →ₗ[Trunc F n] Trunc F n where
  toFun x := Ideal.Quotient.factorPowSucc (IsLocalRing.maximalIdeal (ringOfIntegers F)) n x.val
  map_add' x y := map_add _ x.val y.val
  map_smul' a x := by
    obtain ⟨b, rfl⟩ := reduce_surjective F n a
    rw [triple_smul, map_mul]
    rfl

theorem tripleEpsilon_rep (x : TripleModule F n) (a : ringOfIntegers F)
    (h : x.val = reduce F (n + 1) a) : tripleEpsilon F n x = reduce F n a := by
  change Ideal.Quotient.factorPowSucc (IsLocalRing.maximalIdeal (ringOfIntegers F)) n x.val = _
  rw [h]
  rfl

variable (π : ringOfIntegers F) (hπ : ord F (π : F) = 1)

/-- The class of the chosen uniformizer in the triple module. -/
def triplePoint : TripleModule F n :=
  ⟨reduce F (n + 1) π, Ideal.mem_map_of_mem _ (by
    have h := (LocalCorrectionCharacter.mem_maximalIdeal_pow_iff_mem_lattice F 1 π).mpr
      (by simp [mem_lattice, hπ])
    simpa only [pow_one] using h)⟩

@[simp] theorem tripleEpsilon_point :
    tripleEpsilon F n (triplePoint F n π hπ) = reduce F n π := rfl

private theorem point_mul (a : ringOfIntegers F) :
    (reduce F n a • triplePoint F n π hπ).val = reduce F (n + 1) (π * a) := by
  rw [triple_smul, map_mul, mul_comm]
  rfl

private theorem point_bijective :
    Function.Bijective (LinearMap.toSpanSingleton (Trunc F n) _ (triplePoint F n π hπ)) := by
  constructor
  · intro a b h
    obtain ⟨u, rfl⟩ := reduce_surjective F n a
    obtain ⟨v, rfl⟩ := reduce_surjective F n b
    have he := congrArg Subtype.val h
    change (reduce F n u • triplePoint F n π hπ).val =
      (reduce F n v • triplePoint F n π hπ).val at he
    rw [point_mul, point_mul, reduce_eq_iff, Subring.coe_mul, Subring.coe_mul,
      ← mul_sub, Nat.cast_add, Nat.cast_one, add_comm] at he
    rw [reduce_eq_iff]
    have h0 : (π : F) ≠ 0 := (ord_ne_top_iff F).mp (by simp [hπ])
    have hd := (div_mem_lattice_iff F (π : F) _ 1 (n : ℤ) hπ).mpr he
    rwa [mul_div_cancel_left₀ _ h0] at hd
  · intro x
    obtain ⟨u, hu, he⟩ := triple_rep F n x
    have hgen : IsLocalRing.maximalIdeal (ringOfIntegers F) = Ideal.span {π} :=
      ((ord_eq_one_iff_isUniformizer F _).mp hπ).is_generator
    rw [hgen, Ideal.mem_span_singleton] at hu
    obtain ⟨v, rfl⟩ := hu
    exact ⟨reduce F n v, Subtype.ext ((point_mul F n π hπ v).trans he)⟩

/-- Multiplication by the uniformizer exhibits the module as free of rank one. -/
def tripleFrame : Trunc F n ≃ₗ[Trunc F n] TripleModule F n :=
  LinearEquiv.ofBijective _ (point_bijective F n π hπ)

theorem tripleFrame_apply (a : Trunc F n) :
    tripleFrame F n π hπ a = a • triplePoint F n π hπ := rfl

theorem tripleFrame_reduce (a : ringOfIntegers F) :
    (tripleFrame F n π hπ (reduce F n a)).val = reduce F (n + 1) (π * a) :=
  point_mul F n π hπ a

theorem tripleEpsilon_frame (a : Trunc F n) :
    tripleEpsilon F n (tripleFrame F n π hπ a) = a * reduce F n π := by
  rw [tripleFrame_apply, map_smul, tripleEpsilon_point, smul_eq_mul]

namespace Proximity

variable {F n} {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (C : Proximity F K n)

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

/-- The semilinear identification of the two maximal-ideal quotients
induced by the pointed isomorphism of truncated rings. -/
def moduleIso : TripleModule F n ≃ₛₗ[RingHomClass.toRingHom C.iso] TripleModule K n :=
  (tripleFrame F n C.left C.ord_left).symm.trans
    (C.iso.toSemilinearEquiv.trans (tripleFrame K n C.right C.ord_right))

@[simp] theorem moduleIso_symm (x : TripleModule K n) :
    C.moduleIso.symm x = C.symm.moduleIso x := rfl

theorem moduleIso_frame (a : Trunc F n) :
    C.moduleIso (tripleFrame F n C.left C.ord_left a) =
      tripleFrame K n C.right C.ord_right (C.iso a) := by
  change tripleFrame K n C.right C.ord_right (C.iso
    ((tripleFrame F n C.left C.ord_left).symm (tripleFrame F n C.left C.ord_left a))) = _
  rw [LinearEquiv.symm_apply_apply]

@[simp] theorem moduleIso_point :
    C.moduleIso (triplePoint F n C.left C.ord_left) = triplePoint K n C.right C.ord_right := by
  simpa only [tripleFrame_apply, map_one, one_smul] using C.moduleIso_frame 1

theorem moduleIso_smul (a : Trunc F n) (x : TripleModule F n) :
    C.moduleIso (a • x) = C.iso a • C.moduleIso x :=
  C.moduleIso.map_smulₛₗ a x

/-- In integral coordinates the map takes the class of `π * u` to the
class of `π' * v` whenever the classes of `u` and `v` match at level `n`. -/
theorem moduleIso_mul (x : TripleModule F n) (u : ringOfIntegers F) (v : ringOfIntegers K)
    (hx : x.val = reduce F (n + 1) (C.left * u))
    (huv : C.iso (reduce F n u) = reduce K n v) :
    (C.moduleIso x).val = reduce K (n + 1) (C.right * v) := by
  have he : x = tripleFrame F n C.left C.ord_left (reduce F n u) :=
    Subtype.ext (hx.trans (tripleFrame_reduce F n C.left C.ord_left u).symm)
  rw [he, moduleIso_frame, huv, tripleFrame_reduce]

/-- The structural square in the Deligne triple commutes. -/
@[simp] theorem epsilon_moduleIso (x : TripleModule F n) :
    tripleEpsilon K n (C.moduleIso x) = C.iso (tripleEpsilon F n x) := by
  obtain ⟨a, rfl⟩ := (tripleFrame F n C.left C.ord_left).surjective x
  rw [moduleIso_frame, tripleEpsilon_frame, tripleEpsilon_frame, map_mul, C.uniformizer]

/-- The choice of the image of the uniformizer determines the whole module map. -/
theorem moduleIso_unique (e : TripleModule F n ≃ₛₗ[RingHomClass.toRingHom C.iso] TripleModule K n)
    (he : e (triplePoint F n C.left C.ord_left) = triplePoint K n C.right C.ord_right) :
    e = C.moduleIso := by
  ext x
  obtain ⟨a, rfl⟩ := (tripleFrame F n C.left C.ord_left).surjective x
  rw [moduleIso_frame, tripleFrame_apply, tripleFrame_apply, LinearEquiv.map_smulₛₗ, he]
  rfl

end Proximity
end
end GL3LLC.CloseFields
