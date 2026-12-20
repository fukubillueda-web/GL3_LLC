import GL3LLC.Section17FiniteCharacterExtension

/-!
# The actual principal-unit character for automorphic conductor lowering

In `lem:automorphic-conductor-lowering`, the additive character is trivial on
the maximal ideal and nontrivial on the ring of integers, and `ord b = -a`.
This file constructs the character on `U^a/U^(a+1)` from those hypotheses,
proves that it is nontrivial, and applies the proved extension theorem.

The multiplication of principal units is used with its quadratic error;
there is no assumption that the map `y ↦ 1+y` is an additive homomorphism.
-/

namespace GL3LLC.Section17LoweringUnitLayer

open LanglandsFirstMainLemma

noncomputable section

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- The displacement of an actual positive-depth principal unit. -/
theorem displacement_mem {a : ℕ} (ha : 0 < a)
    {u : Fˣ} (hu : u ∈ unitFiltration F a) :
    (u : F) - 1 ∈ lattice F (a : ℤ) := by
  cases a with
  | zero => omega
  | succ n => exact (mem_unitFiltration_succ_iff_sub_mem_lattice F n u).1 hu

/-- The scalar coefficient sends the next lattice into the additive kernel. -/
theorem scaled_next_lattice_trivial
    (ψ : ContinuousAddChar F) (hψ : IsAdditiveConductor F ψ (-1))
    {a : ℕ} {b y : F}
    (hb : ord F b = ((-(a : ℤ)) : WithTop ℤ))
    (hy : y ∈ lattice F ((a : ℤ) + 1)) :
    ψ (b * y) = 1 := by
  apply hψ.trivial
  have hbmem : b ∈ lattice F (-(a : ℤ)) := by
    rw [mem_lattice, hb]
    simp
  have hmul := mul_mem_lattice F hbmem hy
  simpa using hmul

/-- The explicit character of the principal-unit group at depth `a`.
Its multiplicativity follows from the depth of `(u-1)(v-1)`. -/
def loweringLayerHom
    (a : ℕ) (ha : 0 < a)
    (ψ : ContinuousAddChar F) (hψ : IsAdditiveConductor F ψ (-1))
    (b : F) (hb : ord F b = ((-(a : ℤ)) : WithTop ℤ)) :
    unitFiltration F a →* ℂˣ where
  toFun u := ψ (b * (((u : Fˣ) : F) - 1))
  map_one' := by simp
  map_mul' := by
    intro u v
    have hprod := mul_mem_lattice F
      (displacement_mem ha u.property) (displacement_mem ha v.property)
    have hnext : (((u : Fˣ) : F) - 1) * (((v : Fˣ) : F) - 1) ∈
        lattice F ((a : ℤ) + 1) :=
      lattice_antitone F (by omega) hprod
    have herr := scaled_next_lattice_trivial ψ hψ hb hnext
    change ψ (b * (((u : Fˣ) : F) * ((v : Fˣ) : F) - 1)) = _
    rw [show b * (((u : Fˣ) : F) * ((v : Fˣ) : F) - 1) =
      (b * (((u : Fˣ) : F) - 1) + b * (((v : Fˣ) : F) - 1)) +
        b * ((((u : Fˣ) : F) - 1) * (((v : Fˣ) : F) - 1)) by ring]
    rw [ContinuousAddChar.map_add_eq_mul, ContinuousAddChar.map_add_eq_mul,
      herr, mul_one]

@[simp]
theorem loweringLayerHom_apply
    (a : ℕ) (ha : 0 < a)
    (ψ : ContinuousAddChar F) (hψ : IsAdditiveConductor F ψ (-1))
    (b : F) (hb : ord F b = ((-(a : ℤ)) : WithTop ℤ))
    (u : unitFiltration F a) :
    loweringLayerHom a ha ψ hψ b hb u =
      ψ (b * (((u : Fˣ) : F) - 1)) := rfl

/-- The scalar additive formula descends to the actual unit graded quotient. -/
def loweringGradedCharacter
    (a : ℕ) (ha : 0 < a)
    (ψ : ContinuousAddChar F) (hψ : IsAdditiveConductor F ψ (-1))
    (b : F) (hb : ord F b = ((-(a : ℤ)) : WithTop ℤ)) :
    UnitGradedPiece F a →* ℂˣ :=
  QuotientGroup.lift (unitFiltrationInside F (Nat.le_succ a))
    (loweringLayerHom a ha ψ hψ b hb) (by
      intro u hu
      rw [MonoidHom.mem_ker, loweringLayerHom_apply]
      apply scaled_next_lattice_trivial ψ hψ hb
      have humem := (mem_unitFiltrationInside F (Nat.le_succ a) u).1 hu
      simpa only [Nat.cast_add, Nat.cast_one] using
        (mem_unitFiltration_succ_iff_sub_mem_lattice F a (u : Fˣ)).1 humem)

@[simp]
theorem loweringGradedCharacter_mk
    (a : ℕ) (ha : 0 < a)
    (ψ : ContinuousAddChar F) (hψ : IsAdditiveConductor F ψ (-1))
    (b : F) (hb : ord F b = ((-(a : ℤ)) : WithTop ℤ))
    (u : unitFiltration F a) :
    loweringGradedCharacter a ha ψ hψ b hb (unitGradedMk F a u) =
      ψ (b * (((u : Fˣ) : F) - 1)) := by
  simp [loweringGradedCharacter, unitGradedMk, unitFiltrationQuotientMk]

/-- Exact order of the scalar coefficient makes the graded character
nontrivial; no nontriviality assumption on the constructed character is used. -/
theorem loweringGradedCharacter_ne_one
    (a : ℕ) (ha : 0 < a)
    (ψ : ContinuousAddChar F) (hψ : IsAdditiveConductor F ψ (-1))
    (b : F) (hb : ord F b = ((-(a : ℤ)) : WithTop ℤ)) :
    loweringGradedCharacter a ha ψ hψ b hb ≠ 1 := by
  obtain ⟨x, hx, hψx⟩ := hψ.exists_ne_one_of_lt (r := 0) (by norm_num)
  have hb0 : b ≠ 0 := (ord_ne_top_iff F).1 (by rw [hb]; simp)
  have hbinv : b⁻¹ ∈ lattice F (a : ℤ) := by
    rw [mem_lattice, ord_inv, hb]
    simp
  have hy : b⁻¹ * x ∈ lattice F (a : ℤ) := by
    simpa using mul_mem_lattice F hbinv hx
  cases a with
  | zero => omega
  | succ n =>
      let u₀ : Fˣ := principalUnitOf F n (b⁻¹ * x) hy
      let u : unitFiltration F (n + 1) :=
        ⟨u₀, principalUnitOf_mem F n (b⁻¹ * x) hy⟩
      intro htriv
      have hvalue := congrArg (fun f : UnitGradedPiece F (n + 1) →* ℂˣ =>
        f (unitGradedMk F (n + 1) u)) htriv
      rw [loweringGradedCharacter_mk] at hvalue
      have hbx : b * (((u : Fˣ) : F) - 1) = x := by
        dsimp [u, u₀]
        simp [hb0]
      rw [hbx] at hvalue
      exact hψx hvalue

/-- The character required in the automorphic conductor-lowering proof
exists on the actual local field and has Swan conductor `a` (multiplicative
conductor `a+1`). Its values on `U^a` are proved from the additive data. -/
theorem exists_lowering_character
    (a : ℕ) (ha : 0 < a)
    (ψ : ContinuousAddChar F) (hψ : IsAdditiveConductor F ψ (-1))
    (b : F) (hb : ord F b = ((-(a : ℤ)) : WithTop ℤ)) :
    ∃ χ : ContinuousQuasiChar F,
      IsMultiplicativeConductor F χ (a + 1) ∧
        ∀ u : Fˣ, u ∈ unitFiltration F a →
          χ u = ψ (b * ((u : F) - 1)) := by
  obtain ⟨χ, hcond, hχ⟩ :=
    Section17FiniteCharacterExtension.exists_continuous_extension_of_nontrivial_layer
      a (loweringGradedCharacter a ha ψ hψ b hb)
      (loweringGradedCharacter_ne_one a ha ψ hψ b hb)
  refine ⟨χ, hcond, ?_⟩
  intro u hu
  simpa only [loweringGradedCharacter_mk] using hχ ⟨u, hu⟩

/-- The same extension statement in the manuscript's `1+y` notation. -/
theorem exists_lowering_character_on_one_add
    (n : ℕ)
    (ψ : ContinuousAddChar F) (hψ : IsAdditiveConductor F ψ (-1))
    (b : F) (hb : ord F b = ((-((n + 1 : ℕ) : ℤ)) : WithTop ℤ)) :
    ∃ χ : ContinuousQuasiChar F,
      IsMultiplicativeConductor F χ (n + 2) ∧
        ∀ (y : F) (hy : y ∈ lattice F ((n + 1 : ℕ) : ℤ)),
          χ (principalUnitOf F n y hy) = ψ (b * y) := by
  obtain ⟨χ, hcond, hχ⟩ := exists_lowering_character
    (n + 1) (Nat.succ_pos n) ψ hψ b hb
  refine ⟨χ, hcond, ?_⟩
  intro y hy
  simpa using hχ (principalUnitOf F n y hy) (principalUnitOf_mem F n y hy)

end

end GL3LLC.Section17LoweringUnitLayer
