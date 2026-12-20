import GL3LLC.DeligneHenniartWeil

/-!
# Tame restriction up to sign and the exact cyclic high twist

We keep the same induction constant for both representations. The
permutation determinant has square one. In the odd Galois case it is
one, giving the exact comparison over the intermediate field.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.LocalWeil

open CubicInductionConstant CubicEmbeddingRepresentation CubicNormalOverfield
open FiniteGaloisRepresentations MonomialInduction ArtinTraceCharacter IwahoriDeterminantPhase
open scoped Classical CubicNormalOverfield

variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

theorem determinant_lift (V : FDRep ℂ (W F)) (hV : smooth F V) :
    ∃ ω : ContinuousQuasiChar F, determinantCharacter V = lift F ω := by
  have hs : smoothChar F (determinantCharacter V) := by
    obtain ⟨S,hS⟩ := hV
    refine ⟨S, fun g hg => Units.ext ?_⟩
    change LinearMap.det (V.ρ g) = 1
    rw [hS g hg, map_one]
  obtain ⟨ω,hω⟩ := ((reciprocity F).2 _).mp hs
  exact ⟨ω,hω.symm⟩

variable (T : Type) [Field T] [ValuativeRel T] [TopologicalSpace T]
  [IsNonarchimedeanLocalField T] [Algebra F T] [ValuativeExtension F T]
  [Module.Finite F T] [Algebra.IsSeparable F T]

theorem permutation_determinant_sq (g : W F) :
    (determinantCharacter (induced F T 1) g : ℂ)^2 = 1 := by
  have he : determinantCharacter (induced F T 1) g = permutationSign (W F) (Points F T) g := by
    rw [induced, Frame.determinantCharacter_rep, lift_one]
    simp
  rw [he, ← Units.val_pow_eq_pow_val, permutationSign_sq, Units.val_one]

/-- Squared tame restriction, including the induction scalar and every s. -/
theorem restriction_square (hdeg : ¬ residueCharacteristic F ∣ Module.finrank F T)
    (ψ : LocalAddCharData F) (V : FDRep ℂ (W F)) (hV : smooth F V)
    (hw : irreducibleOnWildInertia F V) (hr : 1 < Module.finrank ℂ V) (s : ℂ) :
    ((langlandsConstant F T ψ:ℂ) ^ Module.finrank ℂ V *
      epsilon T (restrict F T V) (traceAddCharData F T ψ) s)^2 =
      (epsilon F V ψ s ^ Module.finrank F T)^2 := by
  obtain ⟨i⟩ := projection_formula F T V
  obtain ⟨g,hg⟩ := DeligneHenniart.tame_tensor F T ψ V hV hw.2
    (no_wild_fixed F V hw hr) (wild_fixes_points F T hdeg) s
  have hu := smooth_restrict F T V hV
  have h := epsilon_iso F _ _ (smooth_vectorInduced F T _ hu)
    (smooth_permutationTensor F T V hV) i ψ s
  rw [epsilon_vector_induced F T ψ _ hu, finrank_restrict, hg] at h
  rw [h, mul_pow, permutation_determinant_sq, one_mul]

variable (hchar : residueCharacteristic F = 3) (ψ : LocalAddCharData F)
  (ν : LocalQuasiCharData F) (d : ℕ) (hd : ν.conductor = d+1)
  (c : Fˣ) (hc : TwistCoefficient F ψ ν (c:F))

include hchar hd hc in
theorem permutation_high (b : ℕ) (hb : PermutationBound F T b) (hgap : 2*b < d)
    (g : W F) (hg : recMap F g = c) (Γ : AdmissibleGamma F ν ψ) (s : ℂ) :
    epsilon F (twist (induced F T 1) (lift F ν.character)) ψ s =
      (determinantCharacter (induced F T 1) g : ℂ)⁻¹ *
        lineEpsilon F ν ψ Γ s ^ Module.finrank F T := by
  apply DeligneHenniart.permutation_line F T hchar ψ ν d hd b hb hgap g _ Γ s
  rw [hg]
  apply DeligneHenniart.truncated F ψ ν d hd hchar c
  simpa only [hd, Nat.add_sub_cancel] using hc.2

include hchar hd hc in
theorem restriction_line_square [IsTopologicalRing F] [IsModuleTopology F T]
    (hdeg : ¬ 3 ∣ Module.finrank F T) (hpos : 0 < d)
    (μ : LocalQuasiCharData T) (hμ : μ.character = ν.character.compNorm)
    (Γ : AdmissibleGamma F ν ψ) (Γ' : AdmissibleGamma T μ (traceAddCharData F T ψ))
    (s : ℂ) :
    ((langlandsConstant F T ψ:ℂ) * lineEpsilon T μ (traceAddCharData F T ψ) Γ' s)^2 =
      (lineEpsilon F ν ψ Γ s ^ Module.finrank F T)^2 := by
  obtain ⟨g,hg⟩ := (reciprocity F).1 c
  have hb : PermutationBound F T 0 :=
    Or.inl (wild_fixes_points F T (by rwa [hchar]))
  have h := permutation_high F T hchar ψ ν d hd c hc 0 hb (by omega) g hg Γ s
  have he : (1 : ContinuousQuasiChar T) * ν.character.compNorm = μ.character := by
    rw [hμ]
    ext u : 1
    rw [ContinuousQuasiChar.mul_apply]
    exact one_mul _
  rw [CyclicHighNorm.twist_epsilon F T ψ ν 1 s, he, epsilon_induced F T ψ μ Γ'] at h
  rw [h, mul_pow, inv_pow, permutation_determinant_sq, inv_one, one_mul]

end GL3LLC.LocalWeil

namespace GL3LLC.CyclicHighNorm

open LocalWeil MonomialInduction IwahoriDeterminantPhase CubicInductionConstant

variable (F E : Type) [Field F] [Field E]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [ValuativeExtension F E] [Module.Finite F E] [IsGalois F E]
  [IsTopologicalRing F] [IsModuleTopology F E]

/-- The exact high-twist identity over the intermediate field. The two
nontrivial quotient characters are handled together as the permutation
representation minus three trivial lines. -/
theorem cyclic_induced_high (hdeg : Module.finrank F E = 3) (hres : residueDegree F E = 1)
    (hchar : residueCharacteristic F = 3) (b : ℕ) (hb : 0 < b)
    (π : ringOfIntegers E) (hπ : (ValuativeRel.valuation E).IsUniformizer (π:E))
    (hderiv : ord E (Polynomial.aeval (π:E)
      (Polynomial.derivative (minpoly F (π:E)))) = ((2*(b:ℤ)+2:ℤ):WithTop ℤ))
    (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1)
    (ν : LocalQuasiCharData F) (d : ℕ) (hd : ν.conductor = d+1) (hhigh : 2*b < d)
    (t : Fˣ) (hlin : TwistCoefficient F ψ ν (t:F))
    (χ : ContinuousQuasiChar E) (hχ : IsMultiplicativeConductor E χ (2*b+1))
    (Γ : AdmissibleGamma F ν ψ) (s : ℂ) :
    epsilon F (twist (induced F E χ) (lift F ν.character)) ψ s =
      (χ (Units.map (algebraMap F E).toMonoidHom t) : ℂ)⁻¹ *
        lineEpsilon F ν ψ Γ s ^ 3 := by
  letI : CharP (ResidueField F) 3 := by
    rw [← hchar]
    exact ringChar.charP _
  obtain ⟨g,hg⟩ := (reciprocity F).1 t
  have hperm := permutation_high F E hchar ψ ν d hd t hlin b
    (cubic_permutation_bound F E hdeg hres b π hπ hderiv) hhigh g hg Γ s
  have hodd : Odd (Module.finrank F E) := by rw [hdeg]; decide
  have hdet : determinantCharacter (induced F E 1) g = 1 :=
    determinant_induced_of_odd F E hodd 1 g
  rw [induced_ratio F E hdeg hres hchar b hb π hπ hderiv ψ hψ ν d hd hhigh t hlin χ hχ s,
    hperm, hdet, Units.val_one, inv_one, one_mul, hdeg]

end GL3LLC.CyclicHighNorm
