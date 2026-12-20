import GL3LLC.DepressedHighTwist
import GL3LLC.HighWeilTwist

/-!
# Matching all high twists in the boundary descent

The linearizer for the Weil calculation can also be used in the
automorphic calculation. Restriction of the determinant to a lift of
this coefficient identifies the scalar factors on the two sides.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.CubicParameter

open GodementJacquet AutomorphicCubic IwahoriDeterminantPhase
open Section17ClassicalDepth CubicStationaryArithmetic CubicInductionConstant
open CategoryTheory

variable {F M : Type} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharP (ResidueField F) 3]
  [AddCommGroup M] [Module ℂ M] {m : ℕ} (A : CubicParameter F m)
  (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1) (hp : ¬ 3 ∣ m)
  (N s : F) (hA : A.Depressed N s)
  (hs : s = 0 ∨ ∃ h : ℕ, m = 2*h ∧ ord F s = ((-(h:ℤ) : ℤ) : WithTop ℤ))
  (had : A.IsAdapted ψ) (ρ : Representation ℂ (Group3 F) M)
  (ξ : ContinuousQuasiChar A.E) (hmodel : A.Model ψ ρ ξ)

local notation "p₃" => (ringChar.eq (ResidueField F) 3)

include hψ hp hA hs had hmodel

/-- The automorphic high-twist formula, expressed in terms of the
constant coefficient of the given depressed equation. -/
theorem boundary_high_automorphic (ν : LocalQuasiCharData F)
    (hhi : m < 2*(ν.conductor-1)) (c : Fˣ) (hc : TwistCoefficient F ψ ν (c:F)) :
    swanConductor F (twist F ρ ν.character) = 3*(ν.conductor-1) ∧
    ∀ (Γ : AdmissibleGamma F ν ψ) (z : ℂ),
      epsilon F (twist F ρ ν.character) ψ z =
        (ξ (A.scalarUnits c) : ℂ)⁻¹ * LocalWeil.lineEpsilon F ν ψ Γ z ^ 3 := by
  have hA' : A.Depressed A.N s := by
    rw [A.depressed_norm_eq hp N s hA]
    exact hA
  have hs' : s = 0 ∨ ord F s = ((-((m/2:ℕ):ℤ):ℤ):WithTop ℤ) := by
    rcases hs with hz | ⟨h,hm,ho⟩
    · exact Or.inl hz
    · right
      rwa [show m/2 = h by omega]
  exact A.high_automorphic_at ψ hψ p₃ hp s hA' hs' had ρ ξ hmodel ν hhi c hc

open LocalWeil

variable (T : Type) [Field T] [ValuativeRel T] [TopologicalSpace T]
  [IsNonarchimedeanLocalField T] [Algebra F T] [ValuativeExtension F T]
  [Module.Finite F T] [IsGalois F T] (ht : ¬ 3 ∣ Module.finrank F T)
  (b : ℕ) (he : ramificationIndex F T * m = 4*b)
  (D : CubicParameter T (4*b)) [IsGalois T D.E] (hD : D.HasDifferent (2*b))
  (χ : ContinuousQuasiChar D.E) (hχ : IsMultiplicativeConductor D.E χ (2*b+1))
  (V : FDRep ℂ (W F)) (hsm : smooth F V) (hwild : irreducibleOnWildInertia F V)
  (hdim : Module.finrank ℂ V = 3) (hsw : LocalWeil.swan F V = m)
  (hdet : ∀ g, determinantCharacter V g = ξ (A.scalarUnits (recMap F g)))
  (hres : Nonempty (restrict F T V ≅ induced T D.E χ))

include ht he hD hχ hsm hwild hdim hsw hdet hres in
/-- The entire twisted comparison in the range `2d > m`, for the
extension of the cyclic cubic induction over the tame field. -/
theorem boundary_high_match (ν : LocalQuasiCharData F) (hhi : m < 2*(ν.conductor-1)) :
    let R := MonomialInduction.twist V (lift F ν.character)
    let P := GodementJacquet.twist F ρ ν.character
    let r := S m (ν.conductor-1)
    smooth F R ∧ Irreducible F R ∧ irreducibleOnWildInertia F R ∧
      artinConductor F R = r+3 ∧ LocalWeil.swan F R = r ∧ swanConductor F P = r ∧
      ∀ z : ℂ, LocalWeil.epsilon F R ψ z = GodementJacquet.epsilon F P ψ z := by
  have hirr : Irreducible F V := ⟨fun U hU => hwild.1 U fun g _ => hU g.val, hwild.2⟩
  have hm : 0 < m := Nat.pos_of_ne_zero fun hz => hp (by simp [hz])
  have hb : 0 < b := by
    have hpos := Nat.mul_pos (ramificationIndex_pos F T) hm
    omega
  have hdiff : ord D.E (Polynomial.aeval (D.pi : D.E)
      (Polynomial.derivative (minpoly T (D.pi : D.E)))) = ((2*(b:ℤ)+2:ℤ):WithTop ℤ) := by
    unfold HasDifferent at hD
    rw [hD]
    norm_cast
  obtain ⟨ω,c,hω,_,hc,hW,hε⟩ := high_weil F T p₃ ht ψ hψ V hsm hirr hdim m hsw hp
    ν (ν.conductor-1) (by omega) hhi D.E D.degree D.res b hb he D.pi D.uniformizer
    hdiff χ hχ hres
  obtain ⟨hP,hε'⟩ := A.boundary_high_automorphic ψ hψ hp N s hA hs had ρ ξ hmodel ν hhi c hc
  have hirr' := CubicWeil.irreducible_twist F V (lift F ν.character) hirr
  have hS : S m (ν.conductor-1) = 3*(ν.conductor-1) := max_eq_right (by omega)
  dsimp only
  rw [hS]
  refine ⟨smooth_twist F V _ hsm, hirr', irreducible_wild_twist F V hwild _,
    ?_, hW, hP, ?_⟩
  · rw [swan_of_irreducible F _ hirr' (by rw [MonomialInduction.finrank_twist, hdim]; decide),
      MonomialInduction.finrank_twist, hdim] at hW
    omega
  · intro z
    obtain ⟨Γ⟩ : Nonempty (AdmissibleGamma F ν ψ) := AdmissibleGamma.exists_admissible
    obtain ⟨g,hg⟩ := (reciprocity F).1 c
    have hv := hdet g
    rw [hω, lift_apply, hg] at hv
    rw [hε Γ z, hε' Γ z, hv]

end GL3LLC.CubicParameter
