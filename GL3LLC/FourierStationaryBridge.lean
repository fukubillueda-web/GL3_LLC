import GL3LLC.FourierStationaryTower

open LanglandsFirstMainLemma
open scoped Polynomial LaurentSeries GL3LLC.CloseFields

namespace GL3LLC.Fourier.Stationary
open LocalWeil CubicInductionConstant Invariants FiniteGaloisRepresentations
noncomputable section

variable {k : Type} [Field k] [Finite k] {p : ℕ} [Fact p.Prime] [CharP k p]
  (ψ : FiniteAddChar (ZMod p)) (hψ : ψ ≠ 1)

local notation "F" => k⸨X⸩

/-- The generators in Deligne, Variantes 1.10(i), in multiplicative
notation for the additive group of virtual representations. -/
def differences (k : Type) [Field k] [Finite k] :
    Set (Multiplicative (Grothendieck k⸨X⸩)) :=
  { x | ∃ (L : Type) (_ : Field L) (_ : ValuativeRel L) (_ : TopologicalSpace L)
          (_ : IsNonarchimedeanLocalField L) (_ : Algebra k⸨X⸩ L)
          (_ : ValuativeExtension k⸨X⸩ L) (_ : Module.Finite k⸨X⸩ L)
          (_ : Algebra.IsSeparable k⸨X⸩ L) (χ : ContinuousQuasiChar L),
        x = Multiplicative.ofAdd (virtualClass (ind k L χ) - virtualClass (ind k L 1)) }

/-- Dimension-zero Brauer induction, Deligne (1973), Proposition 1.5
and Variantes 1.10(i), pp. 510, 513. Apply it in a finite Galois
quotient and inflate. Subgroups give finite separable extensions by
Galois correspondence and their characters give lines by reciprocity.
The only invariant in this input is the dimension. -/
axiom brauer_zero (A : WeilObject k⸨X⸩) (h : Set.Finite (Set.range A.val.ρ)) :
    Multiplicative.ofAdd (virtualClass A -
      Module.finrank ℂ A.val • virtualClass (trivialObject k)) ∈
        Subgroup.closure (differences k)

include hψ in
theorem line_identity (χ : LocalQuasiCharData F) :
    phi k ψ (lineRep (lift F χ.character)) (smooth_line F χ) (irreducible_line F χ) =
      numerical F (lineRep (lift F χ.character)) (dt k ψ hψ) (atParameter k) := by
  rw [phi,lineRep_finrank,line_swan,Nat.add_comm 1]
  change _ * lineD ψ χ = _
  rw [linear_bridge ψ hψ,sign_cancel]

theorem trivial_quotient :
    quotient ψ hψ (Multiplicative.ofAdd (virtualClass (trivialObject k))) = 1 := by
  rw [quotient_class,div_eq_one]
  apply Units.ext
  rw [Phi_simple ψ hψ _ (irreducible_line F (trivialQuasiCharData F))]
  exact line_identity ψ hψ (trivialQuasiCharData F)

theorem kernel : Subgroup.closure (differences k) ≤ (quotient (k := k) ψ hψ).ker := by
  apply (Subgroup.closure_le _).mpr
  rintro x ⟨L,_,_,_,_,_,_,_,_,χ,rfl⟩
  exact induction_virtual ψ hψ L χ 1

theorem finite_identity (A : WeilObject F) (hf : Set.Finite (Set.range A.val.ρ)) :
    Phi ψ A = E ψ hψ A := by
  have h := MonoidHom.mem_ker.mp (kernel ψ hψ (brauer_zero A hf))
  change quotient ψ hψ (Multiplicative.ofAdd (virtualClass A) /
    Multiplicative.ofAdd (virtualClass (trivialObject k)) ^ Module.finrank ℂ A.val) = 1 at h
  rwa [map_div,map_pow,trivial_quotient,one_pow,div_one,quotient_class,div_eq_one] at h

include hψ in
theorem phi_numerical (V : FDRep ℂ (W F)) (hs : smooth F V) (hi : LocalWeil.Irreducible F V) :
    phi k ψ V hs hi = numerical F V (dt k ψ hψ) (atParameter k) := by
  obtain ⟨hu,ht,hf⟩ := normalize_spec k V hs hi
  let A : WeilObject F := ⟨V,hs⟩
  have he := restore ψ hψ A _ hu ht hf (finite_identity ψ hψ _ hf)
  exact (Phi_simple ψ hψ A hi).symm.trans (congrArg Units.val he)

include hψ in
/-- The determinant–epsilon identity via stationary phase, with the
logarithmic differential and the geometric Frobenius at t. -/
theorem determinant_epsilon (V : FDRep ℂ (W F)) (hs : smooth F V)
    (hi : LocalWeil.Irreducible F V) (hd : 1 < Module.finrank ℂ V) :
    let N := swan F V + Module.finrank ℂ V
    fourierD k ψ V hs hi = (-1 : ℂ)^N * (residueCard F : ℂ)^((N:ℂ)/2) *
      (determinantCharacter V (atParameter k) : ℂ) * (central F V (logDt k ψ hψ) : ℂ) := by
  intro N
  have h := phi_numerical ψ hψ V hs hi
  have ha := artin_total k ψ hψ V hs hi
  have hz := inertiaFixed_eq_bot _ _ hi hd
  rw [hz,finrank_bot,add_zero,Nat.add_comm] at ha
  letI : Subsingleton (inertiaFixed F V) := Submodule.subsingleton_iff_eq_bot.mpr hz
  have he := central_scale_at V hs (logDt k ψ hψ) (atParameter k)
  rw [atParameter_rec,dt_scale] at he
  rw [phi,numerical,LinearMap.det_eq_one_of_subsingleton,mul_one,he,Units.val_mul,← ha,
    Nat.add_comm (Module.finrank ℂ V)] at h
  rw [← sign_cancel N (fourierD k ψ V hs hi)]
  change (-1 : ℂ)^N * fourierD k ψ V hs hi = _ at h
  rw [h]
  ring

include hψ in
theorem uniformizer_change (T : k⸨X⸩) (hT : 0 < T.order) (h1 : T.order = 1)
    (χ : LocalQuasiCharData k⸨X⸩) :
    lineD ψ (coordinate T hT χ) / lineD ψ χ =
      (χ.character (Units.mk0 (LaurentSeries.derivative k T)
        (uniformizer_derivative T hT h1)) : ℂ) :=
  rank_one_coordinate ψ hψ (linear_bridge ψ hψ) T hT h1 χ

open CubicResidueData in
theorem determinant_epsilon_three [CharP k 3] (V : FDRep ℂ (W F)) (hs : smooth F V)
    (hi : LocalWeil.Irreducible F V) (hd : Module.finrank ℂ V = 3) :
    let N := swan F V + 3
    fourierD k standardPsi0 V hs hi = (-1 : ℂ)^N * (Nat.card k : ℂ)^((N:ℂ)/2) *
      (determinantCharacter V (atParameter k) : ℂ) * (central F V (laurentPsi k) : ℂ) := by
  have hc : residueCard F = Nat.card k := by
    letI := residueFieldFintype F
    rw [← Nat.card_congr (CloseFields.laurentResidue k).symm.toEquiv,Nat.card_eq_fintype_card]
    rfl
  have h := determinant_epsilon standardPsi0 standard_ne_one V hs hi (by omega)
  dsimp only at h
  rw [hd,logDt_eq,hc] at h
  exact h

end
end GL3LLC.Fourier.Stationary
