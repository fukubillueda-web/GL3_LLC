import GL3LLC.FourierSimpleFiltration
import GL3LLC.FourierInduction

/-!
# Three multiplicative invariants of virtual Weil representations

The geometric input is exactness of the local transform before
taking determinants. The numerical input is Deligne's exact sequence
law for the ordinary local constant. Inertia invariants are treated
by averaging, with no splitting assumed for the original sequence.
-/

open LanglandsFirstMainLemma
open scoped LaurentSeries GL3LLC.CloseFields

namespace GL3LLC.Fourier

open LocalWeil MonomialInduction CubicInductionConstant CategoryTheory

noncomputable section

namespace Invariants

section Local

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- Deligne (1973), Theorem 4.1 (1), for ordinary smooth complex
representations, with a common additive character and measure. -/
axiom epsilon_exact {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (A B C : WeilObject F) (h : Short A B C)
    (ψ : LocalAddCharData F) :
    epsilon F B.val ψ 0 = epsilon F A.val ψ 0 * epsilon F C.val ψ 0

theorem numerical_exact (A B C : WeilObject F) (h : Short A B C)
    (ψ : LocalAddCharData F) (hψ : ψ.conductor = 0) (g : W F) :
    numerical F B.val ψ g = numerical F A.val ψ g * numerical F C.val ψ g := by
  have he := epsilon_exact A B C h ψ
  obtain ⟨i,p,hi,hx,hp,qi,qp⟩ := h
  rw [numerical_eq _ _ _ hψ, numerical_eq _ _ _ hψ, numerical_eq _ _ _ hψ, he,
    inertiaFixed_det _ _ _ _ B.property i p hi hx hp qi qp g,mul_mul_mul_comm]

theorem numerical_ne_zero (V : FDRep ℂ (W F)) (ψ : LocalAddCharData F) (g : W F) :
    numerical F V ψ g ≠ 0 := by
  have hq : (residueCard F : ℂ) ≠ 0 := by
    exact_mod_cast (show residueCard F ≠ 0 by have := one_lt_residueCard F; omega)
  have h (u : W F) : inertiaFixedAction F V u * inertiaFixedAction F V u⁻¹ = 1 := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change V.ρ u (V.ρ u⁻¹ x.val) = x.val
    rw [← Module.End.mul_apply,← map_mul,mul_inv_cancel,map_one]
    rfl
  have hu : IsUnit (inertiaFixedAction F V g) :=
    ⟨⟨_,inertiaFixedAction F V g⁻¹,h g,by simpa using h g⁻¹⟩,rfl⟩
  exact mul_ne_zero (mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl hq)) (Units.ne_zero _))
    (LinearMap.isUnit_det _ hu.neg).ne_zero

end Local

section Transform

variable {k : Type} [Field k] [Finite k] {p : ℕ} [Fact p.Prime] [CharP k p]
  (ψ : FiniteAddChar (ZMod p)) (hψ : ψ ≠ 1)

local notation "F" => k⸨X⸩

/-- The geometric first vanishing-cycle stalk with its Weil action. -/
abbrev FT (A : WeilObject F) := Laumon.cycles k ψ .zero A.val

namespace Classical

/-- Laumon (1987), Theorem 2.4.3(i)a. The exact sequence on the
geometric stalks is equivariant for the descent action. -/
axiom exact_stalk {k : Type} [Field k] [Finite k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (ψ : FiniteAddChar (ZMod p)) (hψ : ψ ≠ 1) (A B C : WeilObject k⸨X⸩) (h : Short A B C) :
    ∃ (i : FT ψ A →ₗ[ℂ] FT ψ B) (π : FT ψ B →ₗ[ℂ] FT ψ C),
      Function.Injective i ∧ Function.Exact i π ∧ Function.Surjective π ∧
      (∀ g, ((FT ψ B).ρ g).comp i = i.comp ((FT ψ A).ρ g)) ∧
      ∀ g, ((FT ψ C).ρ g).comp π = π.comp ((FT ψ B).ρ g)

/-- Laumon 2.4.3(i)b on the underlying geometric module. -/
axiom rank {k : Type} [Field k] [Finite k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (ψ : FiniteAddChar (ZMod p)) (hψ : ψ ≠ 1) (A : WeilObject k⸨X⸩) :
    Module.finrank ℂ (FT ψ A) = Module.finrank ℂ A.val + swan k⸨X⸩ A.val

/-- Projection formula for a constant line on vanishing cycles.
The unramified twist changes only the descent action. -/
axiom constant_twist {k : Type} [Field k] [Finite k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (ψ : FiniteAddChar (ZMod p)) (hψ : ψ ≠ 1) (A : WeilObject k⸨X⸩)
    (μ : W k⸨X⸩ →* ℂˣ) (hu : unramified k⸨X⸩ μ) :
    Nonempty (Laumon.cycles k ψ .zero (twist A.val μ) ≅ twist (FT ψ A) μ)

end Classical

def D (A : WeilObject F) : ℂˣ := determinantCharacter (FT ψ A) (atParameter k)

def Phi (A : WeilObject F) : ℂˣ :=
  (-1 : ℂˣ) ^ (Module.finrank ℂ A.val + swan F A.val) * D ψ A

def E (hψ : ψ ≠ 1) (A : WeilObject F) : ℂˣ :=
  Units.mk0 (numerical F A.val (dt k ψ hψ) (atParameter k)) (numerical_ne_zero _ _ _)

include hψ in
theorem det_exact (A B C : WeilObject F) (h : Short A B C) (g : W F) :
    determinantCharacter (FT ψ B) g =
      determinantCharacter (FT ψ A) g * determinantCharacter (FT ψ C) g := by
  obtain ⟨i,π,hi,he,hp,qi,qp⟩ := Classical.exact_stalk ψ hψ A B C h
  exact Units.ext (exact_det i π hi he hp _ _ _ (qi g) (qp g))

include hψ in
theorem D_exact (A B C : WeilObject F) (h : Short A B C) :
    D ψ B = D ψ A * D ψ C :=
  det_exact ψ hψ A B C h (atParameter k)

include hψ in
theorem Phi_det (A : WeilObject F) :
    (Phi ψ A : ℂ) = LinearMap.det (-(FT ψ A).ρ (atParameter k)) := by
  rw [Phi,Units.val_mul,Units.val_pow_eq_pow_val,← Classical.rank ψ hψ A,
    ← neg_one_smul ℂ ((FT ψ A).ρ (atParameter k)),LinearMap.det_smul]
  rfl

include hψ in
theorem Phi_exact (A B C : WeilObject F) (h : Short A B C) :
    Phi ψ B = Phi ψ A * Phi ψ C := by
  obtain ⟨i,π,hi,he,hp,qi,qp⟩ := Classical.exact_stalk ψ hψ A B C h
  apply Units.ext
  rw [Units.val_mul,Phi_det ψ hψ,Phi_det ψ hψ,Phi_det ψ hψ]
  apply exact_det i π hi he hp
  · rw [LinearMap.neg_comp,LinearMap.comp_neg,qi]
  · rw [LinearMap.neg_comp,LinearMap.comp_neg,qp]

theorem E_exact (A B C : WeilObject F) (h : Short A B C) :
    E ψ hψ B = E ψ hψ A * E ψ hψ C :=
  Units.ext (numerical_exact A B C h _ (dt_conductor k ψ hψ) (atParameter k))

theorem determinant_iso {G : Type} [Group G] {V U : FDRep ℂ G} (i : V ≅ U) :
    determinantCharacter V = determinantCharacter U := by
  apply MonoidHom.ext
  intro g
  apply Units.ext
  change LinearMap.det (V.ρ g) = LinearMap.det (U.ρ g)
  rw [FDRep.Iso.conj_ρ i]
  exact (LinearMap.det_conj _ (FDRep.isoToLinearEquiv i)).symm

include hψ in
theorem det_from_twist (A : WeilObject F) (μ : W F →* ℂˣ)
    (hu : unramified F μ) :
    determinantCharacter (fromTwist k ψ A.val μ) = determinantCharacter (FT ψ A) := by
  obtain ⟨i⟩ := Classical.constant_twist ψ hψ A μ hu
  have hd := (FDRep.isoToLinearEquiv i).finrank_eq
  rw [fromTwist,determinantCharacter_twist,determinant_iso i,hd,finrank_twist,
    determinantCharacter_twist]
  apply MonoidHom.ext
  intro g
  simp only [MonoidHom.mul_apply,MonoidHom.pow_apply,MonoidHom.inv_apply,inv_pow,
    mul_inv_cancel_right]

include hψ in
theorem D_simple (A : WeilObject F) (hi : Irreducible F A.val) :
    (D ψ A : ℂ) = fourierD k ψ A.val A.property hi := by
  have hu := (normalize_spec k A.val A.property hi).1
  exact congrArg (fun χ : W F →* ℂˣ => (χ (atParameter k) : ℂ))
    (det_from_twist ψ hψ A _ hu).symm

include hψ in
theorem Phi_simple (A : WeilObject F) (hi : Irreducible F A.val) :
    (Phi ψ A : ℂ) = phi k ψ A.val A.property hi := by
  rw [Phi,Units.val_mul,Units.val_pow_eq_pow_val,D_simple ψ hψ A hi]
  rfl

section Induced

variable (L : Type) [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [Algebra k⸨X⸩ L] [ValuativeExtension k⸨X⸩ L]
    [Module.Finite k⸨X⸩ L] [Algebra.IsSeparable k⸨X⸩ L] (χ : ContinuousQuasiChar L)

abbrev ind (k : Type) [Field k] [Finite k] (L : Type) [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra k⸨X⸩ L]
    [ValuativeExtension k⸨X⸩ L] [Module.Finite k⸨X⸩ L] [Algebra.IsSeparable k⸨X⸩ L]
    (χ : ContinuousQuasiChar L) : WeilObject k⸨X⸩ :=
  ⟨induced k⸨X⸩ L χ,smooth_induced k⸨X⸩ L χ⟩

include hψ in
theorem D_induced :
    (D ψ (ind k L χ) : ℂ) = inducedD k ψ L χ := by
  have hu := (finite_twist_induced F L χ).choose_spec.1
  exact congrArg (fun τ : W F →* ℂˣ => (τ (atParameter k) : ℂ))
    (det_from_twist ψ hψ (ind k L χ) _ hu).symm

include hψ in
theorem Phi_induced :
    (Phi ψ (ind k L χ) : ℂ) = inducedPhi k ψ L χ := by
  rw [Phi,Units.val_mul,Units.val_pow_eq_pow_val,D_induced ψ hψ L χ]
  change (-1:ℂ) ^ (Module.finrank ℂ (induced F L χ) + _) * _ = _
  rw [induced_finrank]
  rfl

end Induced

/-- Multiplicativity of Fourier invariants, including existence and
uniqueness on the group of virtual smooth Weil representations. -/
theorem multiplicativity :
    (∃! d : Multiplicative (Grothendieck F) →* ℂˣ,
      ∀ A, d (Multiplicative.ofAdd (virtualClass A)) = D ψ A) ∧
    (∃! φ : Multiplicative (Grothendieck F) →* ℂˣ,
      ∀ A, φ (Multiplicative.ofAdd (virtualClass A)) = Phi ψ A) ∧
    (∃! e : Multiplicative (Grothendieck F) →* ℂˣ,
      ∀ A, e (Multiplicative.ofAdd (virtualClass A)) = E ψ hψ A) :=
  ⟨existsUnique_virtualLift _ (D_exact ψ hψ),
    existsUnique_virtualLift _ (Phi_exact ψ hψ),
    existsUnique_virtualLift _ (E_exact ψ hψ)⟩

def quotient : Multiplicative (Grothendieck F) →* ℂˣ :=
  virtualLift (Phi ψ) (Phi_exact ψ hψ) / virtualLift (E ψ hψ) (E_exact ψ hψ)

theorem quotient_class (A : WeilObject F) :
    quotient ψ hψ (Multiplicative.ofAdd (virtualClass A)) = Phi ψ A / E ψ hψ A := by
  rw [quotient,MonoidHom.div_apply,virtualLift_class,virtualLift_class]

theorem quotient_diff (A B : WeilObject F) :
    quotient ψ hψ (Multiplicative.ofAdd (virtualClass A - virtualClass B)) = 1 ↔
      Phi ψ A / Phi ψ B = E ψ hψ A / E ψ hψ B := by
  rw [quotient,MonoidHom.div_apply,virtualLift_sub,virtualLift_sub,div_eq_one]

include hψ in
/-- The tame determinant conclusion extends to every smooth input,
including the local induced modules on a branched cover. -/
theorem det_tame (V : WeilObject F) (g : W F)
    (hg : recMap F g ∈ unitFiltration F 1) :
    determinantCharacter (FT ψ V) g = 1 := by
  refine simple_induction (fun A => determinantCharacter (FT ψ A) g = 1) ?_ ?_ ?_ V
  · intro A hs
    have h : Short A A A := by
      refine ⟨0,0,fun _ _ _ => Subsingleton.elim _ _,?_,?_,?_,?_⟩
      · intro x
        exact ⟨fun _ => ⟨0,Subsingleton.elim _ _⟩,fun _ => Subsingleton.elim _ _⟩
      · exact fun x => ⟨0,Subsingleton.elim _ _⟩
      · intro t; simp
      · intro t; simp
    have e := det_exact ψ hψ A A A h g
    exact mul_left_cancel (e.symm.trans (mul_one _).symm)
  · intro A hi
    have hu := (normalize_spec k A.val A.property hi).1
    rw [← det_from_twist ψ hψ A _ hu]
    exact transform_zero_det_tame k ψ hψ _ A.property hi g hg
  · intro A B C h hA hC
    rw [det_exact ψ hψ A B C h g,hA,hC,one_mul]

include hψ in
theorem restore (A : WeilObject F) (μ : W F →* ℂˣ) (hu : unramified F μ)
    (hs : smooth F (twist A.val μ)) (hf : Set.Finite (Set.range (twist A.val μ).ρ))
    (he : Phi ψ (⟨twist A.val μ,hs⟩ : WeilObject F) =
      E ψ hψ (⟨twist A.val μ,hs⟩ : WeilObject F)) :
    Phi ψ A = E ψ hψ A := by
  let B : WeilObject F := ⟨twist A.val μ,hs⟩
  have hr := total_rank k ψ hψ A.val A.property μ hu hf
  have hB : Module.finrank ℂ B.val + swan F B.val = Module.finrank ℂ A.val + swan F A.val :=
    (Classical.rank ψ hψ B).symm.trans hr.1
  have hm : D ψ B = D ψ A * μ (atParameter k) ^ (Module.finrank ℂ A.val + swan F A.val) := by
    obtain ⟨i⟩ := Classical.constant_twist ψ hψ A μ hu
    change determinantCharacter (Laumon.cycles k ψ .zero (twist A.val μ)) _ = _
    rw [determinant_iso i,determinantCharacter_twist,MonoidHom.mul_apply,
      MonoidHom.pow_apply,Classical.rank ψ hψ A]
    rfl
  have hv : (Phi ψ B : ℂ) = numerical F (twist A.val μ) (dt k ψ hψ) (atParameter k) :=
    congrArg Units.val he
  rw [Phi,hB,hm,← mul_assoc,numerical_unramified k ψ hψ A.val A.property μ hu
      (atParameter k) (atParameter_rec k),← hr.2,hr.1,Units.val_mul,
    Units.val_pow_eq_pow_val,mul_comm _ ((_ : ℂ) ^ _)] at hv
  exact Units.ext (mul_left_cancel₀ (pow_ne_zero _ (μ (atParameter k)).ne_zero) hv)

end Transform
end Invariants
end
end GL3LLC.Fourier
