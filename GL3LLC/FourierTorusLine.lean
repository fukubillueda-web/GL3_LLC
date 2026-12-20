import GL3LLC.FourierGerms

/-!
# Tensoring the relative torus family with a line

Keep the constant Frobenius scalar separate, use the compositum
as a field of definition, and compute both local restrictions on
the original Weil groups.
-/

open LanglandsFirstMainLemma
open scoped LaurentSeries Polynomial GL3LLC.CloseFields GL3LLC.Fourier
namespace GL3LLC.Fourier.Geometry
open AffineEtale LocalWeil MonomialInduction CubicInductionConstant WittPolar
noncomputable section

variable {k K : Type} [Field k] [Field K] [Finite K] {ι : ℂ ≃+* PadicAlgCl 2}

open LaurentConstants
open scoped Pointwise

structure Line (k : Type) [Field k] where
  α : ℂˣ
  χ : Loop (genericPoint (Torus k)) →* ℂˣ
  lc : IsLocallyConstant χ
  finite : Set.Finite (Set.range χ)

namespace Line

def value (L : Line k) (o : Source) (y : k[X] →+* K) (g : W K⸨X⸩) : ℂˣ :=
  (L.α ^ constDegree (y.comp Polynomial.C)) ^ unitOrder K⸨X⸩ (recMap K⸨X⸩ g) *
    L.χ (atGerm o y g)

def constant (a : ℂˣ) : Line k where
  α := a
  χ := 1
  lc := IsLocallyConstant.of_constant _ fun _ _ => rfl
  finite := Set.finite_singleton 1 |>.subset fun _ ⟨_,h⟩ => h.symm

def mul (L M : Line k) : Line k where
  α := L.α * M.α
  χ := L.χ * M.χ
  lc := L.lc.mul M.lc
  finite := (L.finite.mul M.finite).subset fun _ ⟨g,h⟩ =>
    ⟨_, Set.mem_range_self g, _, Set.mem_range_self g, h⟩

theorem mul_value (L M : Line k) (o : Source) (y : k[X] →+* K) (g : W K⸨X⸩) :
    (L.mul M).value o y g = L.value o y g * M.value o y g := by
  simp only [value,mul,mul_pow,mul_zpow,MonoidHom.mul_apply]
  ac_rfl

def realizes (L : Line k) (o : Source) (f : Fourier.Family k) : Prop :=
  ∀ (K : Type) [Field K] [Finite K] [CharP K 3] (y : k[X] →+* K) (g : W K⸨X⸩),
    L.value o y g = f K y (recMap K⸨X⸩ g)

end Line

def Sheaf.tensor (H : Sheaf ι k) (L : Line k) : Sheaf ι k where
  n := H.n
  α := H.α * L.α
  ρ :=
    { toFun := fun g => (L.χ g : ℂ) • H.ρ g
      map_one' := by simp
      map_mul' := by
        intro g h
        rw [map_mul,map_mul,Units.val_mul,smul_mul_assoc,mul_smul_comm,smul_smul] }
  continuous := by
    intro i j
    simp only [MonoidHom.coe_mk,OneHom.coe_mk,Matrix.smul_apply,smul_eq_mul,map_mul]
    exact (L.lc.comp (fun a => ι (a:ℂ))).continuous.mul (H.continuous i j)
  rational := by
    obtain ⟨E,hE,h⟩ := H.rational
    let s := (fun a : ℂˣ => ι (a:ℂ)) '' Set.range L.χ
    let M := IntermediateField.adjoin ℚ_[2] s
    haveI : Finite s := L.finite.image _
    haveI : FiniteDimensional ℚ_[2] M := IntermediateField.finiteDimensional_adjoin
      fun a _ => (Algebra.IsAlgebraic.isAlgebraic a).isIntegral
    refine ⟨E ⊔ M, IntermediateField.finiteDimensional_sup E M, ?_⟩
    intro g i j
    simp only [MonoidHom.coe_mk,OneHom.coe_mk,Matrix.smul_apply,smul_eq_mul,map_mul]
    apply mul_mem
    · apply (le_sup_right : M ≤ E ⊔ M)
      exact IntermediateField.subset_adjoin _ s ⟨_,Set.mem_range_self g,rfl⟩
    · exact (le_sup_left : E ≤ E ⊔ M) (h g i j)

theorem Germ.tr_tensor (L : Germ K) (χ : ContinuousQuasiChar K⸨X⸩) (g : W K⸨X⸩) :
    tr (L.map (Piece.tensor χ)) g = (χ (recMap K⸨X⸩ g) : ℂ) * tr L g := by
  induction L with
  | nil => simp [tr]
  | cons v L ih =>
    have hv : Piece.tr g (Piece.tensor χ v) =
        (χ (recMap K⸨X⸩ g) : ℂ) * Piece.tr g v := by
      change LinearMap.trace ℂ v.V ((χ (recMap K⸨X⸩ g) : ℂ) • v.V.ρ g) = _
      rw [map_smul]
      rfl
    simp only [tr,List.map_cons,List.sum_cons,mul_add,hv] at ih ⊢
    rw [ih]

def twistFamily (A : Family k) (f : Fourier.Family k) : Family k :=
  fun K _ _ _ y => (A K y).map (Piece.tensor (f K y))

theorem Sheaf.expand_tensor (H : Sheaf ι k) (L : Line k) {o : Source} {A : Family k}
    {f : Fourier.Family k} (h : H.expand o A) (hl : L.realizes o f) :
    (H.tensor L).expand o (twistFamily A f) := by
  intro K _ _ _ y g
  rw [twistFamily,Germ.tr_tensor,h K y g,← hl K y g]
  have he (u) : Matrix.trace ((H.tensor L).ρ u) = (L.χ u : ℂ) * Matrix.trace (H.ρ u) :=
    Matrix.trace_smul (L.χ u : ℂ) (H.ρ u)
  rw [he]
  simp only [Line.value,tensor,mul_pow,mul_zpow,Units.val_mul]
  ac_rfl

end
end GL3LLC.Fourier.Geometry
