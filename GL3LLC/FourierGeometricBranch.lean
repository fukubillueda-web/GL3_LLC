import GL3LLC.FourierGeometricDisk
import GL3LLC.FourierGeometricEvaluation
import GL3LLC.FourierTargetChart

/-!
# Geometric points of the common branch

Evaluate the completed chart on the closed disk in the original
source coordinate. The two distinguished sections are determined
by the source and target functions and their reductions alone.
Both are functorial under the absolute Galois action.
-/

open LanglandsFirstMainLemma
open scoped LaurentSeries GL3LLC.CloseFields GL3LLC.Fourier
namespace GL3LLC.Fourier.Quartic
open WittPolar LaurentEmbedding TamePower HahnSeries
noncomputable section


open Component

variable {k : Type} [Field k] [Finite k] [CharP k 3] {m a : ℕ}

abbrev Ω (k : Type) [Field k] := AlgebraicClosure k⸨X⸩

namespace Profile

variable (P : Profile k m) (a : ℕ) (c : kˣ)

def basePhase (y : Ω k) : Ω k :=
  Curve.lower m (scalar _ (P.A:k)) (scalar _ P.d) (scalar _ (c:k)) (target k _ ^ a) y

def liftPhase (y ρ : Ω k) : Ω k :=
  Curve.upper m (scalar _ (P.A:k)) (scalar _ P.d) y ρ

def sourceTime (y : Ω k) : Ω k :=
  Curve.time m (scalar _ (P.A:k)) (scalar _ P.d) (scalar _ (c:k)) y

def Graph (y ρ z : Ω k) : Prop :=
  P.sourceTime c y = target k _ ^ a * ρ ^ a ∧ Positive k⸨X⸩ (ρ-1) ∧
  P.basePhase a c y = P.liftPhase y ρ + Curve.coboundary z ∧ Positive k⸨X⸩ z

variable {P a c} {y ρ z ρ' z' : Ω k}

theorem Graph.unique (h : P.Graph a c y ρ z) (h' : P.Graph a c y ρ' z')
    (ha : a ≡ 1 [MOD 3]) : ρ = ρ' ∧ z = z' := by
  have ht : target k (Ω k) ^ a ≠ 0 :=
    pow_ne_zero _ ((map_ne_zero _).mpr (parameterUnit k).ne_zero)
  have he := mul_left_cancel₀ ht (h.1.symm.trans h'.1)
  have hp : ρ = ρ' := by
    apply rho_injective k⸨X⸩ ((a-1)/3) h.2.1 h'.2.1
    rwa [show 3*((a-1)/3)+1 = a by unfold Nat.ModEq at ha; omega]
  subst ρ'
  exact ⟨rfl,as_injective k⸨X⸩ h.2.2.2 h'.2.2.2
    (add_left_cancel (h.2.2.1.symm.trans h'.2.2.1))⟩

omit [Finite k] [CharP k 3] in
theorem Graph.conjugate (h : P.Graph a c y ρ z) (g : Ω k ≃ₐ[k⸨X⸩] Ω k) :
    P.Graph a c (g y) (g ρ) (g z) := by
  refine ⟨?_,?_,?_,positive_conj _ g h.2.2.2⟩
  · simpa only [sourceTime,Curve.time,Curve.monomial,Curve.critical,scalar,target,
      map_mul,map_pow,map_div₀,map_add,map_neg,AlgEquiv.commutes] using congrArg g h.1
  · simpa only [map_sub,map_one] using positive_conj _ g h.2.1
  simpa only [basePhase,liftPhase,Curve.lower,Curve.upper,Curve.monomial,Curve.critical,
    Curve.polar,Curve.coboundary,scalar,target,map_mul,map_pow,map_div₀,map_add,map_sub,
    map_neg,AlgEquiv.commutes] using congrArg g h.2.2.1

/-- The graph is distinguished by two reductions to the residue field. -/
def sectionPair (P : Profile k m) (a : ℕ) (c : kˣ) (y : Ω k) : Ω k × Ω k := by
  classical
  exact if h : ∃ b : Ω k × Ω k, P.Graph a c y b.1 b.2 then h.choose else (1,0)

theorem Graph.pair (h : P.Graph a c y ρ z) (ha : a ≡ 1 [MOD 3]) :
    P.sectionPair a c y = (ρ,z) := by
  have hh : ∃ b : Ω k × Ω k, P.Graph a c y b.1 b.2 := ⟨(ρ,z),h⟩
  rw [sectionPair,dif_pos hh]
  exact Prod.ext (hh.choose_spec.unique h ha).1 (hh.choose_spec.unique h ha).2

end Profile

variable {P : Profile k m} {c : kˣ}

section Evaluation

variable {L : Type} [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra k⸨X⸩ L] [ValuativeExtension k⸨X⸩ L]
  [Module.Finite k⸨X⸩ L] {u : L} {D : ChartData L}
  (i : L →ₐ[k⸨X⸩] Ω k)

def sourceDisk (i : L →ₐ[k⸨X⸩] Ω k) (u : L) (D : ChartData L) : Set (Ω k) :=
  disk k⸨X⸩ (i (u*(1+D.x))) (i (u*D.s))

omit [Finite k] [CharP k 3] [ValuativeExtension k⸨X⸩ L] [Module.Finite k⸨X⸩ L] in
theorem OnSource.radius (h : OnSource P a c L u D) : i (u*D.s) ≠ 0 :=
  (map_ne_zero i).mpr (mul_ne_zero h.2.1 h.2.2.2.2.1)

omit [Finite k] [ValuativeExtension k⸨X⸩ L] [Module.Finite k⸨X⸩ L] in
theorem OnSource.on_chart (h : OnSource P a c L u D) (e : Chart L →+* Ω k)
    (he : ∀ b : ringOfIntegers L, e (chartC L b) = i b)
    (hs : ∀ r ∈ small L, Positive k⸨X⸩ (e r)) :
    let y := i u * (1 + (i D.x + i D.s * e (chartX L)))
    P.Graph a c y (e D.ρ) (e D.z) := by
  obtain ⟨_,_,_,_,_,_,_,hr,hz,_,_,hh⟩ := h
  obtain ⟨_,_,ht,h₁,h₂⟩ := hh (Ω k) i.toRingHom e he
  have eq (x : k⸨X⸩) : i.toRingHom (algebraMap k⸨X⸩ L x) = algebraMap k⸨X⸩ (Ω k) x := i.commutes x
  have eq' (x : L) : i.toRingHom x = i x := rfl
  simp only [scalar,target,map_pow,eq,eq',AlgHom.commutes] at ht h₁ h₂
  refine ⟨ht,?_,?_,hs _ hz⟩
  · simpa only [map_sub,map_one] using hs _ hr
  unfold Profile.basePhase Profile.liftPhase scalar target
  rw [h₁,h₂,Curve.coboundary,Curve.coboundary,Curve.coboundary,sub_pow_char]
  ring

theorem OnSource.graph (h : OnSource P a c L u D) {y : Ω k} (hy : y ∈ sourceDisk i u D) :
    ∃ ρ z, P.Graph a c y ρ z := by
  let t := (y - i (u*(1+D.x))) / i (u*D.s)
  obtain ⟨e,he,ht,hs⟩ := chart_evaluation k⸨X⸩ L i t hy
  have hg := h.on_chart i e he hs
  dsimp only at hg
  have hcoord : i u * (1 + (i D.x + i D.s * e (chartX L))) = y := by
    rw [ht]
    have hp : t * i (u*D.s) = y - i (u*(1+D.x)) := div_mul_cancel₀ _ (h.radius i)
    rw [map_mul,map_mul,map_add,map_one] at hp
    linear_combination hp
  rw [hcoord] at hg
  exact ⟨_,_,hg⟩

theorem OnSource.section_equivariant (h : OnSource P a c L u D) (ha : a ≡ 1 [MOD 3])
    (g : Ω k ≃ₐ[k⸨X⸩] Ω k) {y : Ω k} (hy : y ∈ sourceDisk i u D) :
    P.sectionPair a c (g y) = Prod.map g g (P.sectionPair a c y) := by
  obtain ⟨ρ,z,hg⟩ := h.graph i hy
  rw [(hg.conjugate g).pair ha,hg.pair ha]
  rfl

end Evaluation

end
end GL3LLC.Fourier.Quartic
