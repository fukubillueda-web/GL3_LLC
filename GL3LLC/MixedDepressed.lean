import GL3LLC.DepressedBounds
import GL3LLC.DepressedConductor

/-!
# Trace-zero adapted parameters in the boundary range

Change the parameter by the companion endomorphism in the same
Iwahori order. At the even endpoint the retained second coefficient
preserves the trace character on the middle layer.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.CubicParameter

open GodementJacquet AutomorphicCubic CubicResidueData Section17IwahoriPowers
open CompactLineCriterion Section17Supercuspidal

variable {F V : Type} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [AddCommGroup V] [Module ℂ V]
  {m : ℕ} (A : CubicParameter F m)
  (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1)
  (hchar : residueCharacteristic F = 3) (hp : ¬ 3 ∣ m)
  (w : ℕ) (hdiff : A.HasDifferent w) (hb : m ≤ 2*w)
  (e : ℤ) (he : ord F (3:F) = (e:WithTop ℤ))
  (ϖ : ringOfIntegers F) (hϖ : (ValuativeRel.valuation F).IsUniformizer (ϖ:F))
  (ha : A.IsAdapted ψ)

def Depressed (N s : F) : Prop :=
  A.β^3 + algebraMap F A.E s * A.β = algebraMap F A.E N

omit [CharZero F] in
theorem depressed_of_matrix (g : Group3 F) (B : Mat F) (heq : A.embedAt g A.β = B)
    (N s : F) (hB : B^3 + algebraMap F (Mat F) s * B = algebraMap F (Mat F) N) :
    A.Depressed N s := by
  apply (A.embedAt g).injective
  change (A.embedAt g) _ = (A.embedAt g) _
  rw [map_add, map_pow, map_mul, AlgHom.commutes, AlgHom.commutes, heq, hB]

include hψ hchar hp hdiff hb he hϖ ha in
theorem trace_zero_parameter :
    ∃ (D : CubicParameter F m) (g : Group3 F) (s : F),
      A.SameAt D g ∧ D.IsAdapted ψ ∧ D.Depressed A.N s ∧
      InIwahoriPower F (adaptedDepth m) (D.embedAt g D.β - A.matrix) ∧
      ((s = 0 ∧ m < 2*w) ∨ (m = 2*w ∧ ord F s = ((-(w:ℤ):ℤ):WithTop ℤ) ∧
        ∃ z : ResidueField F, z ≠ 0 ∧ s = liftSecond w ϖ z)) := by
  obtain ⟨s, hs, hcases⟩ := A.choose_second hp w hdiff hchar e he ϖ hϖ hb
  obtain ⟨B, hclose, hB⟩ := A.depressed_companion hp A.second A.tr (A.cubic_relation hp)
    s (adaptedDepth m) (A.trace_bound hp w hdiff hchar hb) hs
  obtain ⟨D, g, hAD, had, heq⟩ := A.adapted_perturb ψ hψ hchar hp ha w hdiff B hclose
  exact ⟨D, g, s, hAD, had, D.depressed_of_matrix g B heq A.N s hB, by rwa [heq], hcases⟩


omit [CharZero F] in
theorem bundle_conductor (ξ : ContinuousQuasiChar F) (r : ℕ)
    (h : QuasiCharTrivialOnUnitFiltration F ξ r) :
    ∃ ν : LocalQuasiCharData F, ν.character = ξ ∧ ν.conductor ≤ r := by
  classical
  have h' : ∃ i, QuasiCharTrivialOnUnitFiltration F ξ i := ⟨r,h⟩
  exact ⟨⟨ξ, Nat.find h', Nat.find_spec h', fun _ => Nat.find_min' h'⟩, rfl, Nat.find_min' h' h⟩

include hψ hchar hp hdiff hb he hϖ ha in
set_option maxHeartbeats 1300000 in
/-- Proposition mixed-depressed, with the new adapted model still realizing ρ.
In the second branch the middle coefficient retains its Teichmüller representative. -/
theorem mixed_depressed (ρ : Representation ℂ (Group3 F) V) (hρ : IsSupercuspidal ρ)
    (ho : Occurs ρ A.H A.θ) :
    ord F A.N = ((-(m:ℤ)):WithTop ℤ) ∧ (m:ℤ) < 6*e ∧
      ∃ (D : CubicParameter F m) (g : Group3 F) (s : F) (ν : LocalQuasiCharData D.E),
        A.SameAt D g ∧ D.IsAdapted ψ ∧ Occurs ρ D.H D.θ ∧ D.Model ψ ρ ν.character ∧
        D.Depressed A.N s ∧ Algebra.trace F D.E D.β = 0 ∧
        (∀ c : F, Algebra.norm F (D.β + algebraMap F D.E c) = A.N + s*c + c^3) ∧
        InIwahoriPower F (adaptedDepth m) (D.embedAt g D.β - A.matrix) ∧
        ((s = 0 ∧ m < 2*w ∧ (∃ u : ℕ, D.HasDifferent u ∧ (u:ℤ) = 3*e) ∧
            ν.conductor - 1 ≤ (m-1)/2) ∨
          (m = 2*w ∧ ord F s = ((-(w:ℤ)):WithTop ℤ) ∧
            (∃ z : ResidueField F, z ≠ 0 ∧ s = liftSecond w ϖ z) ∧
            D.HasDifferent w ∧ ν.conductor - 1 = w)) := by
  have hm : 0 < m := Nat.pos_of_ne_zero fun h => hp (h.symm ▸ dvd_zero _)
  have hsmall := A.small_level hp w hdiff hchar e he hb
  obtain ⟨D, g, s, hAD, had, heq, hclose, hs⟩ :=
    A.trace_zero_parameter ψ hψ hchar hp w hdiff hb e he ϖ hϖ ha
  have hoD := A.occurs_of_same D ρ ⟨g,hAD⟩ ho
  obtain ⟨ξ, hξ, _⟩ := unique_field_character F D.E D.degree D.res D.pi D.uniformizer
    m hm hp ψ hψ hchar D.β D.order D.θ had ρ hρ hoD
  have hDiff := D.depressed_different hp hchar e he A.N s heq hsmall
  have htr := D.depressed_trace hp A.N s heq
  have hnorm := D.depressed_norm hp A.N s heq
  refine ⟨A.norm_order, hsmall, D, g, s, ?_⟩
  rcases hs with ⟨hs,hlt⟩ | ⟨hEq,hord,hz⟩
  · obtain ⟨u, hu, hu'⟩ := hDiff.1 hs
    have hmu : m < 2*u := by omega
    have htriv := (D.depressed_conductor ψ hψ hm had u hu ξ hξ.1).1 hmu
    obtain ⟨ν, hν, _⟩ := bundle_conductor ξ _ htriv
    have hsw := ((D.depressed_swan ψ hψ hm had u hu ξ hξ.1 ν hν).1 hmu).2
    exact ⟨ν,hAD,had,hoD,by rw [hν]; exact hξ,heq,htr,hnorm,hclose,
      Or.inl ⟨hs,hlt,⟨u,hu,hu'⟩,hsw⟩⟩
  · have hd := hDiff.2 w hEq hord
    have hcond := (D.depressed_conductor ψ hψ hm had w hd ξ hξ.1).2 hEq
    exact ⟨⟨ξ,w+1,hcond⟩,hAD,had,hoD,hξ,heq,htr,hnorm,hclose,
      Or.inr ⟨hEq,hord,hz,hd,rfl⟩⟩

end GL3LLC.CubicParameter
