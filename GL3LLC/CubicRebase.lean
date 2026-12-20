import GL3LLC.DeepNormalForm
import GL3LLC.CubicEmbeddingConjugacy
import GL3LLC.Section17StratumConjugation

/-!
# Changing the chain uniformizer

Use a new reverse power basis for the same field. The simple character,
the depth condition and the matrix of the parameter all transform by
one element of the Iwahori group. The derivative order is independent
of the uniformizer by the trace conductor formula.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.CubicParameter

open AutomorphicCubic GodementJacquet CubicIwahoriBasis Section17IwahoriPowers
open IwahoriUnits Section17StratumConjugation

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {m : ℕ} (A : CubicParameter F m)
  (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1) (hchar : residueCharacteristic F = 3)
  (q : ringOfIntegers A.E) (hq : (ValuativeRel.valuation A.E).IsUniformizer (q : A.E))

noncomputable abbrev embed := emb F A.E A.degree A.res A.pi A.uniformizer

theorem layer (r : ℤ) (x : A.E) :
    InIwahoriPower F r (A.embed x) ↔ x ∈ lattice A.E r :=
  emb_mem_iff F A.E A.degree A.res A.pi A.uniformizer r x

include hψ hchar hq in
theorem different_at [Algebra.IsSeparable F A.E] (w : ℕ) (hdiff : A.HasDifferent w) :
    ord A.E (Polynomial.aeval (q : A.E) (Polynomial.derivative
      (minpoly F (q : A.E)))) = (((w : ℤ) + 2) : WithTop ℤ) := by
  obtain ⟨v, _, hv⟩ := CubicWildDifferent.exists_w F A.E A.degree A.res hchar q hq
  have h := CubicTraceImage.traceAddCharData_conductor F A.E A.degree A.res v q hq hv ψ hψ
  rw [CubicTraceImage.traceAddCharData_conductor F A.E A.degree A.res w A.pi A.uniformizer
    hdiff ψ hψ] at h
  rwa [show w = v by omega]

theorem conj_layers (g : Group3 F) (hg : InIwahoriPower F 0 g.val)
    (hi : InIwahoriPower F 0 (g⁻¹).val) (r : ℤ) (X : Mat F) :
    InIwahoriPower F r X ↔ InIwahoriPower F r (g.val * X * (g⁻¹).val) := by
  constructor
  · intro h
    simpa only [zero_add, add_zero] using
      IwahoriTraceDual.mul_mem F (IwahoriTraceDual.mul_mem F hg h) hi
  · intro h
    have heq : (g⁻¹).val * (g.val * X * (g⁻¹).val) * g.val = X := by simp [mul_assoc]
    simpa only [zero_add, add_zero, heq] using
      IwahoriTraceDual.mul_mem F (IwahoriTraceDual.mul_mem F hi h) hg

theorem conj_U (g : Group3 F)
    (hl : ∀ (r : ℤ) (X : Mat F), InIwahoriPower F r X ↔
      InIwahoriPower F r (g.val * X * (g⁻¹).val))
    (r : ℤ) (hr : 0 < r) (k : Group3 F) :
    k ∈ U F r hr ↔ g*k*g⁻¹ ∈ U F r hr := by
  rw [mem_U, mem_U, hl r (k.val - 1)]
  simp [Units.val_mul, mul_sub, sub_mul, mul_assoc]

noncomputable abbrev newH := simpleGroup F A.E A.degree A.res q hq m
noncomputable abbrev newEmb := emb F A.E A.degree A.res q hq

theorem basis_change :
    ∃ g : Group3 F,
      (∀ (r : ℤ) (X : Mat F), InIwahoriPower F r X ↔
        InIwahoriPower F r (g.val * X * (g⁻¹).val)) ∧
      (∀ x, g.val * A.newEmb q hq x * (g⁻¹).val = A.embed x) ∧
      ∀ k, k ∈ A.newH q hq ↔ g*k*g⁻¹ ∈ A.H := by
  obtain ⟨g, hg, hi, hc⟩ := CubicEmbeddingConjugacy.exists_conjugator F A.E A.degree A.res
    q hq A.embed (fun x hx => (one_iff_iwahoriRadical F _).mp ((A.layer 1 x).mpr hx))
  have hl := conj_layers g hg hi
  refine ⟨g, hl, hc, ?_⟩
  have he (t : A.Eˣ) : g * embUnit F A.E A.degree A.res q hq t * g⁻¹ = A.unitEmb t :=
    Units.ext (hc (t : A.E))
  intro k
  rw [mem_simple_iff, mem_simple_iff]
  constructor
  · rintro ⟨t, u, ht, hu, rfl⟩
    refine ⟨t, g*u*g⁻¹, ht, (conj_U g hl _ _ u).mp hu, ?_⟩
    rw [← show g * embUnit F A.E A.degree A.res q hq t * g⁻¹ =
      embUnit F A.E A.degree A.res A.pi A.uniformizer t from he t]
    group
  · rintro ⟨t, u, ht, hu, h⟩
    refine ⟨t, g⁻¹*u*g, ht, (conj_U g hl _ _ _).mpr (by simpa [mul_assoc] using hu), ?_⟩
    rw [← show g * embUnit F A.E A.degree A.res q hq t * g⁻¹ =
      embUnit F A.E A.degree A.res A.pi A.uniformizer t from he t] at h
    apply (MulAut.conj g).injective
    simp only [MulAut.conj_apply, h, mul_assoc, mul_inv_cancel, mul_one]

/-- The newly presented parameter. Its field and element are unchanged. -/
noncomputable def rebase (g : Group3 F)
    (hs : ∀ k, k ∈ A.newH q hq ↔ g*k*g⁻¹ ∈ A.H) : CubicParameter F m where
  E := A.E
  degree := A.degree
  res := A.res
  pi := q
  uniformizer := hq
  β := A.β
  order := A.order
  θ := A.θ.comp
    { toFun := fun k => ⟨g*k.val*g⁻¹, (hs k.val).mp k.property⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun k l => Subtype.ext (by simp [mul_assoc]) }

theorem rebase_spec (ha : A.IsSimple ψ) (g : Group3 F)
    (hl : ∀ (r : ℤ) (X : Mat F), InIwahoriPower F r X ↔
      InIwahoriPower F r (g.val * X * (g⁻¹).val))
    (hc : ∀ x, g.val * A.newEmb q hq x * (g⁻¹).val = A.embed x)
    (hs : ∀ k, k ∈ A.newH q hq ↔ g*k*g⁻¹ ∈ A.H) :
    A.SameAt (A.rebase q hq g hs) g ∧ (A.rebase q hq g hs).IsSimple ψ := by
  refine ⟨⟨hl, hs, fun _ _ _ => rfl⟩, ?_⟩
  intro k hk
  have hu := (conj_U g hl _ _ k).mp hk
  have h := ha _ hu
  rw [trace_parameter_conjugation F g k] at h
  have he : (g⁻¹).val * A.embed A.β * g.val = A.newEmb q hq A.β := by
    rw [← hc]
    simp [mul_assoc]
  unfold embed at he
  rw [he] at h
  exact h

end GL3LLC.CubicParameter
