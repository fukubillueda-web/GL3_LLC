import GL3LLC.FourierDiskFrame

/-!
# The finite étale summand and its Artin–Schreier coordinate

At each point of the generic chart the normalized Fourier sheaf is
a summand of a finite direct image. Exhibit the idempotent projecting
onto the chosen root and the inverse AS translations on that summand.
-/

open LanglandsFirstMainLemma
open scoped LaurentSeries GL3LLC.CloseFields GL3LLC.Fourier Polynomial
namespace GL3LLC.Fourier.Component
open WittPolar LaurentEmbedding TamePower Quartic CategoryTheory
noncomputable section

variable {k : Type} [Field k] [Finite k] [CharP k 3]
  {L : Type} [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra k⸨X⸩ L]
  [ValuativeExtension k⸨X⸩ L] [Module.Finite k⸨X⸩ L]

variable (S : Cover k) (τ : ContinuousQuasiChar k⸨X⸩)
  (D : Frame L) (i : L →ₐ[k⸨X⸩] Ω k) (A : Sheet L)

section Fibers

variable {E : Type} [Field E] [CharP E 3]

/-- The idempotent of the distinguished factor of Xⁿ - vⁿ. -/
def projector (n : ℕ) (v w : E) : E := (∑ j ∈ Finset.range n, (w / v)^j) / (n:E)

theorem projector_self (n : ℕ) (hp : ¬ 3 ∣ n) {v : E} (hv : v ≠ 0) :
    projector n v v = 1 := by
  have hn := (CharP.cast_eq_zero_iff E 3 n).not.mpr hp
  simp [projector,div_self hv,div_self hn]

omit [CharP E 3] in
theorem projector_other (n : ℕ) {v w : E} (hv : v ≠ 0)
    (hw : w ^ n = v ^ n) (hne : w ≠ v) : projector n v w = 0 := by
  have hn : w / v - 1 ≠ 0 := sub_ne_zero.mpr (fun h => hne ((div_eq_one_iff_eq hv).mp h))
  have he : (∑ j ∈ Finset.range n, (w / v)^j) * (w / v - 1) = 0 := by
    rw [geom_sum_mul,div_pow,hw,div_self (pow_ne_zero _ hv),sub_self]
  rw [projector,(mul_eq_zero.mp he).resolve_right hn,zero_div]

theorem as_translation (f b Y Q : E) (h : f = Q + Curve.coboundary b) :
    (Curve.coboundary Y = f ↔ Curve.coboundary (Y-b) = Q) ∧
    (Curve.coboundary Y = Q ↔ Curve.coboundary (Y+b) = f) := by
  simp only [h,Curve.coboundary,add_pow_char,sub_pow_char]
  constructor <;> constructor <;> intro e <;> linear_combination e

end Fibers

/-- Étaleness, projector and AS change on every geometric fiber.
The condition includes the actual section equation, over the whole
generic chart. -/
def Frame.Summand (D : Frame L) (S : Cover k) (A : Sheet L) : Prop :=
  D.fits S A ∧
  ∀ (E : Type) [Field E] [CharP E 3] (j : L →+* E) (e : Chart L →+* E),
    (∀ b : ringOfIntegers L, e (chartC L b) = j b) →
    let v := j A.d * e A.root
    let y := e (coordinate L D.b D.r)
    let ι := j.comp ((algebraMap k⸨X⸩ L).comp HahnSeries.C)
    let f := S.phase ι (j (target k L)) y v
    let b := j A.l * e (chartX L) + e A.w
    let Q := j D.κ + e D.Q
    (S.n : E) * v ^ (S.n - 1) ≠ 0 ∧ projector S.n v v = 1 ∧
    (∀ w, w ^ S.n = S.T.value ι y → w ≠ v → projector S.n v w = 0) ∧
    ∀ Y, (Curve.coboundary Y = f ↔ Curve.coboundary (Y-b) = Q) ∧
      (Curve.coboundary Y = Q ↔ Curve.coboundary (Y+b) = f)

omit [Finite k] [CharP k 3] [ValuativeExtension k⸨X⸩ L] [Module.Finite k⸨X⸩ L] in
theorem Frame.summand (h : S.defined) (hf : D.fits S A) : D.Summand S A := by
  refine ⟨hf,?_⟩
  intro E _ _ j e he
  obtain ⟨⟨_,_,_,_,hv,ht,_⟩,hq⟩ := hf.2.2 E j e he
  exact ⟨mul_ne_zero ((CharP.cast_eq_zero_iff E 3 _).not.mpr h.2.1) (pow_ne_zero _ hv),
    projector_self _ h.2.1 hv,fun w hw => projector_other _ hv (hw.trans ht.symm),
    fun Y => as_translation _ _ Y _ hq⟩

end
end GL3LLC.Fourier.Component
