import Mathlib.LinearAlgebra.Trace

/-!
# Trace of finite-rank operators

A rank-one presentation of an endomorphism defines its trace by
contraction. Independence of this presentation follows by restricting
to a common finite-dimensional subspace. The resulting cyclic identities
apply to compressed commutators on infinite-dimensional spaces.
-/

namespace GL3LLC.TateTrace

variable {k V W : Type} [Field k] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W]

/-- An endomorphism given by a sum of rank-one maps, with trace the
sum of their contractions. No dimension hypothesis on V is needed. -/
inductive HasTrace : (V →ₗ[k] V) → k → Prop where
  | rankOne (φ : V →ₗ[k] k) (v : V) : HasTrace (φ.smulRight v) (φ v)
  | add {f g : V →ₗ[k] V} {a b : k} (hf : HasTrace f a) (hg : HasTrace g b) :
      HasTrace (f+g) (a+b)

namespace HasTrace

variable {f g : V →ₗ[k] V} {a b : k}

/-- Once a finite-dimensional subspace contains all vectors in a
rank-one presentation, its restriction computes the sum of contractions. -/
private theorem restriction (h : HasTrace f a) :
    ∃ U : Submodule k V, FiniteDimensional k U ∧
      ∀ (S : Submodule k V), U ≤ S → ∀ [FiniteDimensional k S],
        ∃ t : S →ₗ[k] S, (∀ v : S, (t v : V) = f v) ∧ LinearMap.trace k S t = a := by
  induction h with
  | rankOne φ v =>
    refine ⟨Submodule.span k {v}, FiniteDimensional.span_singleton k v, ?_⟩
    intro S hs _
    let w : S := ⟨v, hs (Submodule.subset_span (Set.mem_singleton v))⟩
    exact ⟨(φ.comp S.subtype).smulRight w, fun _ => rfl, LinearMap.trace_smulRight _ _⟩
  | add _ _ ih₁ ih₂ =>
    obtain ⟨U,hU,hu⟩ := ih₁
    obtain ⟨T,hT,ht⟩ := ih₂
    refine ⟨U ⊔ T, Submodule.finiteDimensional_sup _ _, ?_⟩
    intro S hs _
    obtain ⟨x,hx,tx⟩ := hu S (le_sup_left.trans hs)
    obtain ⟨y,hy,ty⟩ := ht S (le_sup_right.trans hs)
    refine ⟨x+y, fun v => ?_, by rw [map_add,tx,ty]⟩
    rw [LinearMap.add_apply, Submodule.coe_add, hx, hy, LinearMap.add_apply]

/-- Trace is independent of the presentation. -/
theorem unique (h : HasTrace f a) (h' : HasTrace f b) : a = b := by
  obtain ⟨U,hU,hu⟩ := h.restriction
  obtain ⟨T,hT,ht⟩ := h'.restriction
  let S := U ⊔ T
  haveI : FiniteDimensional k S := Submodule.finiteDimensional_sup _ _
  obtain ⟨x,hx,tx⟩ := hu S le_sup_left
  obtain ⟨y,hy,ty⟩ := ht S le_sup_right
  have he : x = y := LinearMap.ext fun v => Subtype.ext ((hx v).trans (hy v).symm)
  rw [← tx, ← ty, he]

theorem zero : HasTrace (0 : V →ₗ[k] V) 0 := by
  simpa using rankOne (0 : V →ₗ[k] k) 0

theorem neg (h : HasTrace f a) : HasTrace (-f) (-a) := by
  induction h with
  | rankOne φ v =>
    have he : φ.smulRight (-v) = -(φ.smulRight v) := by ext; simp
    simpa only [he, map_neg] using rankOne φ (-v)
  | add _ _ ix iy => simpa only [neg_add] using ix.add iy

theorem sub (h : HasTrace f a) (h' : HasTrace g b) : HasTrace (f-g) (a-b) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact h.add h'.neg

theorem smul (h : HasTrace f a) (c : k) : HasTrace (c • f) (c * a) := by
  induction h with
  | rankOne φ v =>
    have he : c • φ.smulRight v = φ.smulRight (c • v) := by
      ext x
      exact smul_comm c (φ x) v
    rw [he, ← smul_eq_mul, ← map_smul]
    exact rankOne _ _
  | add _ _ ix iy =>
    rw [smul_add,mul_add]
    exact ix.add iy

theorem sum {ι : Type*} (s : Finset ι) {f : ι → V →ₗ[k] V} {a : ι → k}
    (h : ∀ i ∈ s, HasTrace (f i) (a i)) : HasTrace (∑ i ∈ s, f i) (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero (V := V) (k := k))
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- Two maps sandwiching a finite-rank factor may be moved cyclically
across the trace, even between different spaces. -/
theorem sandwich_cyclic (h : HasTrace f a) (i : V →ₗ[k] W) (p : W →ₗ[k] V) :
    ∃ c, HasTrace (i.comp (f.comp p)) c ∧ HasTrace (f.comp (p.comp i)) c := by
  induction h with
  | rankOne φ v =>
    have he : i.comp ((φ.smulRight v).comp p) = (φ.comp p).smulRight (i v) := by
      ext w
      simp
    rw [he]
    exact ⟨_, rankOne _ _, rankOne (φ.comp (p.comp i)) v⟩
  | add _ _ ix iy =>
    obtain ⟨c,hc,hc'⟩ := ix
    obtain ⟨d,hd,hd'⟩ := iy
    rw [LinearMap.add_comp, LinearMap.comp_add, LinearMap.add_comp]
    exact ⟨_,hc.add hd,hc'.add hd'⟩

theorem sandwich (h : HasTrace f a) (i : V →ₗ[k] W) (p : W →ₗ[k] V)
    (hp : p.comp i = LinearMap.id) : HasTrace (i.comp (f.comp p)) a := by
  obtain ⟨c,hc,hc'⟩ := h.sandwich_cyclic i p
  rw [hp, LinearMap.comp_id] at hc'
  rwa [h.unique hc']

theorem sandwich_zero (h : HasTrace f a) (i : V →ₗ[k] W) (p : W →ₗ[k] V)
    (hp : p.comp i = 0) : HasTrace (i.comp (f.comp p)) 0 := by
  obtain ⟨c,hc,hc'⟩ := h.sandwich_cyclic i p
  rw [hp, LinearMap.comp_zero] at hc'
  rwa [zero.unique hc']

theorem cyclic (h : HasTrace f a) (g : V →ₗ[k] V) :
    ∃ b, HasTrace (f.comp g) b ∧ HasTrace (g.comp f) b := by
  obtain ⟨c,hc,hc'⟩ := h.sandwich_cyclic g LinearMap.id
  rw [LinearMap.comp_id] at hc
  rw [LinearMap.id_comp] at hc'
  exact ⟨c,hc',hc⟩

theorem comp_left (h : HasTrace f a) (g : V →ₗ[k] V) : ∃ b, HasTrace (g.comp f) b := by
  obtain ⟨c,_,hc⟩ := h.cyclic g
  exact ⟨c,hc⟩

theorem comp_right (h : HasTrace f a) (g : V →ₗ[k] V) : ∃ b, HasTrace (f.comp g) b := by
  obtain ⟨c,hc,_⟩ := h.cyclic g
  exact ⟨c,hc⟩

theorem commutator (h : HasTrace f a) (g : V →ₗ[k] V) :
    HasTrace (f.comp g - g.comp f) 0 := by
  obtain ⟨c,hc,hc'⟩ := h.cyclic g
  simpa only [sub_self] using hc.sub hc'

/-- On a finite-dimensional space this agrees with the usual linear trace. -/
theorem finiteDimensional [FiniteDimensional k V] (f : V →ₗ[k] V) :
    HasTrace f (LinearMap.trace k V f) := by
  let e := Module.finBasis k V
  have he : f = ∑ i, ((e.coord i).comp f).smulRight (e i) := by
    ext v
    rw [LinearMap.sum_apply]
    exact (e.sum_repr (f v)).symm
  rw [he, map_sum]
  apply sum
  intro i _
  rw [LinearMap.trace_smulRight]
  exact rankOne _ _

/-- Compute the trace of a factorization through a finite-dimensional
space by taking the ordinary trace on that space. -/
theorem of_factor [FiniteDimensional k W] (p : V →ₗ[k] W) (i : W →ₗ[k] V) :
    HasTrace (i.comp p) (LinearMap.trace k W (p.comp i)) := by
  obtain ⟨c,hc,hc'⟩ := (finiteDimensional (LinearMap.id : W →ₗ[k] W)).sandwich_cyclic i p
  rw [LinearMap.id_comp] at hc hc'
  rwa [(finiteDimensional _).unique hc']

theorem of_finite_range (f : V →ₗ[k] V) [FiniteDimensional k (LinearMap.range f)] :
    ∃ a, HasTrace f a :=
  ⟨_, of_factor f.rangeRestrict (LinearMap.range f).subtype⟩

end HasTrace
end GL3LLC.TateTrace
