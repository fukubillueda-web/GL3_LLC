import GL3LLC.WeilDeligneFactors

/-!
# Multiplicativity of the two Weil–Deligne determinants

Intertwiners restrict to inertia invariants, identify the kernels of
monodromy there, and induce maps on the corresponding quotients.
For a direct sum these identifications are compatible with the two
Frobenius operators, so the determinants factor blockwise.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.Full.Parameter

open CategoryTheory LocalWeil

noncomputable section

section Linear

variable {V A B : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup A]
  [Module ℂ A] [AddCommGroup B] [Module ℂ B]

private theorem map_eq_of_mem_iff (e : V ≃ₗ[ℂ] A) {p : Submodule ℂ V} {q : Submodule ℂ A}
    (h : ∀ x, x ∈ p ↔ e x ∈ q) : p.map e.toLinearMap = q := by
  ext y
  obtain ⟨x, rfl⟩ := e.surjective y
  rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply, h]

private def prodSub (p : Submodule ℂ A) (q : Submodule ℂ B) :
    p.prod q ≃ₗ[ℂ] (p × q) where
  toFun x := (⟨x.val.1, x.property.1⟩, ⟨x.val.2, x.property.2⟩)
  invFun x := ⟨(x.1.val, x.2.val), x.1.property, x.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def prodQuot (p : Submodule ℂ A) (q : Submodule ℂ B) :
    ((A × B) ⧸ p.prod q) ≃ₗ[ℂ] ((A ⧸ p) × (B ⧸ q)) :=
  (Submodule.quotEquivOfEq _ (p.mkQ.prodMap q.mkQ).ker
    (by rw [LinearMap.ker_prodMap, Submodule.ker_mkQ, Submodule.ker_mkQ])).trans
    ((p.mkQ.prodMap q.mkQ).quotKerEquivOfSurjective
      (p.mkQ_surjective.prodMap q.mkQ_surjective))

private theorem det_congr (e : V ≃ₗ[ℂ] A) {f : Module.End ℂ V} {g : Module.End ℂ A}
    (h : ∀ v, e (f v) = g (e v)) : LinearMap.det f = LinearMap.det g := by
  have he : e.toLinearMap ∘ₗ f ∘ₗ e.symm.toLinearMap = g := by
    apply LinearMap.ext
    intro v
    change e (f (e.symm v)) = g v
    rw [h, LinearEquiv.apply_symm_apply]
  rw [← he, LinearMap.det_conj]

private theorem det_split [Module.Finite ℂ A] [Module.Finite ℂ B] (e : V ≃ₗ[ℂ] (A × B))
    {f : Module.End ℂ V} {a : Module.End ℂ A} {b : Module.End ℂ B}
    (h : ∀ v, e (f v) = (a (e v).1, b (e v).2)) :
    LinearMap.det f = LinearMap.det a * LinearMap.det b := by
  rw [← LinearMap.det_prodMap]
  exact det_congr e h

end Linear

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {D A B E : Parameter F}

private theorem Isomorphic.determinants (h : D.Isomorphic E) (Φ : W F) (s : ℂ) :
    D.standardL Φ s = E.standardL Φ s ∧ D.correction Φ s = E.correction Φ s := by
  obtain ⟨T, ht, hn⟩ := h
  have hI : (inertiaFixed F D.rep).map T.toLinearMap = inertiaFixed F E.rep := by
    apply map_eq_of_mem_iff T
    intro x
    simp only [mem_inertiaFixed, ← ht, T.injective.eq_iff]
  let U := T.ofSubmodules _ _ hI
  have hU (x : inertiaFixed F D.rep) :
      U (inertiaFixedAction F D.rep Φ x) = inertiaFixedAction F E.rep Φ (U x) :=
    Subtype.ext (ht Φ x.val)
  have hK : D.inertiaKernel.map U.toLinearMap = E.inertiaKernel := by
    apply map_eq_of_mem_iff U
    intro x
    change D.N x.val = 0 ↔ E.N (T x.val) = 0
    rw [← hn, T.map_eq_zero_iff]
  constructor
  · let P := U.ofSubmodules _ _ hK
    unfold standardL
    congr 1
    apply det_congr P
    intro x
    have hp : P (D.kernelAction Φ x) = E.kernelAction Φ (P x) := Subtype.ext (hU x.val)
    simp only [LinearMap.sub_apply, Module.End.one_apply, LinearMap.smul_apply,
      map_sub, map_smul, hp]
  · let Q := Submodule.Quotient.equiv _ _ U hK
    unfold correction
    apply det_congr Q
    intro x
    rw [LinearMap.smul_apply, map_smul, LinearMap.smul_apply]
    obtain ⟨y, rfl⟩ := D.inertiaKernel.mkQ_surjective x
    exact congrArg (fun z => (-(residueCard F : ℂ) ^ (-s)) • E.inertiaKernel.mkQ z) (hU y)

theorem Isomorphic.standardL_eq (h : D.Isomorphic E) (Φ : W F) (s : ℂ) :
    D.standardL Φ s = E.standardL Φ s := (h.determinants Φ s).1

theorem Isomorphic.correction_eq (h : D.Isomorphic E) (Φ : W F) (s : ℂ) :
    D.correction Φ s = E.correction Φ s := (h.determinants Φ s).2

theorem Isomorphic.eps_eq (h : D.Isomorphic E) (Φ : W F) (ψ : LocalAddCharData F) (s : ℂ) :
    D.eps Φ ψ s = E.eps Φ ψ s := by
  rw [eps, eps, h.correction_eq]
  obtain ⟨T, ht, _⟩ := h
  have e : D.rep ≅ E.rep := by
    refine Action.mkIso T.toFGModuleCatIso (fun g => ?_)
    ext : 1
    change T.toLinearMap.comp (D.rep.ρ g) = (E.rep.ρ g).comp T.toLinearMap
    exact LinearMap.ext (ht g)
  rw [epsilon_iso F _ _ D.sm E.sm e]

private theorem Split.determinants (h : D.Split A B) (Φ : W F) (s : ℂ) :
    D.standardL Φ s = A.standardL Φ s * B.standardL Φ s ∧
    D.correction Φ s = A.correction Φ s * B.correction Φ s := by
  obtain ⟨T, ht, hn⟩ := h
  have hI : (inertiaFixed F D.rep).map T.toLinearMap =
      (inertiaFixed F A.rep).prod (inertiaFixed F B.rep) := by
    apply map_eq_of_mem_iff T
    intro x
    rw [Submodule.mem_prod, mem_inertiaFixed, mem_inertiaFixed, mem_inertiaFixed]
    constructor
    · intro hx
      have he (g : W F) (hg : small F ∅ g) :
          (A.rep.ρ g (T x).1, B.rep.ρ g (T x).2) = T x := by rw [← ht, hx g hg]
      exact ⟨fun g hg => congrArg Prod.fst (he g hg),
        fun g hg => congrArg Prod.snd (he g hg)⟩
    · rintro ⟨ha, hb⟩ g hg
      apply T.injective
      rw [ht, ha g hg, hb g hg]
  let U := (T.ofSubmodules _ _ hI).trans (prodSub _ _)
  have hU (x : inertiaFixed F D.rep) :
      U (inertiaFixedAction F D.rep Φ x) =
        (inertiaFixedAction F A.rep Φ (U x).1, inertiaFixedAction F B.rep Φ (U x).2) :=
    Prod.ext (Subtype.ext (congrArg Prod.fst (ht Φ x.val)))
      (Subtype.ext (congrArg Prod.snd (ht Φ x.val)))
  have hK : D.inertiaKernel.map U.toLinearMap = A.inertiaKernel.prod B.inertiaKernel := by
    apply map_eq_of_mem_iff U
    intro x
    change D.N x.val = 0 ↔ A.N (T x.val).1 = 0 ∧ B.N (T x.val).2 = 0
    rw [← T.map_eq_zero_iff, hn]
    exact Prod.ext_iff
  constructor
  · let P := (U.ofSubmodules _ _ hK).trans (prodSub _ _)
    unfold standardL
    rw [← mul_inv]
    congr 1
    apply det_split P
    intro x
    have hp : P (D.kernelAction Φ x) =
        (A.kernelAction Φ (P x).1, B.kernelAction Φ (P x).2) :=
      Prod.ext (Subtype.ext (congrArg Prod.fst (hU x.val)))
        (Subtype.ext (congrArg Prod.snd (hU x.val)))
    simp only [LinearMap.sub_apply, Module.End.one_apply, LinearMap.smul_apply,
      map_sub, map_smul, hp]
    rfl
  · let Q := (Submodule.Quotient.equiv _ _ U hK).trans (prodQuot _ _)
    unfold correction
    apply det_split Q
    intro x
    rw [LinearMap.smul_apply, map_smul, LinearMap.smul_apply, LinearMap.smul_apply]
    obtain ⟨y, rfl⟩ := D.inertiaKernel.mkQ_surjective x
    exact congrArg (fun z => (-(residueCard F : ℂ) ^ (-s)) •
      (A.inertiaKernel.mkQ z.1, B.inertiaKernel.mkQ z.2)) (hU y)

theorem Split.standardL_eq (h : D.Split A B) (Φ : W F) (s : ℂ) :
    D.standardL Φ s = A.standardL Φ s * B.standardL Φ s :=
  (h.determinants Φ s).1

theorem Split.correction_eq (h : D.Split A B) (Φ : W F) (s : ℂ) :
    D.correction Φ s = A.correction Φ s * B.correction Φ s :=
  (h.determinants Φ s).2

end
end GL3LLC.Full.Parameter
