import GL3LLC.Main

/-!
# Weil transport at the full scope of L4161

Use the graph of Deligne's isomorphism of truncated Weil groups. This makes
the choice of corresponding Frobenius lifts explicit. The determinant,
invariant subspace and Euler factor calculations work in any dimension.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.CloseFields.WeilTransport

open LocalWeil Full

variable {F L : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] {n : ℕ}

def Window (n : ℕ) (V : FDRep ℂ (W F)) : Prop :=
  smooth F V ∧ ∀ g ∈ upperSet F n, V.ρ g = 1

/-- Graph pulled back along both quotient maps, including both kernels. -/
def Graph (C : Proximity F L n) (R : Subgroup (W F × W L)) : Prop :=
  (∀ g, ∃ h, (g,h) ∈ R) ∧ (∀ h, ∃ g, (g,h) ∈ R) ∧
  (∀ g, (g,1) ∈ R ↔ g ∈ upperSet F n) ∧ (∀ h, (1,h) ∈ R ↔ h ∈ upperSet L n) ∧
  ∀ g h, (g,h) ∈ R → C.Rel (recMap F g) (recMap L h)

def Paired (R : Subgroup (W F × W L)) (V : FDRep ℂ (W F)) (U : FDRep ℂ (W L)) : Prop :=
  ∃ T : V ≃ₗ[ℂ] U, ∀ g h, (g,h) ∈ R → ∀ v, T (V.ρ g v) = U.ρ h (T v)

/-- Deligne §§3.5–3.7, Propositions 3.6.1 and 3.7.1. The comparison
of epsilon factors is for matched additive characters of conductor ideal p.
Exactness on the Grothendieck group is Deligne (1973), Theorem 4.1(1). -/
axiom deligne_quotient (C : Proximity F L n) (hn : 0 < n) :
    ∃ R : Subgroup (W F × W L), Graph C R ∧
      (∀ V, Window n V → ∃ U, Window n U ∧ Paired R V U) ∧
      (∀ U, Window n U → ∃ V, Window n V ∧ Paired R V U) ∧
      ∀ V U, Window n V → Window n U → Paired R V U →
        ∀ (ψ : LocalAddCharData F) (φ : LocalAddCharData L), ψ.conductor = -1 →
          φ.conductor = -1 → C.CompatibleAdd ψ φ →
          ∀ s : ℂ, epsilon F V ψ s = epsilon L U φ s

variable {C : Proximity F L n} {R : Subgroup (W F × W L)}
  {V : FDRep ℂ (W F)} {U : FDRep ℂ (W L)}

theorem Graph.degree_eq (hr : Graph C R) {g : W F} {h : W L} (hg : (g,h) ∈ R) :
    degree F g = degree L h := by
  have ho := C.rel_ord (hr.2.2.2.2 g h hg)
  rw [ord_coe_eq_unitOrder,ord_coe_eq_unitOrder] at ho
  exact WithTop.coe_injective ho

private theorem det_eq {A B : Type} [AddCommGroup A] [Module ℂ A]
    [AddCommGroup B] [Module ℂ B] (T : A ≃ₗ[ℂ] B)
    {f : Module.End ℂ A} {g : Module.End ℂ B} (h : ∀ v, T (f v) = g (T v)) :
    LinearMap.det f = LinearMap.det g := by
  have ht : T.toLinearMap ∘ₗ f ∘ₗ T.symm.toLinearMap = g := by
    apply LinearMap.ext
    intro v
    change T (f (T.symm v)) = g v
    rw [h,LinearEquiv.apply_symm_apply]
  rw [← ht,LinearMap.det_conj]

theorem Paired.determinant (hp : Paired R V U) (g : W F) (h : W L) (hg : (g,h) ∈ R) :
    LinearMap.det (V.ρ g) = LinearMap.det (U.ρ h) := by
  obtain ⟨T,ht⟩ := hp
  exact det_eq T (ht g h hg)

/-- The identification on invariant spaces intertwines the actions
of all pairs of corresponding Frobenius lifts. -/
theorem Paired.invariants (hp : Paired R V U) (hr : Graph C R) :
    ∃ P : inertiaFixed F V ≃ₗ[ℂ] inertiaFixed L U,
      ∀ g h, (g,h) ∈ R → ∀ v, P (inertiaFixedAction F V g v) =
        inertiaFixedAction L U h (P v) := by
  obtain ⟨T,ht⟩ := hp
  have hi : (inertiaFixed F V).map T.toLinearMap = inertiaFixed L U := by
    ext y
    obtain ⟨x,rfl⟩ := T.surjective y
    rw [Submodule.mem_map_equiv,LinearEquiv.symm_apply_apply]
    constructor
    · intro hx h hh
      obtain ⟨g,hg⟩ := hr.2.1 h
      have h0 : g ∈ inertia F := (degree_zero_iff F g).mp
        ((hr.degree_eq hg).trans ((degree_zero_iff L h).mpr hh))
      rw [← ht g h hg, hx g h0]
    · intro hx g hg
      obtain ⟨h,hh⟩ := hr.1 g
      have h0 : h ∈ inertia L := (degree_zero_iff L h).mp
        ((hr.degree_eq hh).symm.trans ((degree_zero_iff F g).mpr hg))
      apply T.injective
      rw [ht g h hh, hx h h0]
  exact ⟨T.ofSubmodules _ _ hi,fun g h hg v => Subtype.ext (ht g h hg v.val)⟩

theorem Paired.euler (hp : Paired R V U) (hr : Graph C R) (hn : 0 < n)
    (g : W F) (h : W L) (hg : (g,h) ∈ R) (s : ℂ) :
    standardL F V g s = standardL L U h s := by
  obtain ⟨P,hP⟩ := hp.invariants hr
  unfold standardL
  rw [C.residueCard_eq hn]
  congr 1
  apply det_eq P
  intro v
  simp only [LinearMap.sub_apply, Module.End.one_apply, LinearMap.smul_apply,
    map_sub, map_smul, hP g h hg]

/-- Uniqueness up to isomorphism of the transported representation. -/
theorem Paired.unique {U' : FDRep ℂ (W L)} (hp : Paired R V U) (hp' : Paired R V U')
    (hr : Graph C R) : ∃ e : U ≃ₗ[ℂ] U', ∀ h u, e (U.ρ h u) = U'.ρ h (e u) := by
  obtain ⟨T,ht⟩ := hp
  obtain ⟨T',ht'⟩ := hp'
  refine ⟨T.symm.trans T', fun h u => ?_⟩
  obtain ⟨g,hg⟩ := hr.2.1 h
  obtain ⟨v,rfl⟩ := T.surjective u
  rw [← ht g h hg, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, ht' g h hg]

/-- L4161. A single graph works simultaneously for every smooth complex
representation trivial on the nth upper group and every compatible character. -/
theorem all_ranks (C : Proximity F L n) (hn : 0 < n) :
    ∃ R : Subgroup (W F × W L), Graph C R ∧
      (∀ V, Window n V → ∃ U, Window n U ∧ Paired R V U) ∧
      (∀ U, Window n U → ∃ V, Window n V ∧ Paired R V U) ∧
      ∀ V U, Window n V → Window n U → Paired R V U →
        (∀ g h, (g,h) ∈ R → LinearMap.det (V.ρ g) = LinearMap.det (U.ρ h)) ∧
        ∀ (ψ : LocalAddCharData F) (φ : LocalAddCharData L), ψ.conductor = -1 →
          φ.conductor = -1 → C.CompatibleAdd ψ φ →
          ∀ g h, (g,h) ∈ R → degree F g = 1 → degree L h = 1 ∧
            ∀ s : ℂ, standardL F V g s = standardL L U h s ∧ epsilon F V ψ s = epsilon L U φ s := by
  obtain ⟨R,hr,hf,hb,he⟩ := deligne_quotient C hn
  refine ⟨R,hr,hf,hb,fun V U hv hu hp => ⟨hp.determinant,?_⟩⟩
  intro ψ φ hψ hφ ha g h hg hd
  exact ⟨(hr.degree_eq hg).symm.trans hd,fun s =>
    ⟨hp.euler hr hn g h hg s,he V U hv hu hp ψ φ hψ hφ ha s⟩⟩

end GL3LLC.CloseFields.WeilTransport
