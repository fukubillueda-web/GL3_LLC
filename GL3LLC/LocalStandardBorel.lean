import GL3LLC.LocalStandardInduction
import GL3LLC.DeterminantSteinberg

/-!
# Three inducing characters

Apply the unlinked criterion twice. An adjacent linked pair projects
onto a determinant character. If the third character extends that
segment, the multiset is a length-three segment. Otherwise the smaller
induction is already irreducible. Throughout, maps between induced
representations are surjective intertwiners.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.Full.LocalStandard

open GodementJacquet

noncomputable section

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

abbrev CharF (F : Type) [Field F] [TopologicalSpace F] := ContinuousQuasiChar F

def Shift (α ω : CharF F) (z : ℂ) : Prop :=
  ∀ t : Fˣ, (α t : ℂ) = (ω t : ℂ) * (residueCard F : ℂ) ^ (-(unitOrder F t : ℂ) * z)

def Pair (α β ω : CharF F) : Prop := Shift α ω (1/2) ∧ Shift β ω (-1/2)

def triple (α β γ : CharF F) : Multiset (CharF F) := {α} + {β} + {γ}

def chain (ω : CharF F) := triple (ω * absolute F) ω (ω * (absolute F)⁻¹)

section Maps

variable {V W T : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup T] [Module ℂ T]

def Projects (ρ : Representation ℂ (Group3 F) V) (σ : Representation ℂ (Group3 F) W) : Prop :=
  ∃ p : V →ₗ[ℂ] W, Function.Surjective p ∧ ∀ g v, p (ρ g v) = σ g (p v)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem Projects.trans {ρ : Representation ℂ (Group3 F) V}
    {σ : Representation ℂ (Group3 F) W} {τ : Representation ℂ (Group3 F) T}
    (h : Projects ρ σ) (k : Projects σ τ) : Projects ρ τ := by
  obtain ⟨p,hp,he⟩ := h
  obtain ⟨q,hq,hf⟩ := k
  exact ⟨q.comp p,hq.comp hp,fun g v => by simp [he,hf]⟩

variable {ι κ : Type} {P : ι → Group3 F → Prop} {Q : κ → Group3 F → Prop}
  {σ : ι → Module.End ℂ V} {τ : κ → Module.End ℂ W}

theorem Projects.pull (h : Projects (indRep P σ) (indRep Q τ))
    {a : IrrClass F} (k : IndQuotient Q τ a) : IndQuotient P σ a := by
  obtain ⟨A,rfl,hA⟩ := k
  exact ⟨A,rfl,h.trans hA⟩

theorem whole_quotient (hi : (indRep P σ).IsIrreducible) :
    ∃ a, IndQuotient P σ a := by
  have hs : Section17Supercuspidal.IsSmooth (indRep P σ) := by
    intro f
    obtain ⟨K,ho,hK⟩ := f.property.2
    obtain ⟨d,hd,h⟩ := Steinberg.exists_entry_depth F (K : Set (Group3 F))
      (ho.mem_nhds (one_mem K))
    exact ⟨d,hd,fun X hX => Subtype.ext (funext (hK _ (h X hX)))⟩
  let A : Irr F := ⟨_,indRep P σ,hs,hi⟩
  exact ⟨A.cls,A,rfl,LinearMap.id,Function.surjective_id,fun _ _ => rfl⟩

end Maps

abbrev ps (α β γ : CharF F) := indRep borel (chars α β γ)
abbrev det21 (ω τ : CharF F) := indRep upper21 (pair21 (detN ω 2) τ)
abbrev det12 (ω τ : CharF F) := indRep upper12 (pair12 τ (detN ω 2))

/-- Zelevinsky (1980), Theorem 4.2 for three singletons. The ordered
hypothesis fixes the direction of the absolute-value ratio. -/
axiom linked_singletons (π : Fˣ) (hπ : ord F (π : F) = 1)
    (α β γ : CharF F) (ho : Ordered π [.line α 0,.line β 0,.line γ 0])
    (hr : ¬ (ps α β γ).IsIrreducible) :
    (∃ ω, Pair α β ω) ∨ (∃ ω, Pair β γ ω) ∨ ∃ ω, Pair α γ ω

/-- Commuting adjacent unlinked singleton segments, Zelevinsky §4. -/
axiom commute_last (π : Fˣ) (hπ : ord F (π : F) = 1)
    (α β γ : CharF F) (ho : Ordered π [.line α 0,.line β 0,.line γ 0])
    (h : ¬ ∃ ω, Pair β γ ω) : Projects (ps α β γ) (ps α γ β)

/-- Exactness and transitivity of normalized induction (Zelevinsky
§1.1) applied to the rank-two descending segment quotient (§3.1). -/
axiom segment_projection (α β ω τ : CharF F) (hp : Pair α β ω) :
    Projects (ps α β τ) (det21 ω τ) ∧ Projects (ps τ α β) (det12 ω τ)

/-- Zelevinsky (1980), Theorem 4.2, length-two segment and singleton. -/
axiom linked_segment (ω τ : CharF F) :
    ((det21 ω τ).IsIrreducible ∧ (det12 ω τ).IsIrreducible) ∨
      Shift τ ω (3/2) ∨ Shift τ ω (-3/2)

variable {α β γ ω τ : CharF F}

theorem Shift.step {u v : ℂ} (h : Shift α ω u) (k : Shift β ω v)
    (he : u = v+1) : α = β * absolute F := by
  apply ContinuousMonoidHom.ext
  intro t
  apply Units.ext
  rw [ContinuousMonoidHom.mul_apply,Units.val_mul,absolute_apply,h,k,he,mul_add,
    Complex.cpow_add _ _ (residue_ne_zero F),mul_one,← Int.cast_neg,Complex.cpow_intCast]
  ring

theorem Shift.step_inv {u v : ℂ} (h : Shift α ω u) (k : Shift β ω v)
    (he : u = v-1) : α = β * (absolute F)⁻¹ := by
  rw [k.step h (by rw [he];ring),mul_inv_cancel_right]

theorem chain_of_link (p : Pair α β ω) (h : Shift τ ω (3/2) ∨ Shift τ ω (-3/2)) :
    ∃ μ, triple α β τ = chain μ := by
  rcases h with h|h
  · refine ⟨α,?_⟩
    unfold chain triple
    rw [h.step p.1 (by norm_num),p.2.step_inv p.1 (by norm_num)]
    ac_rfl
  · refine ⟨β,?_⟩
    unfold chain
    rw [p.1.step p.2 (by norm_num),h.step_inv p.2 (by norm_num)]

def Peel (α β γ : CharF F) : Prop :=
  ∃ x y ω τ : CharF F, triple α β γ = triple x y τ ∧ Pair x y ω ∧
    (Projects (ps α β γ) (det21 ω τ) ∨ Projects (ps α β γ) (det12 ω τ))

theorem peel (π : Fˣ) (hπ : ord F (π : F) = 1)
    (ho : Ordered π [.line α 0,.line β 0,.line γ 0])
    (hr : ¬ (ps α β γ).IsIrreducible) : Peel α β γ := by
  by_cases h : ∃ ω, Pair β γ ω
  · obtain ⟨ω,h⟩ := h
    exact ⟨β,γ,ω,α,by unfold triple; ac_rfl,h,.inr (segment_projection _ _ _ _ h).2⟩
  rcases linked_singletons π hπ α β γ ho hr with ⟨ω,hp⟩|h'|⟨ω,hp⟩
  · exact ⟨α,β,ω,γ,rfl,hp,.inl (segment_projection _ _ _ _ hp).1⟩
  · exact (h h').elim
  · exact ⟨α,γ,ω,β,by unfold triple; ac_rfl,hp,
      .inl ((commute_last π hπ _ _ _ ho h).trans (segment_projection _ _ _ _ hp).1)⟩

theorem power_order (ω : CharF F) (π : Fˣ) (hπ : ord F (π : F) = 1) :
    Ordered π [.line (ω * absolute F) 0,.line ω 0,.line (ω * (absolute F)⁻¹) 0] := by
  have he (χ η : CharF F) (h : ‖(χ π : ℂ)‖ ≤ ‖(η π : ℂ)‖) :
      ABlock.exponent (.line χ 0) π ≥ ABlock.exponent (.line η 0) π := by
    have hq : 1 < (residueCard F : ℝ) := by exact_mod_cast one_lt_residueCard F
    rw [line_exponent,line_exponent,ge_iff_le,div_le_div_iff_of_pos_right (Real.log_pos hq)]
    exact neg_le_neg (Real.log_le_log (norm_pos_iff.mpr (χ π).ne_zero) h)
  have hπ' : unitOrder F π = 1 := WithTop.coe_injective
    ((ord_coe_eq_unitOrder F π).symm.trans (by rw [hπ,WithTop.coe_one]))
  have hν : ‖(absolute F π : ℂ)‖ = (residueCard F : ℝ)⁻¹ := by
    rw [absolute_apply,hπ',zpow_neg,zpow_one,norm_inv,Complex.norm_natCast]
  have hq : 1 < (residueCard F : ℝ) := by exact_mod_cast one_lt_residueCard F
  have h₁ : ‖((ω * absolute F) π : ℂ)‖ ≤ ‖(ω π : ℂ)‖ := by
    rw [ContinuousMonoidHom.mul_apply,Units.val_mul,norm_mul,hν]
    exact mul_le_of_le_one_right (norm_nonneg _) (inv_le_one_of_one_le₀ hq.le)
  have h₂ : ‖(ω π : ℂ)‖ ≤ ‖((ω * (absolute F)⁻¹) π : ℂ)‖ := by
    rw [ContinuousMonoidHom.mul_apply,Units.val_mul,norm_mul,
      show (absolute F)⁻¹ π = (absolute F π)⁻¹ from rfl,Units.val_inv_eq_inv_val,norm_inv,hν,inv_inv]
    exact le_mul_of_one_le_right (norm_nonneg _) hq.le
  simp [Ordered,he _ _ h₁,he _ _ h₂,he _ _ (h₁.trans h₂)]

theorem chain_quotient (π : Fˣ) (hπ : ord F (π : F) = 1)
    (ho : Ordered π [.line α 0,.line β 0,.line γ 0])
    {a : IrrClass F} (h : IndQuotient borel (chars α β γ) a)
    (he : triple α β γ = chain ω) : a = (detLine ω).cls := by
  let d : AData F := ⟨{.line α 0,.line β 0,.line γ 0},rfl⟩
  have hd : (([.line (ω * absolute F) 0,.line ω 0,.line (ω * (absolute F)⁻¹) 0] :
        List (ABlock F)) : Multiset _) = d.val := by
    have hm := congrArg (Multiset.map (fun χ => (Block.line χ 0 : ABlock F))) he
    change ({.line (ω * absolute F) 0,.line ω 0,.line (ω * (absolute F)⁻¹) 0} :
      Multiset (ABlock F)) = d.val
    simpa [triple,chain,d,← Multiset.singleton_add,add_assoc] using hm.symm
  exact ((quotient_iff π hπ d _ rfl ho a).mp (.borel h)).symm.trans
    ((quotient_iff π hπ d _ hd (power_order ω π hπ) _).mp (determinant_quotient ω))

def charRoots (π : Fˣ) (ψ : LocalAddCharData F) (s : ℂ) (l : Multiset (CharF F)) :
    Multiset ℂ := (l.map (fun χ => (line χ π ψ s 0).roots)).sum

theorem triple_roots (π : Fˣ) (ψ : LocalAddCharData F) (s : ℂ) (α β γ : CharF F) :
    charRoots π ψ s (triple α β γ) =
      (line α π ψ s 0).roots + (line β π ψ s 0).roots + (line γ π ψ s 0).roots := by
  simp [charRoots,triple,add_assoc]

theorem Shift.roots {z : ℂ} (h : Shift α ω z) (π : Fˣ) (hπ : ord F (π : F) = 1)
    (ψ : LocalAddCharData F) (s : ℂ) :
    (line α π ψ s 0).roots = (line ω π ψ s z).roots := by
  have hπ' : unitOrder F π = 1 := WithTop.coe_injective
    ((ord_coe_eq_unitOrder F π).symm.trans (by rw [hπ,WithTop.coe_one]))
  have he (t : Fˣ) (ht : t ∈ unitGroup F) : α t = ω t := by
    have hz : unitOrder F t = 0 := WithTop.coe_eq_zero.mp
      ((ord_coe_eq_unitOrder F t).symm.trans ((mem_unitGroup_iff_ord_eq_zero _ _).mp ht))
    apply Units.ext
    simp [h t,hz]
  have hi : Unram α ↔ Unram ω := ⟨fun h u hu => (he u hu).symm.trans (h u hu),
    fun h u hu => (he u hu).trans (h u hu)⟩
  by_cases hu : Unram ω
  · simp [line,hu,hi.mpr hu,h π,hπ']
  · simp [line,hu,mt hi.mp hu]

theorem pair_roots (π : Fˣ) (hπ : ord F (π : F) = 1)
    (ψ : LocalAddCharData F) (s : ℂ) (h : Pair α β ω) (τ : CharF F) :
    charRoots π ψ s (triple α β τ) =
      (principal ω 1 π ψ s).roots + (line τ π ψ s 0).roots := by
  rw [triple_roots,h.1.roots π hπ,h.2.roots π hπ]
  simp only [principal,List.ofFn_succ,List.ofFn_zero,List.sum_cons,List.sum_nil,add_zero]
  norm_num [weight]
  exact add_comm _ _

theorem chain_roots (π : Fˣ) (hπ : ord F (π : F) = 1)
    (ψ : LocalAddCharData F) (s : ℂ) (ω : CharF F) :
    charRoots π ψ s (chain ω) = (principal ω 2 π ψ s).roots := by
  have h₁ : Shift (ω * absolute F) ω 1 := by
    intro t
    rw [ContinuousMonoidHom.mul_apply,Units.val_mul,absolute_apply,mul_one,← Int.cast_neg,
      Complex.cpow_intCast]
  have h₂ : Shift (ω * (absolute F)⁻¹) ω (-1) := by
    intro t
    rw [ContinuousMonoidHom.mul_apply,Units.val_mul,
      show (absolute F)⁻¹ t = (absolute F t)⁻¹ from rfl,Units.val_inv_eq_inv_val,
      absolute_apply,mul_neg_one,Complex.cpow_neg,← Int.cast_neg,Complex.cpow_intCast]
  rw [chain,triple_roots,h₁.roots π hπ,h₂.roots π hπ]
  simp only [principal,List.ofFn_succ,List.ofFn_zero,List.sum_cons,List.sum_nil,add_zero]
  norm_num [weight]
  ac_rfl

theorem det_class (ω : CharF F) (π : Fˣ) (hπ : ord F (π : F) = 1)
    (ψ : LocalAddCharData F) (s : ℂ) :
    actual (detLine ω).cls ψ s = principal ω 2 π ψ s := by
  rw [actual_cls]
  have he : (detLine ω).rep = detN ω 3 := by
    apply MonoidHom.ext
    intro g
    apply LinearMap.ext
    intro z
    exact detLine_apply ω g z
  rw [he]
  exact determinant _ _ _ hπ _ _

theorem three_roots (π : Fˣ) (hπ : ord F (π : F) = 1)
    (ho : Ordered π [.line α 0,.line β 0,.line γ 0])
    {a : IrrClass F} (h : IndQuotient borel (chars α β γ) a)
    (ψ : LocalAddCharData F) (s : ℂ) :
    (actual a ψ s).roots = charRoots π ψ s (triple α β γ) := by
  by_cases hr : (ps α β γ).IsIrreducible
  · rw [triple_roots]
    exact (induction111 π hπ a α β γ h ψ s).whole hr
  obtain ⟨x,y,ω,τ,ht,hp,he⟩ := peel π hπ ho hr
  rcases linked_segment ω τ with ⟨hi,hj⟩|hk
  · have hu := quotient_unique π hπ _ rfl ho
    have hu' {b : IrrClass F} (hb : IndQuotient borel (chars α β γ) b) : b = a :=
      hu.unique (.borel hb) (.borel h)
    rw [ht,pair_roots π hπ ψ s hp, ← determinant ω 1 π hπ ψ s]
    have hω : KnownTwo (detN ω 2) := .inr (.inr ⟨ω,⟨.refl _⟩⟩)
    rcases he with h₁|h₂
    · obtain ⟨b,hb⟩ := whole_quotient hi
      rw [← hu' (h₁.pull hb)]
      exact (induction21 π hπ b _ hω _ hb ψ s).whole hi
    · obtain ⟨b,hb⟩ := whole_quotient hj
      rw [← hu' (h₂.pull hb)]
      exact (induction12 π hπ b _ hω _ hb ψ s).whole hj
  · obtain ⟨μ,hm⟩ := chain_of_link hp hk
    rw [chain_quotient π hπ ho h (ht.trans hm),det_class μ π hπ,ht,hm,chain_roots π hπ]

theorem three_lines (π : Fˣ) (hπ : ord F (π : F) = 1)
    (ho : Ordered π [.line α 0,.line β 0,.line γ 0])
    {a : IrrClass F} (h : IndQuotient borel (chars α β γ) a)
    (ψ : LocalAddCharData F) (s : ℂ) :
    actual a ψ s =
      ((line α π ψ s 0).product (line β π ψ s 0)).product (line γ π ψ s 0) := by
  have hi := induction111 π hπ a α β γ h ψ s
  apply hi.sub.gamma.eq_of_roots (point_ne _) hi.nonzero
  rw [three_roots π hπ ho h,triple_roots]
  rfl

end
end GL3LLC.Full.LocalStandard

