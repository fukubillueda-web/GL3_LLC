import GL3LLC.LocalStandardFactors

/-!
# Ordered principal series in rank two

The supercuspidal block is unchanged and the Steinberg calculation
was proved for arbitrary length in LocalStandardBlocks. Here the two
inducing characters and the normalized quotient map are explicit.
The last theorem transports the quotient map under every common twist.
-/

open LanglandsFirstMainLemma Filter Topology

namespace GL3LLC.Full.LocalStandard.Two

open RankTwo

noncomputable section

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {V : Type} [AddCommGroup V] [Module ℂ V]

def multiplier (α β : CharF F) (x y : Fˣ) : ℂ :=
  (residueCard F : ℂ) ^ (((unitOrder F y : ℂ) - (unitOrder F x : ℂ)) / 2) *
    (α x : ℂ) * (β y : ℂ)

def space (α β : CharF F) : Submodule ℂ (Group2 F → ℂ) where
  carrier := {f | (∀ (x y : Fˣ) (b : Group2 F), b.val 0 0 = (x:F) →
      b.val 1 1 = (y:F) → b.val 1 0 = 0 → ∀ g, f (b*g) = multiplier α β x y * f g) ∧
      ∀ᶠ u in 𝓝 (1 : Group2 F), ∀ g, f (g*u) = f g}
  zero_mem' := by simp
  add_mem' := by
    rintro f h ⟨hf,hf'⟩ ⟨hh,hh'⟩
    refine ⟨fun x y b hx hy hb g => ?_,?_⟩
    · simp only [Pi.add_apply,hf x y b hx hy hb,hh x y b hx hy hb,mul_add]
    · filter_upwards [hf',hh'] with u hu hv g
      simp only [Pi.add_apply,hu,hv]
  smul_mem' := by
    rintro z f ⟨hf,hf'⟩
    refine ⟨fun x y b hx hy hb g => ?_,?_⟩
    · simp only [Pi.smul_apply,hf x y b hx hy hb,smul_eq_mul]
      ring
    · filter_upwards [hf'] with u hu g
      simp only [Pi.smul_apply,hu]

variable {α β : CharF F}

private theorem translate_mem (g : Group2 F) (f : space α β) :
    (fun h => f.val (h*g)) ∈ space α β := by
  refine ⟨fun x y b hx hy hb h => ?_,?_⟩
  · dsimp only
    rw [mul_assoc,f.property.1 x y b hx hy hb]
  · have ht : Tendsto (fun u => g⁻¹*u*g) (𝓝 1) (𝓝 1) := by
      have hc : Continuous (fun u => g⁻¹*u*g) := by fun_prop
      simpa using hc.tendsto 1
    filter_upwards [ht.eventually f.property.2] with u hu h
    simpa only [← mul_assoc,mul_inv_cancel_right] using hu (h*g)

def induced (α β : CharF F) : Representation ℂ (Group2 F) (space α β) where
  toFun g :=
    { toFun := fun f => ⟨_,translate_mem g f⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := LinearMap.ext fun f => Subtype.ext (funext fun x => congrArg f.val (mul_one x))
  map_mul' g h := LinearMap.ext fun f =>
    Subtype.ext (funext fun x => congrArg f.val (mul_assoc x g h).symm)

def QuotientOf (α β : CharF F) (ρ : Representation ℂ (Group2 F) V) : Prop :=
  ∃ p : space α β →ₗ[ℂ] V, Function.Surjective p ∧
    ∀ g v, p (induced α β g v) = ρ g (p v)

/-- Dro26 §5.3, Lemma 5.3.1, for normalized induction from two lines. -/
axiom induction11 (π : Fˣ) (hπ : ord F (π:F) = 1) (α β : CharF F)
    (ρ : Representation ℂ (Group2 F) V) (hi : ρ.IsIrreducible) (h : QuotientOf α β ρ)
    (ψ : LocalAddCharData F) (s : ℂ) :
    Induction (datum ρ ψ s) ((line α π ψ s 0).product (line β π ψ s 0))
      (point F s) (induced α β).IsIrreducible

/-- Zelevinsky (1980) §§3.1, 4.2: a reducible descending rank-two
principal series has the determinant character as irreducible quotient. -/
axiom linked_pair (π : Fˣ) (hπ : ord F (π:F) = 1) (α β : CharF F)
    (ho : ‖(α π : ℂ)‖ ≤ ‖(β π : ℂ)‖) (ρ : Representation ℂ (Group2 F) V)
    (hi : ρ.IsIrreducible) (h : QuotientOf α β ρ)
    (hr : ¬ (induced α β).IsIrreducible) :
    ∃ ω, Pair α β ω ∧ Nonempty (Representation.Equiv ρ (detN ω 2))

variable {ρ : Representation ℂ (Group2 F) V}

theorem factors (π : Fˣ) (hπ : ord F (π:F) = 1) (ho : ‖(α π : ℂ)‖ ≤ ‖(β π : ℂ)‖)
    (hi : ρ.IsIrreducible) (h : QuotientOf α β ρ) (ψ : LocalAddCharData F) (s : ℂ) :
    (datum ρ ψ s).L (point F s) = characterL α π s * characterL β π s ∧
    (datum ρ ψ s).eps = characterEps α ψ s * characterEps β ψ s := by
  have hI := induction11 π hπ α β ρ hi h ψ s
  have he : datum ρ ψ s = (line α π ψ s 0).product (line β π ψ s 0) := by
    by_cases hr : (induced α β).IsIrreducible
    · exact hI.eq (point_ne _) hr
    obtain ⟨ω,hp,⟨e⟩⟩ := linked_pair π hπ α β ho ρ hi h hr
    apply hI.sub.gamma.eq_of_roots (point_ne _) hI.nonzero
    rw [datum_iso e,determinant ω 1 π hπ]
    have hh := pair_roots π hπ ψ s hp α
    rw [triple_roots] at hh
    exact (add_right_cancel hh).symm
  rw [he,Factor.L_product,Factor.product_eps,line_L_zero,line_L_zero,line_eps_zero,line_eps_zero]
  exact ⟨rfl,rfl⟩

private theorem untwist_mem (ν : CharF F) (f : space (α * ν) (β * ν)) :
    (fun g => (ν (Matrix.GeneralLinearGroup.det g) : ℂ)⁻¹ * f.val g) ∈ space α β := by
  refine ⟨fun x y b hx hy hb g => ?_,?_⟩
  · have hd : Matrix.GeneralLinearGroup.det b = x*y := by
      apply Units.ext
      change b.val.det = (x:F) * (y:F)
      simp [Matrix.det_fin_two,hx,hy,hb]
    dsimp only
    rw [f.property.1 x y b hx hy hb,map_mul,hd,map_mul,map_mul]
    simp only [multiplier,ContinuousMonoidHom.mul_apply,Units.val_mul]
    have hx' := (ν x).ne_zero
    have hy' := (ν y).ne_zero
    have hg := (ν (Matrix.GeneralLinearGroup.det g)).ne_zero
    field_simp
  · let K := (unitFiltration F (canonicalLocalQuasiCharData F ν).conductor).comap
      (Matrix.GeneralLinearGroup.det : Group2 F →* Fˣ)
    have ho : IsOpen (K : Set (Group2 F)) :=
      (unitFiltration_isOpen F _).preimage Matrix.GeneralLinearGroup.continuous_det
    filter_upwards [f.property.2,ho.mem_nhds (one_mem K)] with u hu hv g
    have hn : ν (Matrix.GeneralLinearGroup.det u) = 1 :=
      (canonicalLocalQuasiCharData F ν).isConductor.trivial _ hv
    simp [map_mul,hn,hu]

def untwist (ν : CharF F) : space (α * ν) (β * ν) →ₗ[ℂ] space α β where
  toFun f := ⟨_,untwist_mem ν f⟩
  map_add' _ _ := Subtype.ext (funext fun _ => mul_add _ _ _)
  map_smul' _ _ := Subtype.ext (funext fun _ => mul_left_comm _ _ _)

private theorem untwist_onto (ν : CharF F) :
    Function.Surjective (untwist (α := α) (β := β) ν) := by
  intro f
  have ht : (fun g => (ν (Matrix.GeneralLinearGroup.det g) : ℂ) * f.val g) ∈
      space (α * ν) (β * ν) := by
    have h := untwist_mem (α := α * ν) (β := β * ν) ν⁻¹
    rw [mul_inv_cancel_right,mul_inv_cancel_right] at h
    simpa using h f
  refine ⟨⟨_,ht⟩,Subtype.ext (funext fun g => ?_)⟩
  change (ν (Matrix.GeneralLinearGroup.det g) : ℂ)⁻¹ *
    ((ν (Matrix.GeneralLinearGroup.det g) : ℂ) * f.val g) = f.val g
  exact inv_mul_cancel_left₀ (Units.ne_zero _) _

theorem QuotientOf.twist (h : QuotientOf α β ρ) (ν : CharF F) :
    QuotientOf (α * ν) (β * ν) (twistRep ρ ν) := by
  obtain ⟨p,hp,ht⟩ := h
  refine ⟨p.comp (untwist ν),hp.comp (untwist_onto ν),fun g f => ?_⟩
  have he : untwist ν (induced _ _ g f) =
      (ν (Matrix.GeneralLinearGroup.det g) : ℂ) • induced α β g (untwist ν f) := by
    apply Subtype.ext
    funext x
    change (ν (Matrix.GeneralLinearGroup.det x) : ℂ)⁻¹ * f.val (x*g) =
      (ν (Matrix.GeneralLinearGroup.det g) : ℂ) *
        ((ν (Matrix.GeneralLinearGroup.det (x*g)) : ℂ)⁻¹ * f.val (x*g))
    rw [map_mul,map_mul,Units.val_mul]
    have hg := (ν (Matrix.GeneralLinearGroup.det g)).ne_zero
    have hx := (ν (Matrix.GeneralLinearGroup.det x)).ne_zero
    field_simp
  rw [LinearMap.comp_apply,he,map_smul,ht,LinearMap.comp_apply,twistRep_apply]

theorem twisted_factors (π : Fˣ) (hπ : ord F (π:F) = 1) (ho : ‖(α π : ℂ)‖ ≤ ‖(β π : ℂ)‖)
    (hi : ρ.IsIrreducible) (h : QuotientOf α β ρ) (ν : CharF F)
    (ψ : LocalAddCharData F) (s : ℂ) :
    (datum (twistRep ρ ν) ψ s).L (point F s) =
      characterL (α * ν) π s * characterL (β * ν) π s ∧
    (datum (twistRep ρ ν) ψ s).eps =
      characterEps (α * ν) ψ s * characterEps (β * ν) ψ s := by
  apply factors π hπ _ _ (h.twist ν)
  · simp only [ContinuousMonoidHom.mul_apply,Units.val_mul,norm_mul]
    exact mul_le_mul_of_nonneg_right ho (norm_nonneg _)
  · obtain ⟨hnt,hirr⟩ := (VectorInduction.irreducible_criterion ρ).mp hi
    apply (VectorInduction.irreducible_criterion _).mpr
    refine ⟨hnt,fun W hw => hirr W (fun g v hv => ?_)⟩
    have he := W.smul_mem (ν (Matrix.GeneralLinearGroup.det g) : ℂ)⁻¹ (hw g v hv)
    simpa only [twistRep_apply,smul_smul,inv_mul_cancel₀ (Units.ne_zero _),one_smul] using he

end
end GL3LLC.Full.LocalStandard.Two

#print axioms GL3LLC.Full.LocalStandard.Two.twisted_factors

