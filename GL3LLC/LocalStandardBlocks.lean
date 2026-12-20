import GL3LLC.LocalStandardCartan
import GL3LLC.VectorIntertwining

/-!
# The Steinberg and determinant constituents of an unnormalized induction

Use the quotient of flag functions for Steinberg and the subspace of
constant functions for the determinant character. The local induction
input supplies only divisibility and gamma. The two different Euler
polynomials are recovered using convergence and an integral, respectively.
-/

open LanglandsFirstMainLemma MeasureTheory

namespace GL3LLC.Full.LocalStandard

open GeneralIwahori

noncomputable section

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {V : Type} [AddCommGroup V] [Module ℂ V]
  {m : ℕ}

/-- Either an actual subrepresentation or an actual quotient of flag functions. -/
def FlagPart (ρ : Representation ℂ (GroupN F (m+1)) V) : Prop :=
  (∃ p : Steinberg.flags F (m+1) →ₗ[ℂ] V, Function.Surjective p ∧
    ∀ g v, p (Steinberg.translate F (m+1) g v) = ρ g (p v)) ∨
  (∃ i : V →ₗ[ℂ] Steinberg.flags F (m+1), Function.Injective i ∧
    ∀ g v, i (ρ g v) = Steinberg.translate F (m+1) g (i v))

/-- Godement–Jacquet induction for a subquotient, Dro26 §5.3,
Lemma 5.3.1. Unnormalized induction on the flag variety amounts to
the normalized shifts j−m/2 of the twisting character. -/
axiom flags_induction (ρ : Representation ℂ (GroupN F (m+1)) V)
    (hi : ρ.IsIrreducible) (hp : FlagPart ρ)
    (χ : ContinuousQuasiChar F) (π : Fˣ) (hπ : ord F (π : F) = 1)
    (ψ : LocalAddCharData F) (s : ℂ) :
    (datum (twistN ρ χ) ψ s).Subquotient (principal χ m π ψ s) (point F s)

/-- Godement–Jacquet Theorem 3.3, fractional ideal for the test
`1_{M_b(O)}` and any matrix coefficient. The coefficient is integrated
on each determinant shell without any assumption on its values. -/
axiom lattice_test [MeasurableSpace (GroupN F (m+1))] [BorelSpace (GroupN F (m+1))]
    (μ : Measure (GroupN F (m+1))) [μ.IsHaarMeasure]
    (ρ : Representation ℂ (GroupN F (m+1)) V)
    (hi : ρ.IsIrreducible) (hs : IsSmooth F (m+1) ρ)
    (f : GroupN F (m+1) → ℂ) (hf : IsCoefficient F (m+1) ρ f)
    (ψ : LocalAddCharData F) (s c : ℂ) :
    InZetaIdeal (datum ρ ψ s).roots (fun k =>
      c * (∫ g in shell F (m+1) k, f g ∂μ) * ((residueCard F : ℂ) ^ (-(m : ℂ)/2)) ^ k)

private theorem locallyCompact (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (b : ℕ) : LocallyCompactSpace (GroupN F b) :=
  (isCompact_U F _ 1 (by decide)).locallyCompactSpace_of_mem_nhds_of_group
    ((isOpen_U F _ 1 (by decide)).mem_nhds (one_mem _))

/-- Compute the test shell by shell with normalized K-volume one. -/
theorem constant_shell_test (ρ : Representation ℂ (GroupN F (m+1)) V)
    (hi : ρ.IsIrreducible) (hs : IsSmooth F (m+1) ρ)
    (f : GroupN F (m+1) → ℂ) (hf : IsCoefficient F (m+1) ρ f)
    (v : Series) (hv : ∀ k, ∀ g ∈ shell F (m+1) k, f g = v k)
    (ψ : LocalAddCharData F) (s : ℂ) :
    InZetaIdeal (datum ρ ψ s).roots (fun k =>
      (Fintype.card (Hermite (residueCard F) (m+1) k) : ℂ) * v k *
        ((residueCard F : ℂ) ^ (-(m : ℂ) / 2)) ^ k) := by
  letI : MeasurableSpace (GroupN F (m+1)) := borel _
  letI : BorelSpace (GroupN F (m+1)) := ⟨rfl⟩
  letI := locallyCompact F (m+1)
  let μ : Measure (GroupN F (m+1)) := MeasureTheory.Measure.haar
  obtain ⟨C,hC,hvol⟩ := cartan_volume μ (Nat.succ_pos m)
  have he (k : ℕ) : (C : ℂ)⁻¹ * (∫ g in shell F (m+1) k, f g ∂μ) =
      (Fintype.card (Hermite (residueCard F) (m+1) k) : ℂ) * v k := by
    rw [setIntegral_congr_fun (hvol k).1 (g := fun _ => v k) (hv k),
      setIntegral_const,Complex.real_smul,(hvol k).2.2,Complex.ofReal_mul,Complex.ofReal_natCast,
      mul_assoc,inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr hC.ne')]
  simpa only [he] using lattice_test μ ρ hi hs f hf ψ s (C : ℂ)⁻¹

theorem steinberg_part : FlagPart (Steinberg.rep F (m+1)) :=
  .inl ⟨(Steinberg.relations F (m+1)).mkQ,
    Submodule.mkQ_surjective _,fun g v => (Steinberg.rep_mk F _ g v).symm⟩

/-- The top shift and the correction monomial hold for arbitrary twists. -/
theorem steinberg (χ : ContinuousQuasiChar F) (m : ℕ) (π : Fˣ)
    (hπ : ord F (π : F) = 1) (ψ : LocalAddCharData F) (s : ℂ) :
    datum (twistN (Steinberg.rep F (m+1)) χ) ψ s = specialFactor χ m π ψ s := by
  letI : MeasurableSpace (GroupN F (m+1)) := borel _
  letI : BorelSpace (GroupN F (m+1)) := ⟨rfl⟩
  letI := locallyCompact F (m+1)
  let μ : Measure (GroupN F (m+1)) := MeasureTheory.Measure.haar
  obtain ⟨hr,hd⟩ := steinberg_bounds μ (Nat.succ_pos m) χ π hπ ψ s
  exact steinberg_of_convergence χ m π ψ s _
    (flags_induction _ (steinberg_irreducible F _ (Nat.succ_pos m))
      steinberg_part χ π hπ ψ s).gamma hr hd

def trivialN (F : Type) [Field F] (b : ℕ) :=
  Representation.trivial ℂ (GroupN F b) ℂ

def detN (χ : ContinuousQuasiChar F) (b : ℕ) :=
  twistN (trivialN F b) χ

theorem trivial_part : FlagPart (trivialN F (m+1)) := by
  let ι : ℂ →ₗ[ℂ] Steinberg.flags F (m+1) :=
    { toFun := fun x => ⟨fun _ => x, fun _ _ _ => rfl, Filter.Eventually.of_forall fun _ _ => rfl⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact .inr ⟨ι, fun _ _ h => congrArg (fun f : Steinberg.flags F (m+1) => f.val 1) h,
    fun _ _ => rfl⟩

private theorem line_irr {G : Type} [Group G] (ρ : Representation ℂ G ℂ) :
    ρ.IsIrreducible :=
  (VectorInduction.irreducible_criterion _).mpr
    ⟨inferInstance,fun A _ hA => (eq_bot_or_eq_top A).resolve_left hA⟩

theorem unram_pow (χ : ContinuousQuasiChar F) (hu : Unram χ)
    (π : Fˣ) (hπ : ord F (π : F) = 1) (k : ℕ) (t : Fˣ)
    (ht : ord F (t : F) = ↑(k : ℤ)) : (χ t : ℂ) = (χ π : ℂ) ^ k := by
  have hm : t / π ^ k ∈ unitGroup F := by
    rw [mem_unitGroup_iff_ord_eq_zero, Units.val_div_eq_div_val, Units.val_pow_eq_pow_val,
      ord_div, ht, ord_pow, hπ, ← WithTop.coe_one, ← WithTop.coe_nsmul,
      ← WithTop.LinearOrderedAddCommGroup.coe_sub]
    simp
  have hv := hu _ hm
  rw [map_div, div_eq_one,map_pow] at hv
  rw [hv,Units.val_pow_eq_pow_val]

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] in
theorem det_apply (χ : ContinuousQuasiChar F) (b : ℕ) (g : GroupN F b) (z : ℂ) :
    detN χ b g z = (χ (Matrix.GeneralLinearGroup.det g) : ℂ) * z := rfl

theorem det_smooth (χ : ContinuousQuasiChar F) (b : ℕ) :
    IsSmooth F b (detN χ b) := by
  intro z
  let K := (unitFiltration F (canonicalLocalQuasiCharData F χ).conductor).comap
    (Matrix.GeneralLinearGroup.det : GroupN F b →* Fˣ)
  have ho : IsOpen (K : Set (GroupN F b)) :=
    (unitFiltration_isOpen F _).preimage Matrix.GeneralLinearGroup.continuous_det
  rw [isOpen_iff_mem_nhds]
  intro g hg
  refine Filter.mem_of_superset ((ho.preimage (continuous_const (y := g⁻¹) |>.mul
    (continuous_id : Continuous (id : GroupN F b → GroupN F b)))).mem_nhds
      (show g⁻¹ * g ∈ K from by simp)) ?_
  intro h hh
  have he := (canonicalLocalQuasiCharData F χ).isConductor.trivial
    (Matrix.GeneralLinearGroup.det (g⁻¹ * h)) hh
  rw [map_mul,map_inv,map_mul,map_inv,inv_mul_eq_one] at he
  change χ (Matrix.GeneralLinearGroup.det g) = χ (Matrix.GeneralLinearGroup.det h) at he
  change detN χ b g z = z at hg
  change detN χ b h z = z
  rw [det_apply,← he,← det_apply]
  exact hg

theorem det_coefficient (χ : ContinuousQuasiChar F) (b : ℕ) :
    IsCoefficient F b (detN χ b) (fun g => (χ (Matrix.GeneralLinearGroup.det g) : ℂ)) := by
  let K := (unitFiltration F (canonicalLocalQuasiCharData F χ).conductor).comap
    (Matrix.GeneralLinearGroup.det : GroupN F b →* Fˣ)
  exact ⟨1, LinearMap.id, fun g => by simp [det_apply], K,
    (unitFiltration_isOpen F _).preimage Matrix.GeneralLinearGroup.continuous_det,
    fun g hg v => by
      have h : χ (Matrix.GeneralLinearGroup.det g) = 1 :=
        (canonicalLocalQuasiCharData F χ).isConductor.trivial _ hg
      simp [det_apply,h]⟩

theorem pivots_list (q a : ℂ) (n : ℕ) :
    pivots q a n = List.ofFn fun i : Fin n => q ^ (n-1-i.val) * a := by
  induction n with
  | zero => simp [pivots]
  | succ n ih =>
    rw [pivots,List.ofFn_succ,ih]
    simp [Nat.sub_sub, Nat.add_comm]

theorem principal_roots (χ : ContinuousQuasiChar F) (m : ℕ) (π : Fˣ)
    (ψ : LocalAddCharData F) (s : ℂ) (hu : Unram χ) :
    (principal χ m π ψ s).roots =
      (pivots (residueCard F) ((χ π : ℂ) * (residueCard F : ℂ) ^ (-(m : ℂ)/2)) (m+1)
        : Multiset ℂ) := by
  simp only [principal,line,if_pos hu]
  rw [singleton_sum, pivots_list]
  congr 2
  funext i
  rw [Nat.add_sub_cancel, mul_left_comm,
    ← Complex.cpow_natCast, ← Complex.cpow_add _ _ (residue_ne_zero F)]
  congr 2
  rw [Nat.cast_sub (Nat.le_of_lt_succ i.isLt), weight]
  ring

theorem principal_ne (χ : ContinuousQuasiChar F) (m : ℕ) (π : Fˣ)
    (ψ : LocalAddCharData F) (s : ℂ) :
    0 ∉ (principal χ m π ψ s).roots ∧ 0 ∉ (principal χ m π ψ s).dual := by
  by_cases hu : Unram χ
  · simp only [principal,line,if_pos hu,singleton_sum,Multiset.mem_coe,List.mem_ofFn]
    constructor <;> rintro ⟨i,h⟩ <;>
      exact mul_ne_zero (χ π).ne_zero
        (Complex.cpow_ne_zero_iff.mpr (.inl (residue_ne_zero F))) h
  · simp [principal,line,hu]

/-- `χ ∘ det` has the full product of the shifted Euler and epsilon factors.
The zeta integral gives the reverse divisor bound, even with multiplicities. -/
theorem determinant (χ : ContinuousQuasiChar F) (m : ℕ) (π : Fˣ)
    (hπ : ord F (π : F) = 1) (ψ : LocalAddCharData F) (s : ℂ) :
    datum (detN χ (m+1)) ψ s = principal χ m π ψ s := by
  have h := flags_induction _ (line_irr _) (trivial_part (m := m)) χ π hπ ψ s
  apply h.gamma.eq_of_roots (point_ne _) (principal_ne χ m π ψ s).2
  have hp := h.primal
  by_cases hu : Unram χ
  · have hZ := constant_shell_test (detN χ (m+1)) (line_irr _) (det_smooth _ _) _ (det_coefficient _ _)
      (fun k => (χ π : ℂ) ^ k) (fun k g hg => unram_pow χ hu π hπ k _ hg.2) ψ s
    simp only [mul_assoc,← mul_pow] at hZ
    simp only [hermite_series] at hZ
    have h0 := (principal_ne χ m π ψ s).1
    rw [principal_roots χ m π ψ s hu] at h0 hp ⊢
    exact rows_lower_bound hp h0 hZ
  · have hr : (principal χ m π ψ s).roots = 0 := by simp [principal,line, hu]
    exact le_antisymm hp (hr.symm ▸ Multiset.zero_le _)

end
end GL3LLC.Full.LocalStandard

