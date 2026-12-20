import GL3LLC.IwahoriInductionIntegral

/-!
# The central Godement–Jacquet factor as a finite normalizer sum

Apply the functional equation at one half to each inducing coefficient.
Taking the diagonal sum over a basis gives the trace version, indexed by
any choice of representatives or by the finite quotient itself.
-/

open LanglandsFirstMainLemma MeasureTheory

namespace GL3LLC.IwahoriInduction

open GodementJacquet IwahoriNormalizer Section17IwahoriPowers IwahoriUnits IwahoriTopology
  IwahoriCosetIntegral Section17Supercuspidal Section17ClassicalDepth VectorInduction

noncomputable section

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {W : Type} [AddCommGroup W] [Module ℂ W]

open AutomorphicVolumePower

variable (Λ : Representation ℂ (K F) W) (ν : LocalQuasiCharData F)
  (S : ℕ) (hs : 0 < S) (hd : 3 * (ν.conductor - 1) ≤ S)
  (hΛ : ∀ k : K F, k.val ∈ U F ((S : ℤ) + 1) (by positivity) → ∀ w, Λ k w = w)
  (hρ : IsSupercuspidal (rep (K F) Λ)) (hsw : swanConductor F (indTwist Λ ν) = S)
  (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1) (π : Fˣ) (hπ : ord F (π : F) = 1)
  {ι : Type} [Fintype ι] (a : ι → I F)
  (hsep : ∀ i j, (a i).val⁻¹ * (a j).val ∈ U F ((S : ℤ) + 1) (by positivity) → i = j)
  (hcover : ∀ g ∈ I F, ∃ i, (a i).val⁻¹ * g ∈ U F ((S : ℤ) + 1) (by positivity))

private theorem volume_half (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (S : ℕ) :
    vol F ((S : ℤ) + 1) * (residueCard F : ℂ) ^ ((S : ℂ) * (2 - 1 / 2)) =
      (residueCard F : ℂ) ^ (-3 * ((S : ℂ) + 1) / 2) := by
  have hq : (residueCard F : ℂ) ≠ 0 := by
    letI := residueFieldFintype F
    exact Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := ResidueField F))
  rw [vol, ← Complex.cpow_add _ _ hq, Int.cast_add, Int.cast_natCast, Int.cast_one]
  congr 1
  ring

include hs hd hΛ hρ hsw hψ hsep hcover in
/-- The functional equation for an arbitrary coefficient on the inducing
space. The Haar volume of each multiplicative coset cancels. -/
theorem central_mul_coeff (v : W) (p : Module.Dual ℂ W) :
    (central F (indTwist Λ ν) ψ : ℂ) * p v =
      (residueCard F : ℂ) ^ (-3 * ((S : ℂ) + 1) / 2) *
        ∑ i, coeffTerm ψ π hπ Λ ν S v p (a i) := by
  letI : MeasurableSpace (Mat F) := borel _
  letI : BorelSpace (Mat F) := ⟨rfl⟩
  letI : MeasurableSpace (Group3 F) := borel _
  letI : BorelSpace (Group3 F) := ⟨rfl⟩
  obtain ⟨μ, dg, hμ, hdg, hdual, hfe⟩ :=
    functional_equation F (indTwist Λ ν) (supercuspidal_twist F _ hρ ν) ψ hψ
  obtain ⟨h0, hi, he⟩ := shell_primal ψ π hπ Λ ν S hs hd hΛ hρ hsw v p dg
  obtain ⟨hS, hi', he'⟩ := shell_dual ψ hψ π hπ Λ ν S hs hd hΛ v p dg μ hdual a hsep hcover
  have h := hfe _ _ (shellTest_schwartz ψ hψ S) (matrixCoeff_isCoefficient Λ ν S hd hΛ v p)
    0 (S : ℤ) h0 hS hi hi' (1 / 2)
  rw [he, he', Int.cast_zero, zero_mul, Complex.cpow_zero, mul_one, Int.cast_natCast,
    epsilon, EpsilonPower.power_half, mul_one] at h
  let J := U F ((S : ℤ) + 1) (by positivity)
  have hne : (dg.real (J : Set (Group3 F)) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (measureReal_U_ne_zero F dg _ _)
  apply mul_left_cancel₀ hne
  rw [← volume_half F S]
  calc
    _ = (central F (indTwist Λ ν) ψ : ℂ) * ((dg.real (J : Set (Group3 F)) : ℂ) * p v) := by ring
    _ = _ := by rw [← h]; ring

include hs hd hΛ hρ hsw hψ hsep hcover in
theorem central_coeff (v : W) (p : Module.Dual ℂ W) (hn : p v = 1) :
    (central F (indTwist Λ ν) ψ : ℂ) =
      (residueCard F : ℂ) ^ (-3 * ((S : ℂ) + 1) / 2) *
        ∑ i, coeffTerm ψ π hπ Λ ν S v p (a i) := by
  simpa only [hn, mul_one] using
    central_mul_coeff Λ ν S hs hd hΛ hρ hsw ψ hψ π hπ a hsep hcover v p

/-- The summand uses the inverse action, evaluated at a⁻¹Π^S, and the
inverse determinant twist at Π^(−S)a. -/
def traceTerm (u : I F) : ℂ :=
  let k := shifted π hπ S u
  (ψ.character k.val.val.trace : ℂ) * LinearMap.trace ℂ W (Λ k⁻¹) *
    (ν.character (Matrix.GeneralLinearGroup.det k.val) : ℂ)⁻¹

theorem traceTerm_eq (b : Module.Basis (Fin (Module.finrank ℂ W)) ℂ W) (u : I F) :
    traceTerm Λ ν S ψ π hπ u =
      ∑ j, coeffTerm ψ π hπ Λ ν S (b j) (b.coord j) u := by
  simp only [traceTerm, coeffTerm, LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace,
    Matrix.diag_apply, LinearMap.toMatrix_apply, Module.Basis.coord_apply, Finset.mul_sum,
    Finset.sum_mul]

variable [FiniteDimensional ℂ W]

include hs hd hΛ hψ in
theorem traceTerm_congr (u u' : I F)
    (he : u.val⁻¹ * u'.val ∈ U F ((S : ℤ) + 1) (by positivity)) :
    traceTerm Λ ν S ψ π hπ u = traceTerm Λ ν S ψ π hπ u' := by
  let b := Module.finBasis ℂ W
  rw [traceTerm_eq _ _ _ _ _ _ b, traceTerm_eq _ _ _ _ _ _ b]
  exact Finset.sum_congr rfl fun j _ =>
    coeffTerm_congr ψ hψ π hπ Λ ν S hs hd hΛ (b j) (b.coord j) u u' he

include hs hd hΛ hρ hsw hψ hsep hcover in
/-- The finite sum of the appendix, for any transversal. -/
theorem central_trace [Nontrivial W] :
    (central F (indTwist Λ ν) ψ : ℂ) =
      (residueCard F : ℂ) ^ (-3 * ((S : ℂ) + 1) / 2) / (Module.finrank ℂ W : ℂ) *
        ∑ i, traceTerm Λ ν S ψ π hπ (a i) := by
  let b := Module.finBasis ℂ W
  have hdim : (Module.finrank ℂ W : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  rw [div_mul_eq_mul_div, eq_div_iff hdim]
  have he (j) : b.coord j (b j) = 1 := by simp [Module.Basis.coord_apply]
  simp_rw [traceTerm_eq Λ ν S ψ π hπ b]
  rw [Finset.sum_comm, Finset.mul_sum]
  simp_rw [← central_coeff Λ ν S hs hd hΛ hρ hsw ψ hψ π hπ a hsep hcover _ _ (he _)]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]

/-- The actual finite quotient of I by the units of level S+1. -/
abbrev Cosets (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (S : ℕ) :=
  I F ⧸ (U F ((S : ℤ) + 1) (by positivity)).subgroupOf (I F)

abbrev cosetFintype (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (S : ℕ) : Fintype (Cosets F S) := by
  letI := residueFieldFintype F
  have hq : 1 < residueCard F := Fintype.one_lt_card (α := ResidueField F)
  have h := index_U F S
  rw [Subgroup.relIndex, Subgroup.index_eq_card] at h
  have hfin : Nat.card (Cosets F S) ≠ 0 := by
    unfold Cosets
    rw [h]
    exact mul_ne_zero (pow_ne_zero _ (Nat.sub_pos_of_lt hq).ne')
      (pow_ne_zero _ (zero_lt_one.trans hq).ne')
  letI : Finite (Cosets F S) := Nat.finite_of_card_ne_zero hfin
  exact Fintype.ofFinite _

theorem cosets_sep (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (S : ℕ) (i j : Cosets F S)
    (h : i.out.val⁻¹ * j.out.val ∈ U F ((S : ℤ) + 1) (by positivity)) :
    i = j := by
  have he : (QuotientGroup.mk i.out : Cosets F S) = QuotientGroup.mk j.out :=
    QuotientGroup.eq.mpr h
  exact i.out_eq.symm.trans (he.trans j.out_eq)

theorem cosets_cover (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (S : ℕ) (g : Group3 F) (hg : g ∈ I F) :
    ∃ i : Cosets F S, i.out.val⁻¹ * g ∈ U F ((S : ℤ) + 1) (by positivity) := by
  let k : I F := ⟨g,hg⟩
  let i : Cosets F S := QuotientGroup.mk k
  have he : (QuotientGroup.mk i.out : Cosets F S) = QuotientGroup.mk k := i.out_eq
  have h := QuotientGroup.eq.mp he
  exact ⟨i, h⟩

include hs hd hΛ hρ hsw hψ in
theorem central_trace_quotient [Nontrivial W] :
    letI := cosetFintype F S
    (central F (indTwist Λ ν) ψ : ℂ) =
      (residueCard F : ℂ) ^ (-3 * ((S : ℂ) + 1) / 2) / (Module.finrank ℂ W : ℂ) *
        ∑ i : Cosets F S, traceTerm Λ ν S ψ π hπ i.out := by
  letI := cosetFintype F S
  exact central_trace Λ ν S hs hd hΛ hρ hsw ψ hψ π hπ
    (fun i : Cosets F S => i.out) (cosets_sep F S) (cosets_cover F S)

end
end GL3LLC.IwahoriInduction
