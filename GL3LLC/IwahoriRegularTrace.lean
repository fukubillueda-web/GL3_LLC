import GL3LLC.IwahoriRegular
import GL3LLC.IwahoriDigitAction
import GL3LLC.IwahoriFixedEquality

/-!
# Trace representatives of regular characters

Each regular character is the trace character of a shift by the
negative of the layer. Its entire dual coset consists of such
shifts. Conversely any shift gives a regular character. This also
computes the Swan exponent of a supercuspidal containing it.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.IwahoriNormalizer

open GodementJacquet Section17IwahoriPowers IwahoriUnits IwahoriDigits
  CubicResidueData IwahoriTraceDual Section17Supercuspidal Section17ClassicalDepth

noncomputable section

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] (π : Fˣ) (hπ : ord F (π : F) = 1)
  (r : ℤ) (hr : 0 < r)
  (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1)

def traceRep (a : Coeff F) : Group3 F := diagUnit F a * (shift π ^ r)⁻¹

include hπ in
theorem traceRep_shift (a : Coeff F) : HasShift F (-r) (traceRep π r a) := by
  simpa only [zero_add,traceRep] using
    ((mem_I F _).mp (diagUnit_mem F a)).mul (shift_zpow_layer π hπ r).inv

theorem trace_coset_shift (s : ℤ) (B : Group3 F) (hb : HasShift F s B)
    (X : Mat F) (hx : InIwahoriPower F (s+1) (X - B.val)) :
    ∃ u : Group3 F, u.val = X ∧ HasShift F s u := by
  have hy := mul_mem F hb.2 hx
  rw [neg_add_cancel_left] at hy
  let v := oneAdd F 1 (by decide) _ hy
  have hv : v ∈ I F := U_le_I F _ _ (oneAdd_mem F _ _ _ hy)
  refine ⟨B * v, ?_,by simpa only [add_zero] using hb.mul ((mem_I F _).mp hv)⟩
  simp only [v,Units.val_mul,oneAdd_val,mul_add,mul_one,← mul_assoc,Units.mul_inv,one_mul,
    add_sub_cancel]

theorem traceRep_congr (a : Coeff F) (x : U F r hr) :
    InIwahoriPower F 1 ((traceRep π r a).val * (x.val.val - 1) -
      (diagUnit F a).val * diag F (digitHom π hπ r hr x).toAdd) := by
  have h := mul_mem F (traceRep_shift π hπ r a).1 (digitHom_spec π hπ r hr x)
  rw [neg_add_cancel_left,mul_sub,← mul_assoc,
    show (traceRep π r a).val * (shift π ^ r).val = (diagUnit F a).val by
      rw [← Units.val_mul,traceRep,inv_mul_cancel_right]] at h
  exact h

include hψ in
private theorem psi_congr {x y : F} (h : x - y ∈ lattice F 1) :
    ψ.character x = ψ.character y := by
  have ht := (ψ.trivialOnLattice_iff 1).mpr (by omega) _ h
  simpa only [sub_add_cancel,ht,one_mul] using
    (ContinuousAddChar.map_add_eq_mul ψ.character (x-y) y)

theorem gradedChar_trace (a : Coeff F) (x : U F r hr) :
    gradedChar π hπ r hr (basePsi F ψ hψ) a x =
      ψ.character ((traceRep π r a).val * (x.val.val - 1)).trace := by
  have h := trace_mem F (traceRep_congr π hπ r hr a x)
  rw [Matrix.trace_sub] at h
  rw [psi_congr ψ hψ h]
  apply Units.ext
  rw [gradedChar_apply]
  let d := (digitHom π hπ r hr x).toAdd
  change basePsi F ψ hψ ((fun i => (a i : ResidueField F)) ⬝ᵥ d) =
    (ψ.character (diag F (fun i => a i) * diag F d).trace : ℂ)
  simp only [diag,Matrix.diagonal_mul_diagonal,Matrix.trace_diagonal,dotProduct,Fin.sum_univ_three,
    AddChar.map_add_eq_mul,ContinuousAddChar.map_add_eq_mul,Units.val_mul]
  simp only [← Subring.coe_mul,← map_mul,basePsi_normalization F ψ hψ]

include hψ in
theorem trace_char_congr_iff (B C : Mat F) :
    (∀ x : U F r hr, ψ.character (B * (x.val.val - 1)).trace =
      ψ.character (C * (x.val.val - 1)).trace) ↔ InIwahoriPower F (1-r) (B-C) := by
  rw [← trace_dual F ψ hψ]
  have he (X : Mat F) : ψ.character (X * (B-C)).trace = 1 ↔
      ψ.character (B * X).trace = ψ.character (C * X).trace := by
    rw [Matrix.trace_mul_comm,sub_mul,Matrix.trace_sub]
    change ψ.character.toAddChar _ = 1 ↔ _
    rw [AddChar.map_sub_eq_div,div_eq_one]
    rfl
  constructor
  · intro h X hX
    apply (he X).mpr
    simpa only [oneAdd_val,add_sub_cancel_left] using h ⟨oneAdd F r hr X hX,oneAdd_mem F r hr X hX⟩
  · intro h x
    exact (he _).mp (h _ x.property)

theorem traceRep_iff (a : Coeff F) (X : Mat F) :
    (∀ x : U F r hr, gradedChar π hπ r hr (basePsi F ψ hψ) a x =
      ψ.character (X * (x.val.val - 1)).trace) ↔
        InIwahoriPower F (1-r) (X - (traceRep π r a).val) := by
  rw [← trace_char_congr_iff r hr ψ hψ]
  exact forall_congr' fun x => by rw [gradedChar_trace,eq_comm]

theorem regular_coset_shift (a : Coeff F) (X : Mat F)
    (hx : ∀ x : U F r hr, gradedChar π hπ r hr (basePsi F ψ hψ) a x =
      ψ.character (X * (x.val.val - 1)).trace) :
    ∃ u : Group3 F, u.val = X ∧ HasShift F (-r) u := by
  apply trace_coset_shift _ _ (traceRep_shift π hπ r a) X
  rw [add_comm,← sub_eq_add_neg]
  exact (traceRep_iff π hπ r hr ψ hψ a X).mp hx

theorem shift_regular (B : Group3 F) (hb : HasShift F (-r) B) :
    ∃ a : Coeff F, ∀ x : U F r hr, gradedChar π hπ r hr (basePsi F ψ hψ) a x =
      ψ.character (B.val * (x.val.val - 1)).trace := by
  let g := B * shift π ^ r
  have hg : g ∈ I F := (mem_I F g).mpr (by
    simpa only [neg_add_cancel] using hb.mul (shift_zpow_layer π hπ r))
  obtain ⟨a,ha⟩ := (exists_unique_diagUnit F g hg).exists
  have he := mul_mem F ((mem_I F _).mp (diagUnit_mem F a)).1 ((mem_U F 1 _ _).mp ha)
  rw [zero_add,mul_sub,← Units.val_mul,mul_inv_cancel_left,mul_one] at he
  have h := mul_mem F he (shift_zpow_layer π hπ r).2
  rw [sub_mul,← Units.val_mul,show g * (shift π ^ r)⁻¹ = B from mul_inv_cancel_right _ _] at h
  exact ⟨a,(traceRep_iff π hπ r hr ψ hψ a B.val).mpr h⟩

theorem swan_of_regular {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (Group3 F) V) (hρ : IsSupercuspidal ρ) (m : ℕ) (hm : 0 < m)
    (a : Coeff F) (v : V) (hv : v ≠ 0)
    (heig : ∀ x : U F (m:ℤ) (by exact_mod_cast hm),
      ρ x.val v = (gradedChar π hπ (m:ℤ) (by exact_mod_cast hm) (basePsi F ψ hψ) a x : ℂ) • v) :
    swanConductor F ρ = m := by
  refine IwahoriFixedEquality.swan_eq F ρ hρ ψ hψ m m hm le_rfl (by omega)
    _ (traceRep_shift π hπ (m:ℤ) a) v hv ?_
  intro g hg
  simpa only [gradedChar_trace] using heig ⟨g,hg⟩

end
end GL3LLC.IwahoriNormalizer
