import GL3LLC.LocalUnramGodement
import GL3LLC.CloseFieldData
import GL3LLC.LocalUnramInduction
import GL3LLC.LocalUnramCharacters

/-!
# The actual filtered ring O_L / p_L^M

Construct the truncated valuation, its divisibility and counting laws,
and the order-three action used in the transverse determinant sum.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.LocalUnram.DVR

noncomputable section
open scoped Classical

variable (L : Type) [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] (M : ℕ)

abbrev red : ringOfIntegers L →+* R L M := Ideal.Quotient.mk _

def lift (x : R L M) : ringOfIntegers L := (Ideal.Quotient.mk_surjective x).choose

@[simp] theorem red_lift (x : R L M) : red L M (lift L M x) = x :=
  (Ideal.Quotient.mk_surjective x).choose_spec

theorem red_eq (a b : ringOfIntegers L) :
    red L M a = red L M b ↔ (a:L)-b ∈ lattice L (M:ℤ) :=
  CloseFields.reduce_eq_iff L M a b

def depth (x : R L M) : ℕ :=
  Nat.findGreatest (fun n : ℕ => (lift L M x:L) ∈ lattice L (n:ℤ)) M

theorem bounded (x : R L M) : depth L M x ≤ M := Nat.findGreatest_le _

theorem mem (x : R L M) : (lift L M x:L) ∈ lattice L (depth L M x : ℤ) := by
  exact Nat.findGreatest_spec (P := fun n : ℕ => (lift L M x:L) ∈ lattice L (n:ℤ))
    (Nat.zero_le M) ((mem_lattice_zero_iff L).mpr (lift L M x).property)

theorem le_depth (a : ringOfIntegers L) (n : ℕ) :
    n ≤ depth L M (red L M a) ↔ n ≤ M ∧ (a:L) ∈ lattice L (n:ℤ) := by
  have hx := (red_eq L M _ _).mp (red_lift L M (red L M a))
  constructor
  · intro h
    have hn := h.trans (bounded L M _)
    have h₁ := lattice_antitone L (show (n:ℤ) ≤ M by omega) hx
    have h₂ := lattice_antitone L (show (n:ℤ) ≤ depth L M (red L M a) by omega)
      (mem L M (red L M a))
    exact ⟨hn, by simpa using sub_mem_lattice L h₂ h₁⟩
  · rintro ⟨hn,ha⟩
    apply Nat.le_findGreatest hn
    simpa using add_mem_lattice L
      (lattice_antitone L (show (n:ℤ) ≤ M by omega) hx) ha

theorem depth_lift (x : R L M) (n : ℕ) :
    n ≤ depth L M x ↔ n ≤ M ∧ (lift L M x:L) ∈ lattice L (n:ℤ) := by
  simpa only [red_lift] using le_depth L M (lift L M x) n

theorem depth_zero {x : R L M} (h : M ≤ depth L M x) : x = 0 := by
  have hx := ((depth_lift L M x M).mp h).2
  calc
    x = red L M (lift L M x) := (red_lift L M x).symm
    _ = red L M 0 := (red_eq L M _ _).mpr (by simpa using hx)
    _ = 0 := map_zero _

theorem depth_add (x y : R L M) : min (depth L M x) (depth L M y) ≤ depth L M (x+y) := by
  have h : x+y = red L M (lift L M x + lift L M y) := by simp
  rw [h, le_depth]
  refine ⟨(min_le_left _ _).trans (bounded L M x), ?_⟩
  exact add_mem_lattice L (lattice_antitone L (by omega) (mem L M x))
    (lattice_antitone L (by omega) (mem L M y))

theorem depth_mul (x y : R L M) :
    min M (depth L M x + depth L M y) ≤ depth L M (x*y) := by
  have h : x*y = red L M (lift L M x * lift L M y) := by simp
  rw [h, le_depth]
  exact ⟨min_le_left _ _, lattice_antitone L (by omega)
    (mul_mem_lattice L (mem L M x) (mem L M y))⟩

theorem depth_neg (x : R L M) : depth L M (-x) = depth L M x := by
  have hn (y : R L M) : depth L M y ≤ depth L M (-y) := by
    have h : -y = red L M (-lift L M y) := by simp
    rw [h, le_depth]
    exact ⟨bounded L M y, (lattice L _).neg_mem (mem L M y)⟩
  exact le_antisymm (by simpa using hn (-x)) (hn x)

theorem divide (x z : R L M) (i : ℕ) (h : depth L M x + i ≤ depth L M z) :
    ∃ u, x*u = z ∧ i ≤ depth L M u := by
  have hz := bounded L M z
  by_cases hM : M ≤ depth L M x
  · exact ⟨0,by rw [mul_zero, depth_zero L M (x := z) (by omega)], by omega⟩
  have ho : ord L (lift L M x:L) = ((depth L M x:ℤ):WithTop ℤ) := by
    have lo := (mem_lattice L).mp (mem L M x)
    have hi : ¬ (lift L M x:L) ∈ lattice L ((depth L M x + 1:ℕ):ℤ) := by
      intro hv
      have := (depth_lift L M x (depth L M x + 1)).mpr ⟨by omega,hv⟩
      omega
    rw [mem_lattice] at hi
    obtain ⟨n,hn⟩ := WithTop.ne_top_iff_exists.mp
      (show ord L (lift L M x:L) ≠ ⊤ from fun e => hi (e.symm ▸ le_top))
    rw [← hn, WithTop.coe_le_coe] at hi lo
    rw [← hn, show n = (depth L M x:ℤ) by omega]
  have hx : (lift L M x:L) ≠ 0 := (ord_ne_top_iff L).mp (by rw [ho]; exact WithTop.coe_ne_top)
  have hu : (lift L M z:L) / (lift L M x:L) ∈ lattice L (i:ℤ) := by
    rw [div_mem_lattice_iff L _ _ _ _ ho]
    exact lattice_antitone L (by omega) (mem L M z)
  let w : ringOfIntegers L := ⟨_,(mem_lattice_zero_iff L).mp
    (lattice_antitone L (by omega) hu)⟩
  have he : lift L M x * w = lift L M z := Subtype.ext (mul_div_cancel₀ _ hx)
  refine ⟨red L M w,?_,(le_depth L M w i).mpr ⟨by omega,hu⟩⟩
  calc
    _ = red L M (lift L M x * w) := by rw [map_mul,red_lift]
    _ = _ := by rw [he,red_lift]

@[reducible] def ringFintype : Fintype (R L M) := by
  letI : Finite (IsLocalRing.ResidueField (ringOfIntegers L)) := by
    letI := residueFieldFintype L
    exact inferInstanceAs (Finite (ResidueField L))
  letI : Finite (R L M) := IsLocalRing.finite_quotient_iff.mpr ⟨M, le_rfl⟩
  exact Fintype.ofFinite _

theorem count (i : ℕ) (hi : i ≤ M) :
    letI := ringFintype L M
    (Finset.univ.filter fun x => i ≤ depth L M x).card = residueCard L ^ (M-i) := by
  letI := ringFintype L M
  have h : (i:ℤ) ≤ M := by omega
  let f (x : {x : R L M // i ≤ depth L M x}) :=
    latticeQuotientMk L h ⟨(lift L M x.val:L), ((depth_lift L M _ i).mp x.property).2⟩
  have hf : Function.Bijective f := by
    constructor
    · intro x y e
      unfold f at e
      rw [latticeQuotientMk_eq_mk_iff_congruentAtDepth,
        congruentAtDepth_iff_sub_mem_lattice] at e
      have he := (red_eq L M (lift L M x.val) (lift L M y.val)).mpr e
      exact Subtype.ext (by simpa only [red_lift] using he)
    · intro y
      obtain ⟨a,rfl⟩ := latticeQuotientMk_surjective L h y
      let u : ringOfIntegers L := ⟨(a:L),(mem_lattice_zero_iff L).mp
        (lattice_antitone L (by omega) a.property)⟩
      refine ⟨⟨red L M u,(le_depth L M u i).mpr ⟨hi,a.property⟩⟩,?_⟩
      unfold f
      rw [latticeQuotientMk_eq_mk_iff_congruentAtDepth, congruentAtDepth_iff_sub_mem_lattice]
      exact (red_eq L M (lift L M (red L M u)) u).mp (red_lift L M _)
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
    Nat.card_congr (Equiv.ofBijective _ hf), latticeQuotient_card L h]
  congr 1
  omega

end

noncomputable section

open scoped Classical

variable (F L : Type) [Field F] [Field L]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra F L] [ValuativeExtension F L] [Module.Finite F L]
  (M : ℕ) (g : L ≃ₐ[F] L)

def integralAction : ringOfIntegers L →+* ringOfIntegers L where
  toFun x := ⟨g (x:L), by
    rw [← mem_lattice_zero_iff, mem_lattice, ord_galoisConjugate F L]
    exact (mem_lattice L).mp ((mem_lattice_zero_iff L).mpr x.property)⟩
  map_one' := Subtype.ext (map_one g)
  map_zero' := Subtype.ext (map_zero g)
  map_add' x y := Subtype.ext (map_add g (x:L) (y:L))
  map_mul' x y := Subtype.ext (map_mul g (x:L) (y:L))

def action : R L M →+* R L M :=
  Ideal.Quotient.lift _ ((red L M).comp (integralAction F L g)) (by
    intro x hx
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    rw [LocalCorrectionCharacter.mem_maximalIdeal_pow_iff_mem_lattice, mem_lattice]
    change _ ≤ ord L (g (x:L))
    rw [ord_galoisConjugate F L]
    exact (mem_lattice L).mp
      ((LocalCorrectionCharacter.mem_maximalIdeal_pow_iff_mem_lattice L M x).mp hx))

theorem action_red (x : ringOfIntegers L) :
    action F L M g (red L M x) = red L M (integralAction F L g x) :=
  Ideal.Quotient.lift_mk _ _ _

theorem inverse_action (x : R L M) : action F L M g.symm (action F L M g x) = x := by
  obtain ⟨x,rfl⟩ := CloseFields.reduce_surjective L M x
  change action F L M g.symm (action F L M g (red L M x)) = red L M x
  rw [action_red, action_red]
  exact congrArg (red L M) (Subtype.ext (g.symm_apply_apply (x:L)))

def sigma : R L M ≃+* R L M where
  toFun := action F L M g
  invFun := action F L M g.symm
  left_inv := inverse_action F L M g
  right_inv := inverse_action F L M g.symm
  map_mul' := map_mul _
  map_add' := map_add _

theorem sigma_red (x : ringOfIntegers L) :
    sigma F L M g (red L M x) = red L M (integralAction F L g x) :=
  action_red F L M g x

theorem sigma_depth (x : R L M) : depth L M (sigma F L M g x) = depth L M x := by
  obtain ⟨x,rfl⟩ := CloseFields.reduce_surjective L M x
  change depth L M (sigma F L M g (red L M x)) = depth L M (red L M x)
  rw [sigma_red]
  apply le_antisymm
  · apply (le_depth L M _ _).mpr
    have h := (le_depth L M (integralAction F L g x) _).mp le_rfl
    rw [mem_lattice] at h ⊢
    change _ ∧ _ ≤ ord L (g (x:L)) at h
    rw [ord_galoisConjugate F L] at h
    exact h
  · apply (le_depth L M _ _).mpr
    have h := (le_depth L M x _).mp le_rfl
    rw [mem_lattice] at h ⊢
    change _ ∧ _ ≤ ord L (g (x:L))
    rw [ord_galoisConjugate F L]
    exact h

local instance fintypeR : Fintype (R L M) := ringFintype L M

def jet (hres : residueDegree F L = 3) : Jet (R L M) (residueCard F) M where
  v := depth L M
  vadd := depth_add L M
  vneg := depth_neg L M
  vmul := depth_mul L M
  zero := fun _ h => depth_zero L M h
  divide := divide L M
  card := by
    intro i hi
    have hc : residueCard L = residueCard F ^ 3 := by
      have h : Nat.card (ResidueField L) = Nat.card (ResidueField F) ^ residueDegree F L := by
        rw [residueDegree_eq_finrank_residueField]
        exact Module.natCard_eq_pow_finrank
      letI := residueFieldFintype L
      letI := residueFieldFintype F
      rw [hres] at h
      rwa [residueCard, residueCard, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    exact (count L M i hi).trans (by rw [hc, pow_mul])
  σ := sigma F L M g
  iso := sigma_depth F L M g

def integralBase (u : unitFiltration F (M-1)) : ringOfIntegers L :=
  ⟨algebraMap F L (u.val:F), by
    have h := unitFiltration_antitone F (Nat.zero_le _) u.property
    rw [unitFiltration_zero,mem_unitGroup_iff_ord_eq_zero] at h
    rw [← mem_lattice_zero_iff, mem_lattice, ord_algebraMap, h, smul_zero]
    simp⟩

def base (u : unitFiltration F (M-1)) : R L M := red L M (integralBase F L M u)

theorem fixed (u : unitFiltration F (M-1)) :
    sigma F L M g (base F L M u) = base F L M u := by
  rw [base, sigma_red]
  exact congrArg (red L M) (Subtype.ext (g.commutes (u.val:F)))

omit [Module.Finite F L] in
theorem base_depth (he : ramificationIndex F L = 1) (hm : 1 < M)
    (u : unitFiltration F (M-1)) : M ≤ depth L M (1-base F L M u)+1 := by
  suffices h : M-1 ≤ depth L M (1-base F L M u) by omega
  have hu : (u.val:F) - 1 ∈ lattice F ((M-1:ℕ):ℤ) := by
    have hx := (positiveUnitDisplacement F (show 0 < M-1 by omega) u).property
    exact hx
  rw [base, ← map_one (red L M), ← map_sub, le_depth]
  refine ⟨by omega,?_⟩
  change (1:L) - algebraMap F L (u.val:F) ∈ _
  rw [← neg_sub, neg_mem_iff, ← map_one (algebraMap F L), ← map_sub,
    mem_lattice, ord_algebraMap, he, one_nsmul]
  exact (mem_lattice F).mp hu

variable [IsGalois F L]

theorem trace_one (hdeg : Module.finrank F L = 3) (hres : residueDegree F L = 3)
    (he : ramificationIndex F L = 1) (hg : g ≠ 1) :
    ∃ w, (jet F L M g hres).tr w = 1 := by
  have hc : Nat.card (L ≃ₐ[F] L) = 3 := (IsGalois.card_aut_eq_finrank F L).trans hdeg
  have hg₃ : g^3 = 1 := by rw [← hc]; exact pow_card_eq_one'
  have hg₂ : g*g ≠ 1 := by
    intro e
    rw [pow_succ,pow_two,e,one_mul] at hg₃
    exact hg hg₃
  have hh : g ≠ g*g := by
    intro e
    exact hg (mul_left_cancel (e.symm.trans (mul_one _).symm))
  have hall : (Finset.univ : Finset (L ≃ₐ[F] L)) = {1,g,g*g} := by
    symm
    apply Finset.eq_univ_of_card
    rw [← Nat.card_eq_fintype_card, hc]
    simp [hg.symm,hg₂.symm,hh]
  obtain ⟨w,hw⟩ := integralTrace_surjective F L he 1
  have ht : Algebra.trace F L (w:L) = 1 := by
    rw [← trace_apply, ← coe_integralTrace, hw]
    rfl
  have hs := trace_eq_sum_automorphisms (K := F) (w:L)
  rw [ht,map_one,hall] at hs
  have heq : w + integralAction F L g w + integralAction F L g (integralAction F L g w) = 1 := by
    apply Subtype.ext
    change (w:L) + g (w:L) + g (g (w:L)) = 1
    simpa [hg.symm,hg₂.symm,hh,AlgEquiv.mul_apply,add_assoc] using hs.symm
  refine ⟨red L M w,?_⟩
  change red L M w + sigma F L M g (red L M w) +
    sigma F L M g (sigma F L M g (red L M w)) = 1
  rw [sigma_red, sigma_red, ← map_add, ← map_add, heq, map_one]

/-- The finite filtered cubic ring with precisely the base units used
by the high-twist branch. The field trace supplies the trace-one element. -/
def window (hdeg : Module.finrank F L = 3) (hres : residueDegree F L = 3)
    (he : ramificationIndex F L = 1) (hg : g ≠ 1) (hm : 1 < M) (η : R L M →* ℂ) :
    Window (residueCard F) M (unitFiltration F (M-1)) where
  S := R L M
  J := jet F L M g hres
  ν := η
  base := base F L M
  base_fixed := fixed F L M g
  base_depth := base_depth F L M he hm
  trace_one := trace_one F L M g hdeg hres he hg

end
end GL3LLC.LocalUnram.DVR
