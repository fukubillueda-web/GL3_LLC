import GL3LLC.ManuscriptCenteredBlocks

/-!
# Uniqueness of the blocks by four ranks

For Lemma 18.1 (GL3_local.tex, lines 4016–4020), take the irreducible
factor being counted as degree zero in its twist orbit. The target of
each composition then specifies which isotypic multiplicity to measure
in the image of the relevant power of monodromy.

The computation starts from two realizations. Its inputs are the
coordinate identities for the Weil action and monodromy in `Realizes`.
No decomposition theorem is needed to compare them.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.Full.GeneralBlocks.Manuscript

open LocalWeil
noncomputable section

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]


open scoped Classical

/-- Isomorphism of the actual Weil factors, in the convention of `Equivalent`. -/
def sameFactor (U V : FDRep ℂ (W F)) : Prop :=
  ∃ T : U ≃ₗ[ℂ] V, ∀ (g : W F) (v : U), T (U.ρ g v) = V.ρ g (T v)

def weilMaps (U V : FDRep ℂ (W F)) : Submodule ℂ (U →ₗ[ℂ] V) where
  carrier := {f | ∀ (g : W F) (x : U), f (U.ρ g x) = V.ρ g (f x)}
  zero_mem' := by intro g x; simp
  add_mem' := by intro f k hf hk g x; simp [hf g x,hk g x]
  smul_mem' := by intro a f hf g x; simp [hf g x]

variable {U V : FDRep ℂ (W F)}

private theorem equiv_of_map (hu : LocalWeil.Irreducible F U)
    (hv : LocalWeil.Irreducible F V) (f : U →ₗ[ℂ] V)
    (hf : f ∈ weilMaps U V) (hn : f ≠ 0) : sameFactor U V := by
  have hs (g : W F) (x : U) (hx : x ∈ f.ker) : U.ρ g x ∈ f.ker := by
    rw [LinearMap.mem_ker, hf g x, LinearMap.mem_ker.mp hx, map_zero]
  have ht (g : W F) (y : V) (hy : y ∈ f.range) : V.ρ g y ∈ f.range := by
    obtain ⟨x,rfl⟩ := hy
    exact ⟨U.ρ g x, hf g x⟩
  have hi := LinearMap.ker_eq_bot.mp ((hu.1 _ hs).resolve_right
    (fun h => hn (LinearMap.ker_eq_top.mp h)))
  have ho := LinearMap.range_eq_top.mp ((hv.1 _ ht).resolve_left
    (fun h => hn (LinearMap.range_eq_bot.mp h)))
  exact ⟨LinearEquiv.ofBijective f ⟨hi,ho⟩,hf⟩

/-- Schur's lemma in dimensions zero and one, proved using the kernel,
the image, and the eigenspace proof of the scalar commutant. -/
theorem weilMaps_dim (hu : LocalWeil.Irreducible F U)
    (hv : LocalWeil.Irreducible F V) :
    Module.finrank ℂ (weilMaps U V) = if sameFactor U V then 1 else 0 := by
  by_cases hi : sameFactor U V
  · rw [if_pos hi]
    obtain ⟨T,hT⟩ := hi
    letI := Module.nontrivial_of_finrank_pos hu.2
    have hn : T.toLinearMap ≠ 0 := by
      obtain ⟨x,hx⟩ := exists_ne (0 : U)
      intro h
      exact hx (T.injective ((DFunLike.congr_fun h x).trans (map_zero T).symm))
    have he : weilMaps U V = Submodule.span ℂ {T.toLinearMap} := by
      apply le_antisymm
      · intro f hf
        let L := T.symm.toLinearMap.comp f
        have hL (g : W F) : L * U.ρ g = U.ρ g * L := by
          apply LinearMap.ext
          intro x
          apply T.injective
          change T (T.symm (f (U.ρ g x))) = T (U.ρ g (T.symm (f x)))
          rw [hT,T.apply_symm_apply,T.apply_symm_apply,hf]
        obtain ⟨a,ha⟩ := CyclicRestriction.scalar_of_commuting U hu.1 L hL
        apply Submodule.mem_span_singleton.mpr
        refine ⟨a,?_⟩
        apply LinearMap.ext
        intro x
        have h := DFunLike.congr_fun ha x
        change T.symm (f x) = a • x at h
        change a • T x = f x
        rw [← map_smul,← h,T.apply_symm_apply]
      · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hT)
    rw [he,finrank_span_singleton hn]
  · rw [if_neg hi]
    have hb : weilMaps U V = ⊥ := by
      apply bot_unique
      intro f hf
      exact (show f = 0 from by
        by_contra h
        exact hi (equiv_of_map hu hv f hf h))
    rw [hb]
    simp

/-- The exponent j in the uncentered Weil summand. -/
abbrev atDegree (U : FDRep ℂ (W F)) (j : ℕ) :=
  MonomialInduction.twist U (normPower F j)

theorem sameFactor_atDegree (j : ℕ) :
    sameFactor (atDegree U j) (atDegree V j) ↔ sameFactor U V := by
  constructor
  · rintro ⟨T,hT⟩
    let S : U ≃ₗ[ℂ] V := T
    refine ⟨S,fun g v => ?_⟩
    have h := hT g v
    change S ((normPower F j g : ℂ) • U.ρ g v) =
      (normPower F j g : ℂ) • V.ρ g (S v) at h
    rw [map_smul] at h
    exact smul_right_injective _ (normPower F j g).ne_zero h
  · rintro ⟨T,hT⟩
    refine ⟨T,fun g v => ?_⟩
    change T ((normPower F j g : ℂ) • U.ρ g v) =
      (normPower F j g : ℂ) • V.ρ g (T v)
    rw [map_smul,hT]

variable {D : Parameter F} {A : Family F}

/-- Intrinsic multiplicity rank at the target irreducible U of a chain
of r arrows. Its definition uses the image of the actual monodromy. -/
def imageMaps (D : Parameter F) (U : FDRep ℂ (W F)) (r : ℕ) :
    Submodule ℂ (U →ₗ[ℂ] D.rep) where
  carrier := {f | f ∈ weilMaps U D.rep ∧ ∀ x, f x ∈ LinearMap.range (D.N ^ r)}
  zero_mem' := ⟨(weilMaps U D.rep).zero_mem,fun _ => Submodule.zero_mem _⟩
  add_mem' := by
    intro f k hf hk
    exact ⟨(weilMaps U D.rep).add_mem hf.1 hk.1,fun x => Submodule.add_mem _ (hf.2 x) (hk.2 x)⟩
  smul_mem' := by
    intro a f hf
    exact ⟨(weilMaps U D.rep).smul_mem a hf.1,fun x => Submodule.smul_mem _ a (hf.2 x)⟩

def rankAt (D : Parameter F) (U : FDRep ℂ (W F)) (r : ℕ) : ℕ :=
  Module.finrank ℂ (imageMaps D U r)

/-- In chain coordinates the image of Nʳ consists of exactly those
vectors whose components with index less than r are zero. -/
private theorem image_coordinates
    (T : D.rep ≃ₗ[ℂ] ((i : Fin (A.n+1)) → Fin (A.m i+1) → A.V i))
    (hz : ∀ v i, T (D.N v) i 0 = 0)
    (hn : ∀ v i (j : Fin (A.m i)), T (D.N v) i j.succ = T v i j.castSucc)
    (r : ℕ) (v : D.rep) :
    v ∈ LinearMap.range (D.N ^ r) ↔ ∀ i (j : Fin (A.m i+1)), j.val < r → T v i j = 0 := by
  induction r generalizing v with
  | zero =>
    constructor
    · intro _ i j h
      omega
    · intro _
      exact ⟨v,by rw [pow_zero,Module.End.one_apply]⟩
  | succ r ih =>
    rw [pow_succ']
    constructor
    · rintro ⟨x,rfl⟩ i j
      rw [Module.End.mul_apply]
      cases j using Fin.cases with
      | zero => exact fun _ => hz _ _
      | succ j =>
        intro hj
        rw [hn]
        exact (ih _).mp ⟨x,rfl⟩ i j.castSucc (Nat.lt_of_succ_lt_succ hj)
    · intro hv
      let y := T.symm (fun i j => Fin.lastCases (motive := fun _ => A.V i)
        0 (fun k => T v i k.succ) j)
      have hy : y ∈ LinearMap.range (D.N^r) := by
        apply (ih _).mpr
        intro i j
        unfold y
        rw [T.apply_symm_apply]
        cases j using Fin.lastCases with
        | last => intro _; rw [Fin.lastCases_last]
        | cast j =>
          intro hj
          rw [Fin.lastCases_castSucc]
          exact hv i j.succ (Nat.succ_lt_succ hj)
      obtain ⟨x,hx⟩ := hy
      refine ⟨x,?_⟩
      rw [Module.End.mul_apply,hx]
      apply T.injective
      funext i j
      cases j using Fin.cases with
      | zero => rw [hz,hv i 0 (by simp)]
      | succ j =>
        rw [hn]
        unfold y
        rw [T.apply_symm_apply,Fin.lastCases_castSucc]

private theorem rankAt_le {E : Parameter F} (h : D.Isomorphic E)
    (U : FDRep ℂ (W F)) (r : ℕ) : rankAt D U r ≤ rankAt E U r := by
  obtain ⟨T,hT,hN⟩ := h
  have hpow (n : ℕ) (v : D.rep) : T ((D.N ^ n) v) = (E.N ^ n) (T v) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',pow_succ',Module.End.mul_apply,Module.End.mul_apply,hN,ih]
  have hm (f : imageMaps D U r) : T.toLinearMap.comp f.val ∈ imageMaps E U r := by
    constructor
    · intro g x
      change T (f.val (U.ρ g x)) = E.rep.ρ g (T (f.val x))
      rw [f.property.1 g x,hT]
    · intro x
      obtain ⟨v,hv⟩ := f.property.2 x
      exact ⟨T v,(hpow r v).symm.trans (congrArg T hv)⟩
  let L : imageMaps D U r →ₗ[ℂ] imageMaps E U r :=
    { toFun := fun f => ⟨T.toLinearMap.comp f.val,hm f⟩
      map_add' := by
        intro f k
        apply Subtype.ext
        apply LinearMap.ext
        intro x
        exact map_add T (f.val x) (k.val x)
      map_smul' := by
        intro a f
        apply Subtype.ext
        apply LinearMap.ext
        intro x
        exact map_smul T a (f.val x) }
  apply LinearMap.finrank_le_finrank_of_injective (f := L)
  intro f k he
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  exact T.injective (DFunLike.congr_fun (congrArg Subtype.val he) x)

/-- L4020. A parameter isomorphism intertwines every power of
monodromy, preserving all the multiplicity ranks. -/
theorem rankAt_isomorphic {E : Parameter F} (h : D.Isomorphic E)
    (U : FDRep ℂ (W F)) (r : ℕ) : rankAt D U r = rankAt E U r :=
  le_antisymm (rankAt_le h U r) (rankAt_le h.symm U r)

private def slot (U V : FDRep ℂ (W F)) (r j : ℕ) : Submodule ℂ (U →ₗ[ℂ] V) :=
  if r ≤ j then weilMaps U (atDegree V j) else ⊥

private theorem mem_slot (f : U →ₗ[ℂ] V) (r j : ℕ) :
    f ∈ slot U V r j ↔ f ∈ weilMaps U (atDegree V j) ∧ (j < r → ∀ x, f x = 0) := by
  by_cases h : r ≤ j
  · rw [slot,if_pos h]
    exact ⟨fun hf => ⟨hf,fun h' => (h.not_gt h').elim⟩,fun hf => hf.1⟩
  · rw [slot,if_neg h,Submodule.mem_bot]
    constructor
    · rintro rfl
      exact ⟨Submodule.zero_mem _,fun _ _ => rfl⟩
    · exact fun hm => LinearMap.ext (hm.2 (lt_of_not_ge h))

/-- Each chain contributes one Hom space at each index at least r.
Coordinates below r contribute the zero space. -/
private theorem image_equiv (h : Realizes D A uncentered) (U : FDRep ℂ (W F)) (r : ℕ) :
    Nonempty (imageMaps D U r ≃ₗ[ℂ] ((i : Fin (A.n+1)) →
      (j : Fin (A.m i+1)) → slot U (A.V i) r j.val)) := by
  obtain ⟨T,ht,hz,hn⟩ := h
  let C (f : imageMaps D U r) (i : Fin (A.n+1)) (j : Fin (A.m i+1)) :
      U →ₗ[ℂ] A.V i :=
    { toFun := fun x => T (f.val x) i j
      map_add' := by intros; simp
      map_smul' := by intros; simp }
  have hm (f : imageMaps D U r) (i : Fin (A.n+1)) (j : Fin (A.m i+1)) :
      C f i j ∈ slot U (A.V i) r j.val := by
    rw [mem_slot]
    constructor
    · intro g x
      change T (f.val (U.ρ g x)) i j = _
      rw [f.property.1 g x]
      exact ht g _ i j
    · intro hj x
      exact (image_coordinates (A:=A) (D:=D) T hz hn r _).mp (f.property.2 x) i j hj
  let L : imageMaps D U r →ₗ[ℂ] ((i : Fin (A.n+1)) →
      (j : Fin (A.m i+1)) → slot U (A.V i) r j.val) :=
    { toFun := fun f i j => ⟨C f i j,hm f i j⟩
      map_add' := by
        intro f k
        funext i j
        apply Subtype.ext
        apply LinearMap.ext
        intro x
        change T (f.val x + k.val x) i j = T (f.val x) i j + T (k.val x) i j
        rw [map_add]; rfl
      map_smul' := by
        intro a f
        funext i j
        apply Subtype.ext
        apply LinearMap.ext
        intro x
        change T (a • f.val x) i j = a • T (f.val x) i j
        rw [map_smul]; rfl }
  refine ⟨LinearEquiv.ofBijective L ⟨?_,?_⟩⟩
  · intro f k hfk
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    apply T.injective
    funext i j
    exact DFunLike.congr_fun (congrArg Subtype.val (congrFun (congrFun hfk i) j)) x
  · intro y
    let f := T.symm.toLinearMap.comp
      (LinearMap.pi (fun i => LinearMap.pi (fun j => (y i j).val)))
    have hf (x : U) (i : Fin (A.n+1)) (j : Fin (A.m i+1)) :
        T (f x) i j = (y i j).val x := by
      change T (T.symm _) i j = _
      rw [T.apply_symm_apply]
      rfl
    have hmem : f ∈ imageMaps D U r := by
      constructor
      · intro g x
        apply T.injective
        funext i j
        rw [hf,ht,hf]
        exact ((mem_slot _ r j.val).mp (y i j).property).1 g x
      · intro x
        apply (image_coordinates (A:=A) (D:=D) T hz hn r _).mpr
        intro i j hj
        rw [hf]
        exact ((mem_slot _ r j.val).mp (y i j).property).2 hj x
    refine ⟨⟨f,hmem⟩,?_⟩
    funext i j
    exact Subtype.ext (LinearMap.ext fun x => hf x i j)

theorem rank_formula (h : Realizes D A uncentered)
    (hu : LocalWeil.Irreducible F U) (r : ℕ) :
    rankAt D U r = ∑ i, ∑ j : Fin (A.m i+1),
      if r ≤ j.val ∧ sameFactor U (atDegree (A.V i) j.val) then 1 else 0 := by
  obtain ⟨e⟩ := image_equiv h U r
  rw [rankAt,e.finrank_eq,Module.finrank_pi_fintype]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Module.finrank_pi_fintype]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : r ≤ j.val
  · rw [slot,if_pos hj]
    simp only [hj,true_and]
    exact weilMaps_dim hu (CubicWeil.irreducible_twist F (A.V i) (normPower F j.val) (A.irr i))
  · rw [slot,if_neg hj]
    simp [hj]

/-- The difference of successive image ranks at a fixed target counts
the blocks containing that target at the precise index r. -/
private theorem row_step (U V : FDRep ℂ (W F)) (m r : ℕ) :
    (∑ j : Fin (m+1), if r ≤ j.val ∧ sameFactor U (atDegree V j.val) then 1 else 0) =
      (∑ j : Fin (m+1), if r+1 ≤ j.val ∧ sameFactor U (atDegree V j.val) then 1 else 0) +
      if r ≤ m ∧ sameFactor U (atDegree V r) then 1 else 0 := by
  let c (j : Fin (m+1)) := if sameFactor U (atDegree V j.val) then 1 else 0
  have h (j : Fin (m+1)) :
      (if r ≤ j.val ∧ sameFactor U (atDegree V j.val) then 1 else 0) =
      (if r+1 ≤ j.val ∧ sameFactor U (atDegree V j.val) then 1 else 0) +
      if j.val = r then c j else 0 := by
    by_cases h : sameFactor U (atDegree V j.val)
    · simp only [h,and_true,c,if_true]; split_ifs <;> omega
    · simp [h,c]
  rw [Finset.sum_congr rfl (fun j _ => h j),Finset.sum_add_distrib]
  congr 1
  by_cases hm : r ≤ m
  · let k : Fin (m+1) := ⟨r,by omega⟩
    rw [Finset.sum_eq_single k]
    · simp [k,c,hm]
    · intro j _ hj
      exact if_neg (fun he => hj (Fin.ext he))
    · simp
  · have hn (j : Fin (m+1)) : j.val ≠ r := by omega
    simp [hn,hm]

def starts (A : Family F) (U : FDRep ℂ (W F)) (r : ℕ) : ℕ :=
  ∑ i, if r ≤ A.m i ∧ sameFactor U (A.V i) then 1 else 0

theorem rank_step (h : Realizes D A uncentered)
    (hu : LocalWeil.Irreducible F U) (r : ℕ) :
    rankAt D (atDegree U r) r = rankAt D (atDegree U r) (r+1) + starts A U r := by
  have hr : LocalWeil.Irreducible F (atDegree U r) :=
    CubicWeil.irreducible_twist F U _ hu
  rw [rank_formula h hr,rank_formula h hr,starts,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [row_step,sameFactor_atDegree]

def multiplicity (A : Family F) (U : FDRep ℂ (W F)) (r : ℕ) : ℕ :=
  ∑ i, if A.m i = r ∧ sameFactor U (A.V i) then 1 else 0

private theorem starts_step (A : Family F) (U : FDRep ℂ (W F)) (r : ℕ) :
    starts A U r = starts A U (r+1) + multiplicity A U r := by
  rw [starts,starts,multiplicity,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : sameFactor U (A.V i)
  · simp only [hi,and_true]; split_ifs <;> omega
  · simp [hi]

/-- L4016–4019. Take U as the origin in its twist orbit. These four
ranks are r₀,ᵣ, r₋₁,ᵣ, r₀,ᵣ₊₁ and r₋₁,ᵣ₊₁ in manuscript order.
The use of integer subtraction records the signed formula literally. -/
theorem four_ranks (h : Realizes D A uncentered)
    (hu : LocalWeil.Irreducible F U) (r : ℕ) :
    (multiplicity A U r : ℤ) =
      (rankAt D (atDegree U r) r : ℤ) - rankAt D (atDegree U r) (r+1)
      - rankAt D (atDegree U (r+1)) (r+1) + rankAt D (atDegree U (r+1)) (r+2) := by
  have h₀ := rank_step h hu r
  have h₁ := rank_step h hu (r+1)
  rw [show r+1+1 = r+2 by omega] at h₁
  have hs := starts_step A U r
  omega

/-- Index the fibers by isomorphism classes of irreducible factors.
No representative of a twist orbit is fixed. -/
private abbrev factor (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] := {U : FDRep ℂ (W F) // LocalWeil.Irreducible F U}

private theorem factor_symm (h : sameFactor U V) : sameFactor V U := by
  obtain ⟨T,hT⟩ := h
  refine ⟨T.symm,fun g x => ?_⟩
  apply T.injective
  rw [T.apply_symm_apply,hT,T.apply_symm_apply]

private def factorSetoid (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] : Setoid (factor F) where
  r U V := sameFactor U.val V.val
  iseqv := by
    refine ⟨fun U => ⟨LinearEquiv.refl ℂ _,fun _ _ => rfl⟩,fun h => factor_symm h,?_⟩
    rintro U V Z ⟨T,hT⟩ ⟨S,hS⟩
    refine ⟨T.trans S,fun g x => ?_⟩
    simp only [LinearEquiv.trans_apply,hT,hS]

private def blockLabel (A : Family F) (i : Fin (A.n+1)) :
    ℕ × Quotient (factorSetoid F) :=
  (A.m i,Quotient.mk _ ⟨A.V i,A.irr i⟩)

private theorem label_iff (A : Family F) (i : Fin (A.n+1)) (r : ℕ) (U : factor F) :
    blockLabel A i = (r,Quotient.mk _ U) ↔ A.m i = r ∧ sameFactor U.val (A.V i) := by
  rw [blockLabel,Prod.mk.injEq]
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · intro h
    exact factor_symm (Quotient.exact h)
  · intro h
    exact Quotient.sound (factor_symm h)

private theorem label_count (A : Family F) (r : ℕ) (U : factor F) :
    Fintype.card {i // blockLabel A i = (r,Quotient.mk _ U)} = multiplicity A U.val r := by
  rw [Fintype.card_subtype,multiplicity]
  simp only [label_iff,← Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one]

private theorem matching_labels {A B : Family F}
    (hm : ∀ (U : FDRep ℂ (W F)), LocalWeil.Irreducible F U →
      ∀ r, multiplicity A U r = multiplicity B U r) : Equivalent A B := by
  have hc (y : ℕ × Quotient (factorSetoid F)) :
      Fintype.card {i // blockLabel A i = y} = Fintype.card {i // blockLabel B i = y} := by
    obtain ⟨r,q⟩ := y
    induction q using Quotient.ind with
    | _ U => rw [label_count,label_count,hm U.val U.property r]
  let f (y : ℕ × Quotient (factorSetoid F)) := Fintype.equivOfCardEq (hc y)
  let e := (Equiv.sigmaFiberEquiv (blockLabel A)).symm.trans
    ((Equiv.sigmaCongrRight f).trans (Equiv.sigmaFiberEquiv (blockLabel B)))
  refine ⟨e,fun i => ?_⟩
  have he : blockLabel B (e i) = blockLabel A i :=
    (f (blockLabel A i) ⟨i,rfl⟩).property
  obtain ⟨hl,hU⟩ := (label_iff B (e i) (A.m i) ⟨A.V i,A.irr i⟩).mp he
  exact ⟨hl.symm,hU⟩

/-- The statement also holds when the two realizations are expressed
on different, isomorphic Weil–Deligne parameters. -/
theorem unique_isomorphic {D E : Parameter F} (he : D.Isomorphic E)
    (A B : Family F) (ha : Realizes D A uncentered) (hb : Realizes E B uncentered) :
    Equivalent A B := by
  apply matching_labels
  intro U hu r
  apply Int.ofNat_inj.mp
  rw [four_ranks ha hu r,four_ranks hb hu r]
  simp only [rankAt_isomorphic he]

/-- L4020. The four intrinsic ranks determine all chain multiplicities.
Matching the fibers of the labels gives the required permutation and
the Weil isomorphisms of the corresponding blocks. -/
theorem unique_uncentered {D : Parameter F} (A B : Family F)
    (ha : Realizes D A uncentered) (hb : Realizes D B uncentered) : Equivalent A B := by
  apply matching_labels
  intro U hu r
  exact Int.ofNat_inj.mp ((four_ranks ha hu r).trans (four_ranks hb hu r).symm)

end
end GL3LLC.Full.GeneralBlocks.Manuscript
