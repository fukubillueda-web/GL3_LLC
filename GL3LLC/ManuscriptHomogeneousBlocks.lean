import GL3LLC.ManuscriptBlockRanks

/-!
# Lemma 18.1, existence by homogeneous chains

The two classical inputs below concern ordinary semisimple representations
(with no monodromy operator) and graded vector spaces (with no Weil action).
We apply the latter to the multiplicity spaces of the former, then assemble
the actual equivariant linear equivalence and check its monodromy.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.Full.GeneralBlocks.Homogeneous

open LocalWeil
noncomputable section

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

def integralTwist (V : FDRep ℂ (W F)) (j : ℤ) :=
  MonomialInduction.twist V (normPower F j)

theorem twist_free (V : FDRep ℂ (W F)) (hir : LocalWeil.Irreducible F V)
    (i j : ℤ) (e : integralTwist V i ≃ₗ[ℂ] integralTwist V j)
    (he : ∀ g v, e ((integralTwist V i).ρ g v) = (integralTwist V j).ρ g (e v)) :
    i = j := by
  obtain ⟨g,hg⟩ := geometric_exists F
  have hu : LinearMap.det (V.ρ g) ≠ 0 :=
    ((LinearMap.isUnit_iff_isUnit_det _).mp ((Group.isUnit g).map V.ρ)).ne_zero
  have hc : e.toLinearMap ∘ₗ (integralTwist V i).ρ g ∘ₗ e.symm.toLinearMap =
      (integralTwist V j).ρ g := by
    ext v
    simp [he]
  have hd := LinearMap.det_conj ((integralTwist V i).ρ g) e
  rw [hc] at hd
  change LinearMap.det ((normPower F (j:ℂ) g : ℂ) • V.ρ g) =
    LinearMap.det ((normPower F (i:ℂ) g : ℂ) • V.ρ g) at hd
  rw [LinearMap.det_smul,LinearMap.det_smul] at hd
  have h := mul_right_cancel₀ hu hd
  have hv (s : ℤ) : (normPower F s g : ℂ) = (residueCard F : ℂ) ^ (-s) := by
    change (residueCard F : ℂ) ^ (-(degree F g : ℂ) * (s:ℂ)) = _
    rw [hg,Int.cast_one,neg_one_mul, ← Int.cast_neg, Complex.cpow_intCast]
  simp only [hv,← zpow_natCast,← zpow_mul] at h
  letI := residueFieldFintype F
  have hq : 1 < (residueCard F : ℝ) := by
    exact_mod_cast (show 1 < residueCard F from Fintype.one_lt_card)
  have hh := (zpow_right_strictMono₀ hq).injective
  have hpos : (Module.finrank ℂ V : ℤ) ≠ 0 := by exact_mod_cast hir.2.ne'
  apply neg_injective
  apply mul_right_cancel₀ hpos
  apply hh
  apply Complex.ofReal_injective
  simpa only [Complex.ofReal_zpow, Complex.ofReal_natCast] using h.symm

/-- A family with a basis in each homogeneous piece. The label records
the orbit and the integer records the degree within that orbit. -/
def GradedBasis {n : ℕ} {E : Fin n → Type} [∀ a, AddCommGroup (E a)]
    [∀ a, Module ℂ (E a)] (M : ∀ a, ℤ → Submodule ℂ (E a))
    {I : Type} (o : I → Fin n) (p : I → ℤ) (b : ∀ i, E (o i)) : Prop :=
  (∀ i, b i ∈ M (o i) (p i)) ∧
    ∀ a j, let f : {i // o i = a ∧ p i = j} → E a :=
             fun i => i.property.1 ▸ b i.val
           LinearIndependent ℂ f ∧ Submodule.span ℂ (Set.range f) = M a j

/-- Homogeneous Jordan basis, the finite type A interval decomposition
(Gabriel or Crawley-Boevey, decomposition of pointwise finite-dimensional
persistence modules, Theorem 1.1). Only existence for vector spaces is used.
No isomorphism test or uniqueness is assumed. -/
axiom interval_basis {n : ℕ} {E : Fin n → Type} [∀ a, AddCommGroup (E a)]
    [∀ a, Module ℂ (E a)] [∀ a, FiniteDimensional ℂ (E a)]
    (M : ∀ a, ℤ → Submodule ℂ (E a))
    (d : ∀ a, Module.End ℂ (E a))
    (hf : ∀ a, Set.Finite {j | M a j ≠ ⊥})
    (hd : ∀ a j v, v ∈ M a j → d a v ∈ M a (j+1)) :
    ∃ (r : ℕ) (m : Fin r → ℕ) (o : Fin r → Fin n) (s : Fin r → ℤ)
      (b : ∀ i, Fin (m i + 1) → E (o i)),
      GradedBasis M (I := Σ i, Fin (m i+1)) (fun x => o x.1)
        (fun x => s x.1 + x.2.val) (fun x => b x.1 x.2) ∧
      (∀ i (j : Fin (m i)), d (o i) (b i j.castSucc) = b i j.succ) ∧
      (∀ i, d (o i) (b i (Fin.last _)) = 0)

/-- The j-th multiplicity space in an integral twist orbit. -/
def mult (V T : FDRep ℂ (W F)) (j : ℤ) : Submodule ℂ (T →ₗ[ℂ] V) where
  carrier := {f | ∀ g v, V.ρ g (f v) = (normPower F j g : ℂ) • f (T.ρ g v)}
  zero_mem' := by simp
  add_mem' := by
    intro f k hf hk g v
    simp [hf g v,hk g v,smul_add]
  smul_mem' := by
    intro c f hf g v
    simp [hf g v,smul_comm c]

/-- The usual semisimplicity and isotypic evaluation theorem over ℂ.
For finite inertia and semisimple Frobenius, collect the simple factors
in integral twist orbits. Schur's lemma identifies each multiplicity
space with Hom, and evaluation on any bases gives the original space.
This input is about a single Weil representation only. -/
axiom isotypic_evaluation (V : FDRep ℂ (W F)) (hsm : smooth F V)
    (hss : ∃ Φ : W F, degree F Φ = 1 ∧ Module.End.IsSemisimple (V.ρ Φ))
    (hfree : ∀ T : FDRep ℂ (W F), LocalWeil.Irreducible F T →
      ∀ (i j : ℤ) (e : integralTwist T i ≃ₗ[ℂ] integralTwist T j),
      (∀ g v, e ((integralTwist T i).ρ g v) = (integralTwist T j).ρ g (e v)) → i = j) :
    ∃ (n : ℕ) (T : Fin n → FDRep ℂ (W F)),
      (∀ a, smooth F (T a)) ∧ (∀ a, LocalWeil.Irreducible F (T a)) ∧
      (∀ a, Set.Finite {j | mult V (T a) j ≠ ⊥}) ∧
      ∀ (I : Type) [Fintype I] (o : I → Fin n) (p : I → ℤ)
        (b : ∀ i, T (o i) →ₗ[ℂ] V),
        GradedBasis (fun a => mult V (T a)) o p b →
          Function.Bijective (fun v : ∀ i, T (o i) => ∑ i, b i (v i))

/-- Covariance translates the grade by exactly one. -/
theorem next (D : Parameter F) (T : FDRep ℂ (W F)) (j : ℤ)
    (f : T →ₗ[ℂ] D.rep) (hf : f ∈ mult D.rep T j) :
    D.N ∘ₗ f ∈ mult D.rep T (j+1) := by
  intro g v
  have he : (normPower F ((j+1:ℤ):ℂ) g : ℂ) = modulus F g * (normPower F j g : ℂ) := by
    change (residueCard F : ℂ) ^ (-(degree F g : ℂ) * ((j+1:ℤ):ℂ)) =
      (residueCard F : ℂ) ^ (-degree F g) * (residueCard F : ℂ) ^ (-(degree F g : ℂ) * (j:ℂ))
    rw [Int.cast_add,Int.cast_one,mul_add,mul_one,add_comm,Complex.cpow_add _ _ (residue_ne_zero F),
        ← Int.cast_neg,Complex.cpow_intCast]
  rw [LinearMap.comp_apply, D.cov, hf g v, map_smul, smul_smul, he, LinearMap.comp_apply]

/-- Evaluation in chain coordinates. -/
def assemble {V : FDRep ℂ (W F)} {r : ℕ} {U : Fin r → FDRep ℂ (W F)}
    {m : Fin r → ℕ} (b : ∀ i, Fin (m i+1) → (U i →ₗ[ℂ] V)) :
    ((i : Fin r) → Fin (m i+1) → U i) →ₗ[ℂ] V where
  toFun v := ∑ i, ∑ j, b i j (v i j)
  map_add' := by intros; simp [Finset.sum_add_distrib]
  map_smul' := by intros; simp [Finset.smul_sum]

theorem homogeneous_chains (D : Parameter F) :
    ∃ (r : ℕ) (m : Fin r → ℕ) (U : Fin r → FDRep ℂ (W F)) (s : Fin r → ℤ)
      (b : ∀ i, Fin (m i+1) → U i →ₗ[ℂ] D.rep),
      (∀ i, smooth F (U i)) ∧ (∀ i, LocalWeil.Irreducible F (U i)) ∧
      Function.Bijective (assemble (V := D.rep) (U := U) (m := m) b) ∧
      (∀ i j, b i j ∈ mult D.rep (U i) (s i + j.val)) ∧
      (∀ i (j : Fin (m i)), D.N ∘ₗ b i j.castSucc = b i j.succ) ∧
      (∀ i, D.N ∘ₗ b i (Fin.last _) = 0) := by
  obtain ⟨n,T,hs,hi,hf,he⟩ := isotypic_evaluation D.rep D.sm D.ss twist_free
  obtain ⟨r,m,o,s,b,hb,hd,hz⟩ := interval_basis
    (fun a => mult D.rep (T a)) (fun _ => LinearMap.compRight ℂ D.N) hf
      (fun a => next D (T a))
  refine ⟨r,m,T ∘ o,s,b,fun i => hs _,fun i => hi _,?_,fun i j => hb.1 ⟨i,j⟩,hd,hz⟩
  let c := Equiv.piCurry (fun i (_ : Fin (m i+1)) => ↥(T (o i)))
  have ha := (he _ _ _ _ hb).comp c.symm.bijective
  change Function.Bijective (fun v : ∀ i, Fin (m i+1) → T (o i) => ∑ i, ∑ j, b i j (v i j))
  simpa only [Function.comp_def,Fintype.sum_sigma,Equiv.piCurry_symm_apply,
    Sigma.uncurry,c] using ha

/-- On a nonzero parameter at least one chain occurs. The start of the
chain gives the uncentered twist. The final centering is independent
of the chosen orbit representative. -/
theorem existence (D : Parameter F) (h : 0 < D.dim) :
    ∃ A, Realizes D A uncentered := by
  obtain ⟨r,m,U,s,b,hsm,hir,hb,hg,hd,hz⟩ := homogeneous_chains D
  cases r with
  | zero =>
    letI : Nontrivial D.rep := Module.nontrivial_of_finrank_pos (R := ℂ) h
    obtain ⟨x,hx⟩ := exists_ne (0 : D.rep)
    obtain ⟨v,rfl⟩ := hb.surjective x
    exfalso
    apply hx
    rw [Subsingleton.elim v 0,map_zero]
  | succ n =>
    let A : Family F := {
      n := n
      m := m
      V := fun i => integralTwist (U i) (s i)
      sm := fun i => smooth_unramified_twist F _ (hsm i) _ (by
        intro g hg'
        apply Units.ext
        simp [normPower,(degree_zero_iff F g).mpr hg'])
      irr := fun i => CubicWeil.irreducible_twist F _ _ (hir i) }
    let e := LinearEquiv.ofBijective (assemble (V := D.rep) (m := m) (U := U) b) hb
    have ev (v) : e v = ∑ i, ∑ j, b i j (v i j) := rfl
    let step (w : ∀ i, Fin (m i+1) → U i) (i : Fin (n+1)) (j : Fin (m i+1)) : U i :=
      Fin.cases 0 (fun k => w i k.castSucc) j
    have hn (v : D.rep) : e.symm (D.N v) = step (e.symm v) := by
      apply e.injective
      rw [e.apply_symm_apply]
      obtain ⟨w,rfl⟩ := e.surjective v
      rw [e.symm_apply_apply,ev,ev,map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_sum,Fin.sum_univ_castSucc,Fin.sum_univ_succ (fun j => b i j (step w i j))]
      have hh (j : Fin (m i)) : D.N (b i j.castSucc (w i j.castSucc)) =
          b i j.succ (w i j.castSucc) := DFunLike.congr_fun (hd i j) _
      have hl : D.N (b i (Fin.last _) (w i (Fin.last _))) = 0 :=
        DFunLike.congr_fun (hz i) _
      simp only [hl,add_zero,hh,step,Fin.cases_zero,Fin.cases_succ,map_zero,zero_add]
    refine ⟨A,e.symm,?_,fun v i => ?_,fun v i j => ?_⟩
    · intro g v i j
      let action (w : ∀ i, Fin (m i+1) → U i) (i : Fin (n+1)) (j : Fin (m i+1)) : U i :=
        (normPower F ((s i + j.val : ℤ) : ℂ) g : ℂ) • (U i).ρ g (w i j)
      have hr : e.symm (D.rep.ρ g v) = action (e.symm v) := by
        apply e.injective
        rw [e.apply_symm_apply]
        obtain ⟨w,rfl⟩ := e.surjective v
        rw [e.symm_apply_apply,ev,ev,map_sum]
        apply Finset.sum_congr rfl
        intro a _
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro t _
        dsimp only [action]
        rw [hg a t g,map_smul]
      refine (congrFun (congrFun hr i) j).trans ?_
      change ((residueCard F : ℂ) ^ (-(degree F g : ℂ) * ((s i + j.val:ℤ):ℂ))) •
          (U i).ρ g (e.symm v i j) =
        ((residueCard F : ℂ) ^ (-(degree F g : ℂ) * (j.val:ℂ))) •
          (((residueCard F : ℂ) ^ (-(degree F g : ℂ) * (s i:ℂ))) •
            (U i).ρ g (e.symm v i j))
      rw [Int.cast_add,Int.cast_natCast,mul_add,add_comm,Complex.cpow_add _ _ (residue_ne_zero F),
        mul_smul]
    · exact congrFun (congrFun (hn v) i) 0
    · exact congrFun (congrFun (hn v) i) j.succ

end
end GL3LLC.Full.GeneralBlocks.Homogeneous

namespace GL3LLC.Full.GeneralBlocks.Manuscript

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- Centering subtracts the half-length from each weight and adds it
to the irreducible factor. Reversing this operation lets us use the
four-rank calculation for any two realizations. -/
theorem centered_blocks (D : Parameter F) (h : 0 < D.dim) :
    (∃ A, Realizes D A weight) ∧
    ∀ A B, Realizes D A weight → Realizes D B weight → Equivalent A B := by
  obtain ⟨A,ha⟩ := Homogeneous.existence D h
  refine ⟨⟨_,reweight ha (fun m => m / (2:ℂ)) ?_⟩,?_⟩
  · intro m j
    simp [uncentered,weight]
  · intro B C hb hc
    have he (m j : ℕ) : weight m j = uncentered m j + (-(m:ℂ) / 2) := by
      unfold weight uncentered
      ring
    exact cancel_shift (unique_uncentered _ _ (reweight hb _ he) (reweight hc _ he))

theorem dimension_formula (D : Parameter F) (h : 0 < D.dim) :
    ∃ A, Realizes D A weight ∧ D.dim = ∑ i, (A.m i + 1) * Module.finrank ℂ (A.V i) := by
  obtain ⟨A,hA⟩ := (centered_blocks D h).1
  exact ⟨A,hA,hA.dim⟩

end GL3LLC.Full.GeneralBlocks.Manuscript
