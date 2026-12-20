import GL3LLC.LocalSupercuspidal
import GL3LLC.LocalStandardTwo
import GL3LLC.BlockParabolics
import GL3LLC.NormalizedInduction
import GL3LLC.VectorIntertwining
import Mathlib.Util.AssertNoSorry

/-!
# Supercuspidality and Langlands classification in arbitrary total rank

In rank three the two maximal coinvariant tests used in §17 are compared
with the subquotient convention of the main theorem. For §18.3, all
ranks, exponents and inducing maps are retained. Exchanging an equal
adjacent pair suffices for passing from ordered lists to multisets.
-/

open LanglandsFirstMainLemma Filter Topology

namespace GL3LLC.Full.General

open GodementJacquet Section17Supercuspidal

noncomputable section

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {V W : Type} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]

namespace Proper

inductive Shape | oneTwo | twoOne | flag

def Levi (F : Type) [Field F] : Shape → Type
  | .oneTwo => Fˣ × RankTwo.Group2 F
  | .twoOne => RankTwo.Group2 F × Fˣ
  | .flag => Fˣ × Fˣ × Fˣ

instance (s : Shape) : Group (Levi F s) := by cases s <;> unfold Levi <;> infer_instance
instance (s : Shape) : TopologicalSpace (Levi F s) := by
  cases s <;> unfold Levi <;> infer_instance

def block : (s : Shape) → Levi F s → Group3 F → Prop
  | .oneTwo => upper12
  | .twoOne => upper21
  | .flag => borel

def half : (s : Shape) → Levi F s → ℂ
  | .oneTwo => half12
  | .twoOne => half21
  | .flag => halfBorel

def radical : Shape → Group3 F → Prop
  | .oneTwo => IsStandardUnipotent 1
  | .twoOne => IsStandardUnipotent 2
  | .flag => fun g => ∀ i j : Fin 3, j ≤ i → g.val i j = (1 : Mat F) i j

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- The coinvariant radical is the kernel of the actual Levi projection. -/
theorem radical_iff (s : Shape) (g : Group3 F) :
    radical s g ↔ block s 1 g := by
  cases s <;>
    simp [radical,block,IsStandardUnipotent,Fin.forall_fin_succ,
      upper12,upper21,borel,Matrix.one_apply] <;> tauto

variable (ρ : Representation ℂ (Group3 F) V)

def relations (s : Shape) : Submodule ℂ V :=
  Submodule.span ℂ {w | ∃ g : Group3 F, radical s g ∧ ∃ v, w = ρ g v - v}

abbrev Jacquet (s : Shape) := V ⧸ relations ρ s

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem all_vanish_iff : (∀ s, Subsingleton (Jacquet ρ s)) ↔ IsCuspidal ρ := by
  simp only [Jacquet, Submodule.Quotient.subsingleton_iff]
  constructor
  · exact fun h => ⟨h .oneTwo, h .twoOne⟩
  · rintro ⟨h₁,h₂⟩ (_ | _ | _)
    · exact h₁
    · exact h₂
    · apply top_unique
      rw [← h₁]
      apply Submodule.span_mono
      rintro w ⟨g,hg,v,rfl⟩
      exact ⟨g, fun i j h => hg i j (by omega), v, rfl⟩

/-- A quotient of an invariant subspace, with both intertwining maps. -/
def Subquotient (π : Representation ℂ (Group3 F) W) : Prop :=
  ∃ (U : Type) (_ : AddCommGroup U) (_ : Module ℂ U)
    (τ : Representation ℂ (Group3 F) U) (i : U →ₗ[ℂ] W) (p : U →ₗ[ℂ] V),
    Function.Injective i ∧ Function.Surjective p ∧
    (∀ g v, i (τ g v) = π g (i v)) ∧ ∀ g v, p (τ g v) = ρ g (p v)

/-- All conjugate parabolics are included. -/
abbrev normalized (s : Shape) (c : Group3 F) (σ : Representation ℂ (Levi F s) W) :=
  indRep (fun d g => block s d (c * g * c⁻¹)) (fun d => half s d • σ d)

def Occurs : Prop :=
  ∃ (s : Shape) (c : Group3 F) (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W)
    (σ : Representation ℂ (Levi F s) W),
    (∀ v, ∀ᶠ d in 𝓝 1, σ d v = v) ∧ Subquotient ρ (normalized s c σ)

/-- Bernstein–Zelevinsky I (1977), §§2.4(a,d). A representation with
vanishing proper standard Jacquet modules cannot occur as a nonzero
subquotient of induction from any proper parabolic. -/
axiom bz_disjoint (hs : IsSmooth ρ) (hi : ρ.IsIrreducible)
    (hz : ∀ s, Subsingleton (Jacquet ρ s))
    (s : Shape) (c : Group3 F) (σ : Representation ℂ (Levi F s) W)
    (hσ : ∀ v, ∀ᶠ d in 𝓝 1, σ d v = v) : ¬ Subquotient ρ (normalized s c σ)

/-- Bernstein–Zelevinsky I (1977), §2.3(b), normalized Frobenius
reciprocity applied to the identity on a nonzero Jacquet module.
Only the underlying vector space of the normalized module is fixed. -/
axiom bz_unit (hs : IsSmooth ρ) (s : Shape) (hn : ¬ Subsingleton (Jacquet ρ s)) :
    ∃ σ : Representation ℂ (Levi F s) (Jacquet ρ s),
      (∀ v, ∀ᶠ d in 𝓝 1, σ d v = v) ∧
      ∃ i : V →ₗ[ℂ] indSpace (fun d g => block s d ((1 : Group3 F) * g * 1⁻¹))
          (fun d => half s d • σ d),
        i ≠ 0 ∧ ∀ g v, i (ρ g v) = normalized s 1 σ g (i v)

/-- Comparison with the subquotient definition of the main theorem. -/
theorem supercuspidal_iff :
    IsSupercuspidal ρ ↔ IsSmooth ρ ∧ ρ.IsIrreducible ∧ ¬ Occurs ρ := by
  constructor
  · intro h
    refine ⟨h.smooth, h.irreducible, ?_⟩
    rintro ⟨s,c,W,a,m,σ,hσ,hq⟩
    exact bz_disjoint ρ h.smooth h.irreducible ((all_vanish_iff ρ).mpr h.cuspidal) s c σ hσ hq
  · rintro ⟨hs,hi,h⟩
    refine ⟨hs,(all_vanish_iff ρ).mp ?_,hi⟩
    intro s
    by_contra hn
    obtain ⟨σ,hσ,i,hi₀,he⟩ := bz_unit ρ hs s hn
    apply h
    refine ⟨s,1,_,_,_,σ,hσ,V,_,_,ρ,i,LinearMap.id,?_,Function.surjective_id,he,fun _ _ => rfl⟩
    apply LinearMap.ker_eq_bot.mp
    by_contra hk
    apply hi₀
    apply LinearMap.ker_eq_top.mp
    refine ((VectorInduction.irreducible_criterion ρ).mp hi).2 _ ?_ hk
    intro g v hv
    rw [LinearMap.mem_ker, he, LinearMap.mem_ker.mp hv, map_zero]

theorem class_cuspidal_iff (A : Irr F) : A.cls.Cuspidal ↔ ¬ Occurs A.rep := by
  rw [Irr.cuspidal_cls]
  exact ⟨fun h => ((supercuspidal_iff A.rep).mp ⟨A.smooth,h,A.irr⟩).2.2,
    fun h => ((supercuspidal_iff A.rep).mpr ⟨A.smooth,A.irr,h⟩).cuspidal⟩

/-- Passing from the Jacquet convention to the main theorem's convention
on isomorphism classes. Every representative satisfies the same test. -/
theorem range_iff (a : IrrClass F) :
    a ∈ Set.range ofSuper ↔ ∀ A : Irr F, A.cls = a → ¬ Occurs A.rep := by
  rw [mem_range_ofSuper_iff]
  constructor
  · rintro hc A rfl
    exact (class_cuspidal_iff A).mp hc
  · intro h
    obtain ⟨A,rfl⟩ := Irr.cls_surjective a
    exact (class_cuspidal_iff A).mpr (h A rfl)

def classEquiv (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] :
    RankThree.AutoClass F ≃ {a : IrrClass F // ∀ A : Irr F, A.cls = a → ¬ Occurs A.rep} :=
  (Equiv.ofInjective ofSuper ofSuper.injective).trans
    (Equiv.setCongr (Set.ext range_iff))

theorem classEquiv_apply (a : RankThree.AutoClass F) :
    (classEquiv F a).val = ofSuper a := rfl

/-- Transport of the checked main theorem onto the paper's literal
domain. Composition with classEquiv simply forgets the proof that each
representative avoids every proper induced subquotient. -/
theorem main (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] :
    ∃! e : {a : IrrClass F // ∀ A : Irr F, A.cls = a → ¬ Occurs A.rep} ≃ RankThree.WeilClass F,
      RankThree.Correspondence F ((classEquiv F).trans e) := by
  obtain ⟨j,hj,hu⟩ := RankThree.Direct.supercuspidal F
  refine ⟨(classEquiv F).symm.trans j,?_,?_⟩
  · have h : (classEquiv F).trans ((classEquiv F).symm.trans j) = j := by
      ext a
      simp
    exact (congrArg (RankThree.Correspondence F) h).mpr hj
  · intro e he
    apply Equiv.ext
    intro a
    have h := DFunLike.congr_fun (hu _ he) ((classEquiv F).symm a)
    simpa using h

end Proper

open GeneralIwahori MeasureTheory

variable {m n : ℕ}

structure Action (F : Type) [Field F] (n : ℕ) where
  space : Type
  [add : AddCommGroup space]
  [modul : Module ℂ space]
  rep : Representation ℂ (GroupN F n) space

attribute [instance] Action.add Action.modul

def Action.fixed (A : Action F n) (K : Subgroup (GroupN F n)) : Submodule ℂ A.space where
  carrier := {v | ∀ g ∈ K, A.rep g v = v}
  zero_mem' := fun _ _ => map_zero _
  add_mem' := fun {x y} hx hy g hg => by rw [map_add,hx g hg,hy g hg]
  smul_mem' := fun c x hx g hg => by rw [map_smul,hx g hg]

structure Simple (F : Type) [Field F] [TopologicalSpace F] (n : ℕ) extends Action F n where
  smooth : ∀ v, ∀ᶠ g in 𝓝 1, rep g v = v
  irr : rep.IsIrreducible
  admissible : ∀ K : Subgroup (GroupN F n), IsCompact (K : Set (GroupN F n)) →
    IsOpen (K : Set (GroupN F n)) → FiniteDimensional ℂ (toAction.fixed K)

instance Simple.setoid : Setoid (Simple F n) where
  r A B := Nonempty (Representation.Equiv A.rep B.rep)
  iseqv := {
    refl := fun A => ⟨Representation.Equiv.refl A.rep⟩
    symm := fun ⟨i⟩ => ⟨i.symm⟩
    trans := fun ⟨i⟩ ⟨j⟩ => ⟨i.trans j⟩ }

abbrev Iso (F : Type) [Field F] [TopologicalSpace F] (n : ℕ) :=
  Quotient (Simple.setoid (F := F) (n := n))

/-- The real power |det|⁻ᵗ used to unitarize a block. -/
def unitaryTwist (A : Action F n) (t : ℝ) (g : GroupN F n) (v : A.space) :=
  (((residueCard F : ℝ) ^ (t * (LocalStandard.degree g : ℝ)) : ℝ) : ℂ) • A.rep g v

/-- Square integrability modulo the center uses the strip of determinant
degrees 0,…,n−1; the remaining central units are compact. -/
def Square (A : Action F n) (t : ℝ) : Prop :=
  ∃ H : A.space → A.space → ℂ,
    (∀ u v w, H (u+v) w = H u w + H v w) ∧
    (∀ (z : ℂ) u v, H (z • u) v = z * H u v) ∧
    (∀ u v, star (H u v) = H v u) ∧
    (∀ u, u ≠ 0 → 0 < (H u u).re) ∧
    (∀ g u v, H (unitaryTwist A t g u) (unitaryTwist A t g v) = H u v) ∧
    ∀ [MeasurableSpace (GroupN F n)] [BorelSpace (GroupN F n)]
      (μ : Measure (GroupN F n)) [μ.IsHaarMeasure] (u v : A.space),
      IntegrableOn (fun g => ‖H (unitaryTwist A t g u) v‖ ^ 2) (LocalStandard.strip F n) μ

structure Block (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] where
  rank : ℕ
  pos : 0 < rank
  cls : Iso F rank
  exponent : ℝ
  square : Square cls.out.toAction exponent

section Induction

variable {ι : Type} (P : ι → GroupN F n → Prop) (σ : ι → Module.End ℂ V)

/-- The space of smooth functions transforming on the left by `σ`. -/
def indSpace : Submodule ℂ (GroupN F n → V) where
  carrier := {f | (∀ i p, P i p → ∀ g, f (p * g) = σ i (f g)) ∧
    ∃ H : Subgroup (GroupN F n), IsOpen (H : Set (GroupN F n)) ∧
      ∀ h ∈ H, ∀ g, f (g * h) = f g}
  zero_mem' := ⟨by simp, ⊤, isOpen_univ, by simp⟩
  add_mem' := by
    rintro f k ⟨hf, H, ho, hH⟩ ⟨hk, K, ko, hK⟩
    refine ⟨?_, H ⊓ K, ho.inter ko, ?_⟩
    · intro i p hp g
      rw [Pi.add_apply, Pi.add_apply, hf i p hp, hk i p hp, map_add]
    · intro h hh g
      rw [Pi.add_apply, Pi.add_apply, hH h hh.1, hK h hh.2]
  smul_mem' := by
    rintro c f ⟨hf, H, ho, hH⟩
    refine ⟨?_, H, ho, ?_⟩
    · intro i p hp g
      rw [Pi.smul_apply, Pi.smul_apply, hf i p hp, map_smul]
    · intro h hh g
      rw [Pi.smul_apply, Pi.smul_apply, hH h hh]

private theorem translate_mem (g : GroupN F n) (f : indSpace P σ) :
    (fun x => f.val (x * g)) ∈ indSpace P σ := by
  obtain ⟨hf, H, ho, hH⟩ := f.property
  refine ⟨fun i p hp x => ?_, H.comap (MulAut.conj g⁻¹).toMonoidHom, ?_, ?_⟩
  · simp only [mul_assoc, hf i p hp]
  · apply ho.preimage
    change Continuous (fun y => g⁻¹ * y * g⁻¹⁻¹)
    fun_prop
  · intro h hh x
    have he := hH (MulAut.conj g⁻¹ h) hh (x * g)
    simpa only [MulAut.conj_apply, inv_inv, ← mul_assoc, mul_inv_cancel_right] using he

/-- Right translation on the inducing space. -/
def indRep : Representation ℂ (GroupN F n) (indSpace P σ) where
  toFun g :=
    { toFun := fun f => ⟨_, translate_mem P σ g f⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := LinearMap.ext fun f => Subtype.ext (funext fun x => congrArg f.val (mul_one x))
  map_mul' := fun g h => LinearMap.ext fun f =>
    Subtype.ext (funext fun x => congrArg f.val (mul_assoc x g h).symm)

end Induction

/-- Upper block parabolic with specified diagonal blocks. -/
def upper (d : GroupN F m × GroupN F n) (p : GroupN F (m+n)) : Prop :=
  (∀ i j, p.val (Fin.castAdd n i) (Fin.castAdd n j) = d.1.val i j) ∧
  (∀ i j, p.val (Fin.natAdd m i) (Fin.natAdd m j) = d.2.val i j) ∧
  (∀ i j, p.val (Fin.natAdd m i) (Fin.castAdd n j) = 0)

/-- The square root of |det A|ⁿ |det B|⁻ᵐ times the exterior tensor action. -/
def induce (A : Action F m) (B : Action F n) : Action F (m+n) :=
  let σ := fun d : GroupN F m × GroupN F n =>
    (residueCard F : ℂ) ^ (((m:ℂ) * LocalStandard.degree d.2 -
      (n:ℂ) * LocalStandard.degree d.1) / 2) • TensorProduct.map (A.rep d.1) (B.rep d.2)
  { space := indSpace upper σ
    rep := indRep upper σ }

def total (l : List (Block F)) : ℕ := (l.map Block.rank).sum

/-- Iterated normalized induction, using induction in stages. The empty
list merely supplies a base case, excluded by positive total rank. -/
def product : (l : List (Block F)) → Action F (total l)
  | [] => { space := ℂ, rep := Representation.trivial _ _ _ }
  | [x] => x.cls.out.toAction
  | x :: y :: l => induce x.cls.out.toAction (product (y :: l))

def Ordered (l : List (Block F)) : Prop :=
  l.Pairwise fun x y => y.exponent ≤ x.exponent

def IsQuotient (l : List (Block F)) (a : Iso F n) : Prop :=
  ∃ h : total l = n,
    let A : Action F n := Eq.mp (congrArg (Action F) h) (product l)
    ∃ q : A.space →ₗ[ℂ] a.out.space, Function.Surjective q ∧
      ∀ g v, q (A.rep g v) = a.out.rep g (q v)

/-!
## Classical local inputs

Tadić, *On Reducibility and Unitarizability for Classical p-Adic Groups,
Some General Results*, Canad. J. Math. 61 (2009), §5, p. 440, gives the
GL multiset form of Langlands classification. For arbitrary characteristic
use Konno (2003), §2.4, Prop. 2.2, Cor. 3.2 and Thm. 3.5 together with
Zelevinsky II (1980), §§9.3 and 9.7. The following two inputs concern
only existence and uniqueness in the two directions. Permutation
invariance is proved separately from the adjacent intertwiner.
-/

namespace ClassicalInput

/-- Unique irreducible quotient of a positive-rank standard module. -/
axiom quotient (l : List (Block F)) (ho : Ordered l) (ht : total l = n) (hn : 0 < n) :
    ∃! a : Iso F n, IsQuotient l a

/-- Exhaustion and uniqueness of the inducing multiset. -/
axiom support (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (a : Iso F n) (hn : 0 < n) :
    ∃ l : List (Block F), Ordered l ∧ IsQuotient l a ∧
      ∀ m : List (Block F), Ordered m → IsQuotient m a → l.Perm m

/-- Zelevinsky II (1980), §§4.1, 9.3, 9.7(a,b), induction in stages.
Equal real central exponents give unlinked segments, so the two-factor
inductions are isomorphic. Apply normalized induction with the unchanged
factors on both sides. No ordering hypothesis on the other factors. -/
axiom adjacent (p r : List (Block F)) (x y : Block F) (he : x.exponent = y.exponent)
    (h : total (p ++ x :: y :: r) = n) (k : total (p ++ y :: x :: r) = n) :
    let A := Eq.mp (congrArg (Action F) h) (product (p ++ x :: y :: r))
    let B := Eq.mp (congrArg (Action F) k) (product (p ++ y :: x :: r))
    Nonempty (Representation.Equiv B.rep A.rep)

end ClassicalInput

variable {l m' : List (Block F)} {a : Iso F n}

theorem IsQuotient.adjacent (p r : List (Block F)) (x y : Block F)
    (he : x.exponent = y.exponent) (hq : IsQuotient (p ++ x :: y :: r) a) :
    IsQuotient (p ++ y :: x :: r) a := by
  obtain ⟨h,q,hq,eq⟩ := hq
  have k : total (p ++ y :: x :: r) = n := by
    simp [total] at h ⊢
    omega
  obtain ⟨e⟩ := ClassicalInput.adjacent p r x y he h k
  refine ⟨k,q.comp e.toLinearEquiv.toLinearMap,hq.comp e.toLinearEquiv.surjective,?_⟩
  intro g v
  exact (congrArg q (Representation.IntertwiningMap.isIntertwining _ _
    e.toIntertwiningMap g v)).trans (eq g _)

private theorem move_left (p s r : List (Block F)) (x : Block F)
    (ht : ∀ y ∈ s, y.exponent = x.exponent)
    (hq : IsQuotient (p ++ s ++ x :: r) a) :
    IsQuotient (p ++ x :: (s ++ r)) a := by
  induction s generalizing p with
  | nil => simpa using hq
  | cons y s ih =>
    have h := ih (p ++ [y]) (fun z hz => ht z (by simp [hz])) (by simpa using hq)
    apply IsQuotient.adjacent p (s ++ r) y x (ht y (by simp))
    simpa using h

private theorem transport (ho : Ordered l) (hm : Ordered m') (hp : l.Perm m')
    (p : List (Block F)) (hq : IsQuotient (p ++ l) a) : IsQuotient (p ++ m') a := by
  induction m' generalizing l p with
  | nil => rwa [List.perm_nil.mp hp] at hq
  | cons x m ih =>
    obtain ⟨s,r,rfl⟩ := List.append_of_mem (hp.mem_iff.mpr (List.mem_cons_self ..))
    have hp' : (s ++ r).Perm m := (List.perm_middle.symm.trans hp).cons_inv
    obtain ⟨hs,hxr,hcross⟩ := List.pairwise_append.mp ho
    obtain ⟨hx,hm'⟩ := List.pairwise_cons.mp hm
    have ht : ∀ y ∈ s, y.exponent = x.exponent := by
      intro y hy
      exact le_antisymm (hx y (hp'.mem_iff.mp (List.mem_append_left _ hy)))
        (hcross y hy x (List.mem_cons_self ..))
    have ho' : Ordered (s ++ r) := List.pairwise_append.mpr
      ⟨hs,(List.pairwise_cons.mp hxr).2, fun y hy z hz =>
        hcross y hy z (List.mem_cons_of_mem x hz)⟩
    have hq' := move_left (a := a) p s r x ht (by simpa using hq)
    simpa using ih ho' hm' hp' (p ++ [x]) (by simpa using hq')

/-- Permuting equal exponents preserves the quotient, even for two
different ordered representatives of the same multiset. -/
theorem independent (ho : Ordered l) (hm : Ordered m') (hp : l.Perm m') :
    IsQuotient l a ↔ IsQuotient m' a := by
  simpa using (show IsQuotient ([] ++ l) a ↔ IsQuotient ([] ++ m') a from
    ⟨transport ho hm hp [],transport hm ho hp.symm []⟩)

abbrev Data (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (n : ℕ) :=
  {d : Multiset (Block F) // (d.map Block.rank).sum = n}

theorem ordered_rep (d : Data F n) :
    ∃ l : List (Block F), (l : Multiset _) = d.val ∧ Ordered l := by
  let le := fun x y : Block F => decide (y.exponent ≤ x.exponent)
  refine ⟨d.val.toList.mergeSort le, ?_, ?_⟩
  · exact (Multiset.coe_eq_coe.mpr (List.mergeSort_perm _ _)).trans (Multiset.coe_toList _)
  · have ht : ∀ x y z, le x y = true → le y z = true → le x z = true := by
      simp only [le,decide_eq_true_eq]
      exact fun _ _ _ h k => k.trans h
    have hc : ∀ x y, (le x y || le y x) = true := by
      simp only [le,Bool.or_eq_true,decide_eq_true_eq]
      exact fun _ _ => le_total _ _
    simpa only [Ordered,le,decide_eq_true_eq] using List.pairwise_mergeSort ht hc d.val.toList

private theorem ordered_total (d : Data F n) (h : (l : Multiset _) = d.val) :
    total l = n := by
  simpa only [← h,Multiset.map_coe,Multiset.sum_coe,total] using d.property

/-- Langlands classification (§18.3), for every positive total rank.
The equivalence has as its graph precisely the normalized quotient
relation for every descending enumeration of each multiset. -/
theorem classification (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (hn : 0 < n) :
    ∃ J : Data F n ≃ Iso F n, ∀ (d : Data F n) (l : List (Block F)),
      (l : Multiset _) = d.val → Ordered l → ∀ a : Iso F n, IsQuotient l a ↔ J d = a := by
  choose f hf hord using fun d : Data F n => ordered_rep d
  have hu := fun d : Data F n =>
    ClassicalInput.quotient (f d) (hord d) (ordered_total d (hf d)) hn
  choose j hj using fun d => (hu d).exists
  have graph (d : Data F n) (l : List (Block F)) (he : (l : Multiset _) = d.val)
      (ho : Ordered l) (a : Iso F n) : IsQuotient l a ↔ j d = a := by
    rw [independent ho (hord d) (Multiset.coe_eq_coe.mp (he.trans (hf d).symm))]
    exact ⟨fun h => (hu d).unique (hj d) h,fun h => h ▸ hj d⟩
  have inj : Function.Injective j := by
    intro d e h
    obtain ⟨l,_,_,uniq⟩ := ClassicalInput.support F (j d) hn
    have hp := (uniq _ (hord d) (hj d)).symm.trans (uniq _ (hord e) (h.symm ▸ hj e))
    exact Subtype.ext ((hf d).symm.trans ((Multiset.coe_eq_coe.mpr hp).trans (hf e)))
  have surj : Function.Surjective j := by
    intro a
    obtain ⟨l,ho,hq,_⟩ := ClassicalInput.support F a hn
    let d : Data F n := ⟨l, by simpa [total] using hq.choose⟩
    exact ⟨d,(graph d l rfl ho a).mp hq⟩
  exact ⟨Equiv.ofBijective j ⟨inj,surj⟩,graph⟩

theorem singleton_quotient (x : Block F) : IsQuotient [x] x.cls := by
  exact ⟨rfl,LinearMap.id,Function.surjective_id,fun _ _ => rfl⟩

/-- The exponent recorded by a square-integrable twist is unique.
Apply uniqueness of support to two singleton standard modules. -/
theorem exponent_unique (hn : 0 < n) (a : Iso F n) {s t : ℝ}
    (hs : Square a.out.toAction s) (ht : Square a.out.toAction t) : s = t := by
  let x : Block F := ⟨n,hn,a,s,hs⟩
  let y : Block F := ⟨n,hn,a,t,ht⟩
  obtain ⟨l,_,_,uniq⟩ := ClassicalInput.support F a hn
  have h : [x].Perm [y] :=
    (uniq [x] (by simp [Ordered]) (singleton_quotient x)).symm.trans
      (uniq [y] (by simp [Ordered]) (singleton_quotient y))
  have he : x = y := by simpa using h
  exact congrArg Block.exponent he

namespace Factors

open LocalStandard

/-- The GL₂ instance of the same classical Langlands quotient theorem
(Konno, Cor. 3.2 and Zelevinsky II, §9.7(a)), in the scalar function
coordinates of LocalStandard.Two. The norm inequality encodes the
decreasing order because |π| = q⁻¹. -/
axiom principal (π : Fˣ) (hπ : ord F (π:F) = 1) (α β : CharF F)
    (ho : ‖(α π : ℂ)‖ ≤ ‖(β π : ℂ)‖) :
    ∃! a : Iso F 2, Two.QuotientOf α β a.out.rep

private theorem rank_two_factor (π : Fˣ) (hπ : ord F (π:F) = 1) (α β : CharF F)
    (ho : ‖(α π : ℂ)‖ ≤ ‖(β π : ℂ)‖) (ρ : Representation ℂ (RankTwo.Group2 F) V)
    (hi : ρ.IsIrreducible) (h : Two.QuotientOf α β ρ) (ψ : LocalAddCharData F) (s : ℂ) :
    datum ρ ψ s = (line α π ψ s 0).product (line β π ψ s 0) := by
  have hI := Two.induction11 π hπ α β ρ hi h ψ s
  by_cases hr : (Two.induced α β).IsIrreducible
  · exact hI.eq (point_ne _) hr
  obtain ⟨ω,hp,⟨e⟩⟩ := Two.linked_pair π hπ α β ho ρ hi h hr
  apply hI.sub.gamma.eq_of_roots (point_ne _) hI.nonzero
  rw [datum_iso e,determinant ω 1 π hπ]
  have hh := pair_roots π hπ ψ s hp α
  rw [triple_roots] at hh
  exact (add_right_cancel hh).symm

/-- The same irreducible quotient works for every common twist.
Equality of the complete factors retains the multisets of roots
and dual roots before any substitution at a pole. -/
theorem rank_two (π : Fˣ) (hπ : ord F (π:F) = 1) (α β : CharF F)
    (ho : ‖(α π : ℂ)‖ ≤ ‖(β π : ℂ)‖) :
    ∃! a : Iso F 2, Two.QuotientOf α β a.out.rep ∧
      ∀ ν : CharF F, Two.QuotientOf (α * ν) (β * ν) (RankTwo.twistRep a.out.rep ν) ∧
        ∀ (ψ : LocalAddCharData F) (s : ℂ),
          datum (RankTwo.twistRep a.out.rep ν) ψ s =
            (line (α * ν) π ψ s 0).product (line (β * ν) π ψ s 0) ∧
          (datum (RankTwo.twistRep a.out.rep ν) ψ s).L (point F s) =
            characterL (α * ν) π s * characterL (β * ν) π s ∧
          (datum (RankTwo.twistRep a.out.rep ν) ψ s).eps =
            characterEps (α * ν) ψ s * characterEps (β * ν) ψ s := by
  obtain ⟨a,hq,hu⟩ := principal π hπ α β ho
  refine ⟨a,⟨hq,fun ν => ⟨hq.twist ν,fun ψ s => ⟨?_,
    Two.twisted_factors π hπ ho a.out.irr hq ν ψ s⟩⟩⟩, fun b hb => hu b hb.1⟩
  apply rank_two_factor π hπ _ _ _ _ _ (hq.twist ν)
  · simp only [ContinuousMonoidHom.mul_apply,Units.val_mul,norm_mul]
    exact mul_le_mul_of_nonneg_right ho (norm_nonneg _)
  · obtain ⟨hnt,hirr⟩ := (VectorInduction.irreducible_criterion _).mp a.out.irr
    apply (VectorInduction.irreducible_criterion _).mpr
    refine ⟨hnt,fun W hw => hirr W (fun g v hv => ?_)⟩
    have he := W.smul_mem (ν (Matrix.GeneralLinearGroup.det g) : ℂ)⁻¹ (hw g v hv)
    simpa only [RankTwo.twistRep_apply,smul_smul,inv_mul_cancel₀ (Units.ne_zero _),one_smul] using he

/-- The rational factor of one of the three possible kinds of block. -/
def factor (π : Fˣ) (ψ : LocalAddCharData F) (s : ℂ) : ABlock F → Factor
  | .line χ 0 => line χ π ψ s 0
  | .line χ (m+1) => specialFactor χ (m+1) π ψ s
  | .two a => datum a.out.rep ψ s
  | .three a => actual (ofSuper a) ψ s

private theorem factor_two (π : Fˣ) (ψ : LocalAddCharData F) (s : ℂ) (A : RankTwo.Auto F) :
    factor π ψ s (.two A.cls) = datum A.rep ψ s := by
  obtain ⟨e⟩ := (RankTwo.Auto.cls_eq_iff A.cls.out A).mp (Quotient.out_eq _)
  exact datum_iso e _ _

private theorem roots (π : Fˣ) (hπ : ord F (π:F) = 1) (l : List (ABlock F))
    (ho : LineOrder π l) (a : IrrClass F) (hq : QuotientOf l a)
    (ψ : LocalAddCharData F) (s : ℂ) :
    (actual a ψ s).roots =
      ((l : Multiset _).map fun b => (factor π ψ s b).roots).sum ∧
    (actual a ψ s).dual =
      ((l : Multiset _).map fun b => (factor π ψ s b).dual).sum := by
  cases hq with
  | super b => simp [factor]
  | steinberg h χ =>
    rw [st_three h χ π hπ]
    simp [factor]
  | borel h =>
    rw [three_lines π hπ (ho (by simp [LineBlock])) h]
    simp [factor,Factor.product,add_assoc]
  | twoFirst A h =>
    have hi := induction21 π hπ _ A.rep (.inl ⟨A,⟨.refl _⟩⟩) _ h ψ s
    rw [hi.eq (point_ne _) (unlinked_super A _).1]
    simp [factor_two]
    simp [factor,Factor.product]
  | twoLast A h =>
    have hi := induction12 π hπ _ A.rep (.inl ⟨A,⟨.refl _⟩⟩) _ h ψ s
    rw [hi.eq (point_ne _) (unlinked_super A _).2]
    simp [factor_two]
    simp [factor,Factor.product,add_comm]
  | stFirst h =>
    rw [st_first π hπ _ _ _ h (ordered_norm (ho (by simp [LineBlock])))]
    simp [factor,Factor.product]
  | stLast h =>
    rw [st_last π hπ _ _ _ h (ordered_norm (ho (by simp [LineBlock])))]
    simp [factor,Factor.product,add_comm]

/-- Rank-three counterpart of the rank-two divisor identity. This keeps
the multiplicities of both divisors of the actual twisted quotient,
including the values of s at which specialization would lose a pole. -/
theorem rank_three (d : AData F) (ν : CharF F) (π : Fˣ)
    (hπ : ord F (π:F) = 1) (ψ : LocalAddCharData F) (s : ℂ) :
    (actual ((J F d).twist ν) ψ s).roots =
      (d.val.map fun b : ABlock F => (factor π ψ s (b.twist ν)).roots).sum ∧
    (actual ((J F d).twist ν) ψ s).dual =
      (d.val.map fun b : ABlock F => (factor π ψ s (b.twist ν)).dual).sum := by
  obtain ⟨l,hl,ho,hq⟩ := quotient_spec π hπ d
  have h := roots π hπ _ (lineOrder_twist π l ho ν) _ (hq.twist ν) ψ s
  rw [← hl]
  simpa only [← Multiset.map_coe,Multiset.map_map,Function.comp_def] using h

end Factors

end
end GL3LLC.Full.General

assert_no_sorry GL3LLC.Full.General.Proper.main
assert_no_sorry GL3LLC.Full.General.Proper.supercuspidal_iff
assert_no_sorry GL3LLC.Full.General.Proper.class_cuspidal_iff
assert_no_sorry GL3LLC.Full.General.classification
assert_no_sorry GL3LLC.Full.General.exponent_unique
assert_no_sorry GL3LLC.Full.General.Factors.rank_two
assert_no_sorry GL3LLC.Full.General.Factors.rank_three

#print axioms GL3LLC.Full.General.Proper.supercuspidal_iff
#print axioms GL3LLC.Full.General.classification
#print axioms GL3LLC.Full.General.Factors.rank_two
#print axioms GL3LLC.Full.General.Factors.rank_three
