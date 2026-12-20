import GL3LLC.AffineCharacter
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
# Corestriction through finite étale covers

Covers of a finite étale algebra may also be viewed over the original
ring. Lifting a path to the selected sheets then gives the Schreier
product for continuous rank-one characters.
-/

namespace GL3LLC.AffineEtale

noncomputable section

variable {R : Type} [CommRing R] {A : Cover R} {x y z : Point R}

/-- Composition of two finite étale morphisms. -/
def Cover.down (A : Cover R) (C : Cover A.S) : Cover R := by
  letI : Algebra R C.S := Algebra.compHom C.S (algebraMap R A.S)
  letI : IsScalarTower R A.S C.S := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact { S := C.S, finite := Module.Finite.trans A.S _, etale := Algebra.Etale.comp R A.S _ }

def Cover.incl (A : Cover R) (C : Cover A.S) : A.S →ₐ[R] (A.down C).S :=
  { algebraMap A.S C.S with commutes' := fun _ => rfl }

def Cover.downHom (A : Cover R) {C D : Cover A.S} (f : C.S →ₐ[A.S] D.S) :
    (A.down C).S →ₐ[R] (A.down D).S :=
  { f.toRingHom with commutes' := fun r => f.commutes (algebraMap R A.S r) }

namespace Fiber

/-- A geometric point on the cover, with the same algebraically closed field. -/
def point (b : Fiber x A) : Point A.S where
  Ω := x.Ω
  map := b.toRingHom

def down (b : Fiber x A) (C : Cover A.S) (t : Fiber (point b) C) :
    Fiber x (A.down C) :=
  { t.toRingHom with
    commutes' := fun r => (t.commutes (algebraMap R A.S r)).trans (b.commutes r) }

theorem down_injective (b : Fiber x A) (C : Cover A.S) : Function.Injective (down b C) :=
  fun _ _ h => AlgHom.ext fun s => DFunLike.congr_fun h s

theorem down_incl (b : Fiber x A) (C : Cover A.S) (t : Fiber (point b) C) :
    (down b C t).comp (A.incl C) = b := AlgHom.ext (fun a => t.commutes a)

def ofDown (b : Fiber x A) (C : Cover A.S) (t : Fiber x (A.down C))
    (h : t.comp (A.incl C) = b) : Fiber (point b) C :=
  { t.toRingHom with commutes' := fun a => DFunLike.congr_fun h a }

theorem down_comp (b : Fiber x A) {C D : Cover A.S} (f : C.S →ₐ[A.S] D.S)
    (t : Fiber (point b) D) :
    down b C (t.comp f) = (down b D t).comp (A.downHom f) := rfl

end Fiber

namespace Path

variable {b : Fiber x A} {c : Fiber y A} {d : Fiber z A}

private def liftApp (p : Path x y) (h : p.app A b = c) (C : Cover A.S)
    (t : Fiber (Fiber.point b) C) : Fiber (Fiber.point c) C :=
  Fiber.ofDown c C (p.app (A.down C) (Fiber.down b C t))
    (by rw [← p.natural, Fiber.down_incl, h])

private theorem down_liftApp (p : Path x y) (h : p.app A b = c) (C : Cover A.S)
    (t : Fiber (Fiber.point b) C) :
    Fiber.down c C (p.liftApp h C t) = p.app (A.down C) (Fiber.down b C t) := rfl

/-- Lifting an étale path once its two sheets have been specified. -/
def lift (p : Path x y) (h : p.app A b = c) : Path (Fiber.point b) (Fiber.point c) where
  app C := {
    toFun := p.liftApp h C
    invFun := p.symm.liftApp (show p.symm.app A c = b by
      rw [← h]; exact (p.app A).symm_apply_apply b) C
    left_inv := fun t => by
      apply Fiber.down_injective b C
      rw [down_liftApp, down_liftApp]
      exact (p.app _).symm_apply_apply _
    right_inv := fun t => by
      apply Fiber.down_injective c C
      rw [down_liftApp, down_liftApp]
      exact (p.app _).apply_symm_apply _ }
  natural := by
    intro C D f t
    apply Fiber.down_injective c C
    change Fiber.down c C (p.liftApp h C (t.comp f)) =
      Fiber.down c C ((p.liftApp h D t).comp f)
    rw [down_liftApp, Fiber.down_comp, Fiber.down_comp, down_liftApp, p.natural]

theorem down_lift (p : Path x y) (h : p.app A b = c) (C : Cover A.S)
    (t : Fiber (Fiber.point b) C) :
    Fiber.down c C ((p.lift h).app C t) = p.app (A.down C) (Fiber.down b C t) := rfl

@[simp] theorem lift_refl (b : Fiber x A) :
    (refl x).lift (show (refl x).app A b = b from rfl) = refl (Fiber.point b) := rfl

theorem lift_symm (p : Path x y) (h : p.app A b = c)
    (h' : p.symm.app A c = b) : p.symm.lift h' = (p.lift h).symm := rfl

theorem lift_trans (p : Path x y) (q : Path y z) (h : p.app A b = c)
    (h' : q.app A c = d) :
    (p.trans q).lift (show (p.trans q).app A b = d from
      (congrArg (q.app A) h).trans h') = (p.lift h).trans (q.lift h') := by
  apply Path.ext
  intro C t
  apply Fiber.down_injective d C
  rw [down_lift]
  change q.app _ (p.app _ _) = Fiber.down d C ((q.lift h').app C ((p.lift h).app C t))
  rw [down_lift, down_lift]

end Path

section Galois

variable {K : Type} [Field K] {u : R →+* K}

/-- A rational lift, regarded as a geometric point of the fiber. -/
def rationalLift (A : Cover R) (u : R →+* K) (v : A.S →+* K)
    (hv : v.comp (algebraMap R A.S) = u) : Fiber (geometricPoint u) A :=
  { (algebraMap K (AlgebraicClosure K)).comp v with
    commutes' := fun r => congrArg (algebraMap K (AlgebraicClosure K))
      (DFunLike.congr_fun hv r) }

theorem rationalLift_fixed (v : A.S →+* K) (hv : v.comp (algebraMap R A.S) = u)
    (g : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) :
    (galoisLoop u g).app A (rationalLift A u v hv) = rationalLift A u v hv :=
  AlgHom.ext fun a => g.commutes (v a)

/-- Lifting at a rational sheet gives exactly its geometric Galois action. -/
theorem lift_galois (v : A.S →+* K) (hv : v.comp (algebraMap R A.S) = u)
    (g : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) :
    (galoisLoop u g).lift (rationalLift_fixed v hv g) = galoisLoop v g := by
  apply Path.ext
  intro C t
  exact AlgHom.ext fun _ => rfl

theorem lift_frobenius [Finite K] (v : A.S →+* K) (hv : v.comp (algebraMap R A.S) = u) :
    (frobenius u).lift (show (frobenius u).app A (rationalLift A u v hv) = rationalLift A u v hv
      from rationalLift_fixed v hv _) = frobenius v :=
  lift_galois v hv _

/-- On every sheet the induced Galois path acts by the same automorphism
of the algebraic closure, with the target sheet changed accordingly. -/
def galoisPath (u : R →+* K) (g : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)
    (b : Fiber (geometricPoint u) A) :
    Path (Fiber.point b) (Fiber.point ((galoisLoop u g).app A b)) :=
  Path.ofEquiv { g.toRingEquiv with commutes' := fun _ => rfl }

theorem lift_galoisPath (u : R →+* K) (g : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)
    (b : Fiber (geometricPoint u) A) :
    (galoisLoop u g).lift (show (galoisLoop u g).app A b = (galoisLoop u g).app A b from rfl) =
      galoisPath u g b :=
  Path.ext fun _ _ => AlgHom.ext fun _ => rfl

/-- On returning to its initial sheet, a power of the geometric loop
acts on the upper point by the corresponding field automorphism. -/
def fixedGalois (u : R →+* K) (g : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)
    (b : Fiber (geometricPoint u) A) (d : ℕ) (h : (galoisLoop u g ^ d).app A b = b) :
    Loop (Fiber.point b) := by
  rw [← map_pow] at h
  exact Path.ofEquiv { (g ^ d).toRingEquiv with
    commutes' := fun a => DFunLike.congr_fun h a }

theorem lift_fixedGalois (u : R →+* K) (g : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)
    (b : Fiber (geometricPoint u) A) (d : ℕ) (h : (galoisLoop u g ^ d).app A b = b) :
    (galoisLoop u g ^ d).lift h = fixedGalois u g b d h := by
  apply Path.ext
  intro C t
  apply Fiber.down_injective b C
  rw [Path.down_lift, ← map_pow]
  exact AlgHom.ext fun _ => rfl

end Galois

namespace Corestriction

variable {t : Point A.S}

/-- A path from the chosen upper base point to each sheet. -/
abbrev Paths (t : Point A.S) (x : Point R) := ∀ b : Fiber x A, Path t (Fiber.point b)

/-- A path between two base points gives one loop upstairs for each
initial sheet, using the chosen access paths at both ends. -/
def follow (q : Paths t x) (r : Paths t y) (p : Path x y) (b : Fiber x A) : Loop t :=
  ((q b).trans (p.lift (show p.app A b = p.app A b from rfl))).trans (r (p.app A b)).symm

@[simp] theorem follow_refl (q : Paths t x) (b : Fiber x A) :
    follow q q (Path.refl x) b = 1 := by
  apply Path.ext
  intro C u
  exact ((q b).app C).symm_apply_apply u

theorem follow_trans (q : Paths t x) (r : Paths t y) (s : Paths t z)
    (p : Path x y) (p' : Path y z) (b : Fiber x A) :
    follow q s (p.trans p') b = follow r s p' (p.app A b) * follow q r p b := by
  have he := Path.lift_trans p p' (show p.app A b = p.app A b from rfl)
    (show p'.app A (p.app A b) = p'.app A (p.app A b) from rfl)
  unfold follow
  erw [he]
  apply Path.ext
  intro C u
  simp only [Loop.mul_app, Path.trans, Path.symm, Equiv.trans_apply, Equiv.apply_symm_apply]

theorem follow_fixed (q : Paths t x) (g : Loop x) (b : Fiber x A) (h : g.app A b = b) :
    follow q q g b = Loop.transport (q b) (g.lift h) := by
  have he (c : Fiber x A) (hc : g.app A b = c) :
      follow q q g b = ((q b).trans (g.lift hc)).trans (q c).symm := by
    subst c
    rfl
  exact he b h

private theorem follow_app (q : Paths t x) (b : Fiber x A) (g h : Loop x)
    (hb : g.app A b = h.app A b) (C : Cover A.S)
    (he : g.app (A.down C) = h.app (A.down C)) :
    (follow q q g b).app C = (follow q q h b).app C := by
  have hq (c : Fiber x A) (hc : g.app A b = c) :
      follow q q g b = ((q b).trans (g.lift hc)).trans (q c).symm := by
    subst c
    rfl
  rw [hq _ hb]
  apply Equiv.ext
  intro u
  apply congrArg ((q (h.app A b)).app C).symm
  apply Fiber.down_injective (h.app A b) C
  exact DFunLike.congr_fun he (Fiber.down b C ((q b).app C u))

open scoped Topology in
private theorem eventually_app (g : Loop x) (A : Cover R) :
    ∀ᶠ h in 𝓝 g, g.app A = h.app A := by
  letI : TopologicalSpace (Equiv.Perm (Fiber x A)) := ⊥
  letI : DiscreteTopology (Equiv.Perm (Fiber x A)) := ⟨rfl⟩
  have ho : IsOpen {v : Equiv.Perm (Fiber x A) | g.app A = v} := isOpen_discrete _
  exact (ho.preimage (Loop.continuous_app x A)).mem_nhds (show g.app A = g.app A from rfl)

/-- Continuity holds sheet by sheet. Testing the lifted path on C only
requires testing the original loop on A and on the composite cover. -/
theorem continuous_follow (q : Paths t x) (b : Fiber x A) :
    Continuous (fun g : Loop x => follow q q g b) := by
  refine continuous_iInf_rng.mpr fun C => continuous_induced_rng.mpr ?_
  letI : TopologicalSpace (Fiber t C ≃ Fiber t C) := ⊥
  rw [continuous_iff_continuousAt]
  intro g
  apply (continuousAt_const (y := (follow q q g b).app C)).congr
  exact ((eventually_app g A).and (eventually_app g (A.down C))).mono fun h hh =>
    follow_app q b g h (DFunLike.congr_fun hh.1 b) C hh.2

variable {B : Type*} [CommGroup B] [TopologicalSpace B]

/-- The Schreier product for a path, with choices of paths on the two fibers. -/
def weight (χ : Character t B) (q : Paths t x) (r : Paths t y) (p : Path x y) : B :=
  letI := Fintype.ofFinite (Fiber x A)
  ∏ b : Fiber x A, χ.val (follow q r p b)

theorem weight_eq [Fintype (Fiber x A)] (χ : Character t B)
    (q : Paths t x) (r : Paths t y) (p : Path x y) :
    weight χ q r p = ∏ b : Fiber x A, χ.val (follow q r p b) := by
  unfold weight
  rw [Subsingleton.elim (Fintype.ofFinite (Fiber x A)) (inferInstance : Fintype (Fiber x A))]

@[simp] theorem weight_refl (χ : Character t B) (q : Paths t x) :
    weight χ q q (Path.refl x) = 1 := by simp [weight]

theorem weight_trans (χ : Character t B) (q : Paths t x) (r : Paths t y) (s : Paths t z)
    (p : Path x y) (p' : Path y z) :
    weight χ q s (p.trans p') = weight χ r s p' * weight χ q r p := by
  letI := Fintype.ofFinite (Fiber x A)
  letI := Fintype.ofFinite (Fiber y A)
  rw [weight_eq, weight_eq, weight_eq]
  simp_rw [follow_trans q r s, map_mul, Finset.prod_mul_distrib]
  rw [(p.app A).prod_comp (fun b => χ.val (follow r s p' b))]

theorem weight_symm (χ : Character t B) (q : Paths t x) (r : Paths t y) (p : Path x y) :
    weight χ r q p.symm = (weight χ q r p)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  have he : p.trans p.symm = Path.refl x :=
    Path.ext fun C b => (p.app C).symm_apply_apply b
  rw [← weight_trans, he, weight_refl]

end Corestriction

namespace Character

open Corestriction

variable {t : Point A.S} {B : Type*} [CommGroup B] [TopologicalSpace B] [ContinuousMul B]

/-- Transfer along the finite étale cover, for a choice of access paths.
No connectedness assumption is needed once these paths are given. -/
def corestrict (χ : Character t B) (q : Paths t x) : Character x B := by
  letI := Fintype.ofFinite (Fiber x A)
  refine ⟨{ toFun := fun g => weight χ q q g
            map_one' := weight_refl χ q
            map_mul' := fun g h => weight_trans χ q q q h g }, ?_⟩
  exact continuous_finsetProd (f := fun b g => χ.val (follow q q g b)) Finset.univ
    (fun b _ => χ.property.comp (continuous_follow q b))

theorem corestrict_apply [Fintype (Fiber x A)] (χ : Character t B)
    (q : Paths t x) (g : Loop x) :
    (χ.corestrict q).val g = ∏ b : Fiber x A, χ.val (follow q q g b) :=
  weight_eq χ q q g

/-- Changing base point or any of the auxiliary paths simply conjugates
the Schreier product, which is unchanged in the abelian target. -/
theorem corestrict_transport (χ : Character t B) (q : Paths t x) (r : Paths t y)
    (p : Path x y) (g : Loop y) :
    (χ.corestrict q).val (Loop.transport p g) = (χ.corestrict r).val g := by
  change weight χ q q ((p.trans g).trans p.symm) = weight χ r r g
  rw [weight_trans χ q r q, weight_trans χ q r r, weight_symm]
  rw [← mul_assoc, inv_mul_cancel_comm]

theorem corestrict_independent (χ : Character t B) (q r : Paths t x) :
    χ.corestrict q = χ.corestrict r := by
  apply Subtype.ext
  apply MonoidHom.ext
  intro g
  exact corestrict_transport χ q r (Path.refl x) g

variable {K : Type} [Field K]

/-- The product formula for a geometric Galois loop, allowing arbitrary
permutations of its sheets. -/
theorem corestrict_galois (χ : Character t B) (q : Paths t x)
    (u : R →+* K) [Fintype (Fiber (geometricPoint u) A)]
    (p : Path x (geometricPoint u)) (r : Paths t (geometricPoint u))
    (g : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) :
    (χ.corestrict q).val (Loop.transport p (galoisLoop u g)) =
      ∏ b : Fiber (geometricPoint u) A, χ.val
        (((r b).trans (galoisPath u g b)).trans (r ((galoisLoop u g).app A b)).symm) := by
  rw [corestrict_transport χ q r, corestrict_apply]
  apply Finset.prod_congr rfl
  intro b _
  rw [follow, lift_galoisPath]

/-- If the fiber splits, each rational sheet contributes the character
of its own Galois loop. -/
theorem corestrict_galois_split {ι : Type*} [Fintype ι]
    (χ : Character t B) (q : Paths t x)
    (u : R →+* K) (p : Path x (geometricPoint u)) (r : Paths t (geometricPoint u))
    (v : ι → A.S →+* K) (hv : ∀ i, (v i).comp (algebraMap R A.S) = u)
    (he : Function.Bijective (fun i => rationalLift A u (v i) (hv i)))
    (g : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) :
    (χ.corestrict q).val (Loop.transport p (galoisLoop u g)) =
      ∏ i : ι, χ.val (Loop.transport (r (rationalLift A u (v i) (hv i))) (galoisLoop (v i) g)) := by
  letI := Fintype.ofFinite (Fiber (geometricPoint u) A)
  rw [corestrict_transport χ q r, corestrict_apply]
  symm
  refine Fintype.prod_equiv (Equiv.ofBijective _ he) _ _ ?_
  intro i
  change _ = χ.val (follow r r _ (rationalLift A u (v i) (hv i)))
  rw [follow_fixed _ _ _ (rationalLift_fixed _ _ _), lift_galois]

end Character

namespace Corestriction

/-- Cycles include the fixed sheets as cycles of length one. -/
abbrev Cycles (g : Loop x) (A : Cover R) :=
  Quotient (Equiv.Perm.SameCycle.setoid (g.app A))

def period (g : Loop x) (A : Cover R) (o : Cycles g A) : ℕ :=
  Function.minimalPeriod (g.app A) o.out

theorem period_pos (g : Loop x) (A : Cover R) (o : Cycles g A) : 0 < period g A o :=
  Function.minimalPeriod_pos_of_mem_periodicPts ((g.app A).injective.mem_periodicPts _)

theorem pow_app (g : Loop x) (A : Cover R) (n : ℕ) :
    (g ^ n).app A = (g.app A) ^ n := map_pow (Loop.action A) g n

theorem period_fixed (g : Loop x) (A : Cover R) (o : Cycles g A) :
    (g ^ period g A o).app A o.out = o.out := by
  rw [pow_app, Equiv.Perm.coe_pow]
  exact Function.isPeriodicPt_minimalPeriod (g.app A) o.out

theorem cycle_bijective (g : Loop x) (A : Cover R) :
    Function.Bijective (fun w : Σ o : Cycles g A, Fin (period g A o) =>
      (g ^ w.2.val).app A w.1.out) := by
  let s := Equiv.Perm.SameCycle.setoid (g.app A)
  have he (o : Cycles g A) (i : ℕ) : Quotient.mk s ((g ^ i).app A o.out) = o := by
    rw [pow_app]
    refine (Quotient.sound ?_).trans o.out_eq
    exact (Equiv.Perm.SameCycle.refl (g.app A) o.out).pow_left
  constructor
  · rintro ⟨o,i⟩ ⟨p,j⟩ h
    change (g ^ i.val).app A o.out = (g ^ j.val).app A p.out at h
    have hop : o = p := (he o _).symm.trans ((congrArg (Quotient.mk s) h).trans (he p _))
    subst p
    rw [pow_app, pow_app, Equiv.Perm.coe_pow, Equiv.Perm.coe_pow] at h
    have hij : i = j := Fin.ext ((Function.iterate_eq_iterate_iff_of_lt_minimalPeriod
      (f := g.app A) (x := o.out) i.isLt j.isLt).mp h)
    rw [hij]
  intro b
  let o := Quotient.mk s b
  have h : Equiv.Perm.SameCycle (g.app A) o.out b := Quotient.exact o.out_eq
  obtain ⟨n, _, hn⟩ := h.exists_pow_eq'
  refine ⟨⟨o, ⟨n % period g A o, Nat.mod_lt _ (period_pos g A o)⟩⟩, ?_⟩
  change (g ^ (n % period g A o)).app A o.out = b
  rw [pow_app, Equiv.Perm.coe_pow, period, Function.iterate_mod_minimalPeriod_eq]
  rwa [Equiv.Perm.coe_pow] at hn

variable {t : Point A.S} {B : Type*} [CommGroup B] [TopologicalSpace B]

theorem follow_pow (χ : Character t B) (q : Paths t x) (g : Loop x) (b : Fiber x A) (d : ℕ) :
    χ.val (follow q q (g ^ d) b) =
      ∏ i ∈ Finset.range d, χ.val (follow q q g ((g ^ i).app A b)) := by
  induction d with
  | zero => rw [pow_zero, show (1 : Loop x) = Path.refl x from rfl, follow_refl,
      map_one, Finset.prod_range_zero]
  | succ d ih =>
    rw [pow_succ', show g * g ^ d = (g ^ d).trans g from rfl, follow_trans q q q, map_mul,
      ih, Finset.prod_range_succ, mul_comm]

end Corestriction

namespace Character

open Corestriction

variable {t : Point A.S} {B : Type*} [CommGroup B] [TopologicalSpace B] [ContinuousMul B]

/-- A whole cycle contributes the action of a single returning loop. -/
theorem corestrict_cycles (χ : Character t B) (q : Paths t x) (g : Loop x)
    [Fintype (Cycles g A)] :
    (χ.corestrict q).val g = ∏ o : Cycles g A,
      χ.val (Loop.transport (q o.out) ((g ^ period g A o).lift (period_fixed g A o))) := by
  letI := Fintype.ofFinite (Fiber x A)
  rw [corestrict_apply, ← (Equiv.ofBijective _ (cycle_bijective g A)).prod_comp
    (fun b => χ.val (follow q q g b)), Fintype.prod_sigma]
  apply Finset.prod_congr rfl
  intro o _
  rw [← follow_fixed q _ _ (period_fixed g A o), follow_pow]
  exact Fin.prod_univ_eq_prod_range
    (fun i => χ.val (follow q q g ((g ^ i).app A o.out))) _

variable {K : Type} [Field K]

/-- The cycle product at a geometric Galois loop. On a sheet of period d,
the loop upstairs acts on the common algebraic closure by the d-th power. -/
theorem corestrict_galois_cycles (χ : Character t B) (q : Paths t x)
    (u : R →+* K) (p : Path x (geometricPoint u)) (r : Paths t (geometricPoint u))
    (g : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)
    [Fintype (Cycles (galoisLoop u g) A)] :
    (χ.corestrict q).val (Loop.transport p (galoisLoop u g)) =
      ∏ o : Cycles (galoisLoop u g) A,
        χ.val (Loop.transport (r o.out)
          (fixedGalois u g o.out _ (period_fixed (galoisLoop u g) A o))) := by
  rw [corestrict_transport χ q r, corestrict_cycles]
  apply Finset.prod_congr rfl
  intro o _
  rw [lift_fixedGalois]

end Character

section Restriction

open scoped TensorProduct
open Algebra.TensorProduct

/-- The tautological lift of a point of the cover. -/
def tautological (A : Cover R) (t : Point A.S) : Fiber (t.over R) A :=
  { t.map with commutes' := fun _ => rfl }

private def retract (A : Cover R) (C : Cover A.S) :
    ((A.down C).extend A.S).S →ₐ[A.S] C.S := by
  letI : Algebra R C.S := Algebra.compHom C.S (algebraMap R A.S)
  letI : IsScalarTower R A.S C.S := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact Algebra.TensorProduct.lift (Algebra.ofId A.S C.S) (AlgHom.id R C.S)
    (fun _ _ => Commute.all _ _)

private theorem retract_tm (A : Cover R) (C : Cover A.S) (a : C.S) :
    retract A C (1 ⊗ₜ[R] (show (A.down C).S from a)) = a := by
  letI : Algebra R C.S := Algebra.compHom C.S (algebraMap R A.S)
  letI : IsScalarTower R A.S C.S := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  change Algebra.TensorProduct.lift (Algebra.ofId A.S C.S) (AlgHom.id R C.S)
    (fun _ _ => Commute.all _ _) (1 ⊗ₜ[R] a) = a
  rw [lift_tmul, map_one, one_mul]
  rfl

private theorem down_retract (t : Point A.S) (C : Cover A.S) (u : Fiber t C) :
    fiberEquiv t (A.down C) (Fiber.down (tautological A t) C u) = u.comp (retract A C) := by
  apply (fiberEquiv t (A.down C)).symm.injective
  rw [Equiv.symm_apply_apply]
  apply AlgHom.ext
  intro a
  rw [fiberEquiv_symm_apply, AlgHom.comp_apply, retract_tm]
  rfl

variable {t t' : Point A.S}

theorem Path.over_down (p : Path t t') (C : Cover A.S) (u : Fiber t C) :
    (p.over R).app (A.down C) (Fiber.down (tautological A t) C u) =
      Fiber.down (tautological A t') C (p.app C u) := by
  apply (fiberEquiv t' (A.down C)).injective
  rw [Path.over_apply, Equiv.apply_symm_apply, down_retract, down_retract, p.natural]

theorem Path.over_tautological (p : Path t t') :
    (p.over R).app A (tautological A t) = tautological A t' := by
  let C : Cover A.S := { S := A.S }
  let u : Fiber t C := Algebra.ofId A.S t.Ω
  rw [← Fiber.down_incl (tautological A t) C u, (p.over R).natural, p.over_down,
    Fiber.down_incl]

/-- Lifting after restriction along the cover recovers the original path. -/
theorem Path.lift_over (p : Path t t') :
    (p.over R).lift p.over_tautological = p := by
  apply Path.ext
  intro C u
  apply Fiber.down_injective (tautological A t') C
  exact p.over_down C u

private def extendRight (A C : Cover R) :
    C.S →ₐ[R] (A.down (C.extend A.S)).S :=
  { (includeRight (R := R) (A := A.S) (B := C.S)).toRingHom with
    commutes' := fun r =>
      (includeRight (R := R) (A := A.S) (B := C.S)).commutes r }

private theorem down_extend (t : Point A.S) (C : Cover R) (u : Fiber t (C.extend A.S)) :
    (Fiber.down (tautological A t) (C.extend A.S) u).comp (extendRight A C) =
      (fiberEquiv t C).symm u := rfl

/-- Conversely the lift above specified sheets restricts to its base path. -/
theorem Path.over_lift (p : Path (t.over R) (t'.over R))
    (h : p.app A (tautological A t) = tautological A t') :
    (p.lift h).over R = p := by
  apply Path.ext
  intro C u
  change (fiberEquiv t' C).symm ((p.lift h).app _ (fiberEquiv t C u)) = p.app C u
  rw [← down_extend t']
  erw [Path.down_lift, ← p.natural, down_extend, Equiv.symm_apply_apply]

end Restriction

theorem Loop.restrict_injective (A : Cover R) (t : Point A.S) :
    Function.Injective (Loop.restrict R t) := by
  intro g h he
  have E (p : Loop (t.over R)) (hp : p.app A (tautological A t) = tautological A t)
      (eq : p = h.over R) : p.lift hp = h := by
    subst p
    exact Path.lift_over h
  exact (Path.lift_over g).symm.trans (E _ g.over_tautological he)

theorem Loop.mem_restrict_range (A : Cover R) (t : Point A.S) (g : Loop (t.over R)) :
    g ∈ (Loop.restrict R t).range ↔ g.app A (tautological A t) = tautological A t := by
  constructor
  · rintro ⟨p, rfl⟩
    exact Path.over_tautological p
  intro h
  exact ⟨g.lift h, Path.over_lift g h⟩

end

end GL3LLC.AffineEtale
