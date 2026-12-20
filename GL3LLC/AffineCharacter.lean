import GL3LLC.AffineDetection
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Rank-one monodromy and finite extension of the residue field

Frobenius values of continuous characters are independent of étale
paths, are functorial in an arbitrary map of affine domains, and
transform by the degree power under extension of finite fields.
-/

namespace GL3LLC.AffineEtale
noncomputable section

variable {R : Type} [CommRing R] {x y z : Point R}

def Path.ofEquiv (e : x.Ω ≃ₐ[R] y.Ω) : Path x y where
  app _ := { toFun := fun b => e.toAlgHom.comp b
             invFun := fun b => e.symm.toAlgHom.comp b
             left_inv := fun _ => AlgHom.ext fun _ => e.symm_apply_apply _
             right_inv := fun _ => AlgHom.ext fun _ => e.apply_symm_apply _ }
  natural _ _ := rfl

theorem Loop.transport_trans (p : Path x y) (q : Path y z) (g : Loop z) :
    transport p (transport q g) = transport (p.trans q) g := rfl

theorem Loop.continuous_transport (q : Path x y) : Continuous (transport q) := by
  refine continuous_iInf_rng.mpr fun A => continuous_induced_rng.mpr ?_
  letI : TopologicalSpace (Equiv.Perm (Fiber y A)) := ⊥
  letI : DiscreteTopology (Equiv.Perm (Fiber y A)) := ⟨rfl⟩
  letI : TopologicalSpace (Fiber x A ≃ Fiber x A) := ⊥
  exact Continuous.comp (f := fun g : Loop y => g.app A)
    (g := fun e => ((q.app A).trans e).trans (q.app A).symm)
    continuous_of_discreteTopology (Loop.continuous_app _ A)

variable {k K : Type} [Field k] [Field K] [Finite k] [Finite K]

theorem frobenius_pow_apply (u : R →+* k) (d : ℕ) (A : Cover R)
    (b : Fiber (geometricPoint u) A) (s : A.S) :
    (((frobenius u)^d).app A b s : AlgebraicClosure k) ^ Nat.card k ^ d = b s := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ',Loop.mul_app,pow_succ',pow_mul,frobenius_apply,ih]

/-- After extension of the residue field, geometric Frobenius
acts by the corresponding power. -/
theorem frobenius_extend (u : R →+* k) (f : k →+* K) (d : ℕ)
    (hd : Nat.card K = Nat.card k ^ d) :
    ∃ p : Path (geometricPoint u) (geometricPoint (f.comp u)),
      Loop.transport p (frobenius (f.comp u)) = frobenius u ^ d := by
  letI := f.toAlgebra
  letI : IsAlgClosure k (AlgebraicClosure K) := IsAlgClosure.ofAlgebraic k K _
  let e := IsAlgClosure.equiv k (AlgebraicClosure k) (AlgebraicClosure K)
  let e' : (geometricPoint u).Ω ≃ₐ[R] (geometricPoint (f.comp u)).Ω :=
    { e.toRingEquiv with commutes' := fun r => e.commutes (u r) }
  let p : Path (geometricPoint u) (geometricPoint (f.comp u)) := Path.ofEquiv e'
  refine ⟨p,Path.ext fun A b => ?_⟩
  apply (p.app A).injective
  change p.app A ((p.app A).symm _) = _
  rw [Equiv.apply_symm_apply]
  apply AlgHom.ext
  intro s
  letI := Fintype.ofFinite K
  apply (FiniteField.frobeniusAlgEquivOfAlgebraic K (AlgebraicClosure K)).injective
  change ((frobenius (f.comp u)).app A (p.app A b) s : AlgebraicClosure K) ^ Fintype.card K =
    e (((frobenius u)^d).app A b s) ^ Fintype.card K
  rw [← Nat.card_eq_fintype_card,frobenius_apply,← map_pow,hd]
  exact (congrArg e (frobenius_pow_apply u d A b s)).symm

variable (x : Point R) (B : Type*) [CommGroup B] [TopologicalSpace B]

abbrev Character := {χ : Loop x →* B // Continuous χ}

namespace Character

variable {x B} [IsDomain R]

def value (χ : Character x B) (u : R →+* k) : B :=
  χ.val (Loop.transport (path_exists x (geometricPoint u)).some (frobenius u))

theorem value_eq (χ : Character x B) (u : R →+* k) (p : Path x (geometricPoint u)) :
    value χ u = χ.val (Loop.transport p (frobenius u)) :=
  Loop.transport_independent χ.val _ p _

theorem value_extend (χ : Character x B) (u : R →+* k) (f : k →+* K) (d : ℕ)
    (hd : Nat.card K = Nat.card k ^ d) :
    value χ (f.comp u) = (value χ u)^d := by
  obtain ⟨p,hp⟩ := frobenius_extend u f d hd
  obtain ⟨q⟩ := path_exists x (geometricPoint u)
  rw [value_eq χ _ (q.trans p),value_eq χ u q,← Loop.transport_trans,hp,map_pow,map_pow]

variable {S : Type} [CommRing S] [IsDomain S]

/-- Pull a rank-one local system back along Spec S → Spec R. -/
def pull (χ : Character x B) (f : R →+* S) (t : Point S) : Character t B :=
  letI := f.toAlgebra
  let p := (path_exists x (t.over R)).some
  ⟨(χ.val.comp (Loop.transport p).toMonoidHom).comp (Loop.restrict R t),
    (χ.property.comp (Loop.continuous_transport p)).comp (Loop.continuous_restrict R t)⟩

theorem value_pull (χ : Character x B) (f : R →+* S) (t : Point S) (u : S →+* k) :
    value (pull χ f t) u = value χ (u.comp f) := by
  letI := f.toAlgebra
  let p := (path_exists x (t.over R)).some
  obtain ⟨q⟩ := path_exists t (geometricPoint u)
  rw [value_eq _ _ q, value_eq χ (u.comp f) (p.trans (q.over R))]
  change χ.val (Loop.transport p (Loop.restrict R t (Loop.transport q (frobenius u)))) = _
  rw [Loop.restrict_transport, restrict_frobenius]
  rfl


section algebra

variable [IsTopologicalGroup B]

omit [IsDomain R] in
def tensor (χ ψ : Character x B) : Character x B :=
  ⟨χ.val * ψ.val, χ.property.mul ψ.property⟩

omit [IsDomain R] in
def dual (χ : Character x B) : Character x B :=
  ⟨χ.val⁻¹, χ.property.inv⟩

theorem value_tensor (χ ψ : Character x B) (u : R →+* k) :
    (tensor χ ψ).value u = χ.value u * ψ.value u := rfl

theorem value_dual (χ : Character x B) (u : R →+* k) :
    χ.dual.value u = (χ.value u)⁻¹ := rfl

end algebra

theorem value_constant (χ : Character x B) (j : k →+* R)
    (u : R →+* k) (w : R →+* K) (d : ℕ)
    (hd : Nat.card K = Nat.card k ^ d) :
    (χ.pull (j.comp u) x).value w = (χ.value u)^d := by
  rw [value_pull]
  exact χ.value_extend u (w.comp j) d hd

end Character
end
end GL3LLC.AffineEtale
