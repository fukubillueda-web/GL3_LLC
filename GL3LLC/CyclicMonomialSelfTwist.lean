import GL3LLC.SelfTwistBound
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
import Mathlib.GroupTheory.Index

/-!
# Self-twists of induction from a normal subgroup of index three

If the quotient generator changes the inducing character by an invariant
nontrivial character, the conjugate weights form a geometric progression.
The operators of the generator and a suitable stabilizer element commute
up to scalars. Each operator intertwines the representation with a twist,
and evaluating the two characters separately gives nine distinct products.
-/

namespace GL3LLC.MonomialInduction.Frame

open CategoryTheory

variable {G H X : Type} [Group G] [Group H] [Fintype X] [MulAction G X]
  (D : Frame G H X) [D.i.range.Normal]
  (hcard : Fintype.card X = 3) (t : G) (ht : t ∉ D.i.range)
  (e : H ≃* H) (he : ∀ h, D.i (e h) = t * D.i h * t⁻¹)
  (χ ν : H →* ℂˣ) (hν : ∀ h, ν h = χ (e h) / χ h)
  (hne : ν ≠ 1) (hinv : ∀ h, ν (e h) = ν h)

include hcard ht in
private theorem cyclic_decomposition (g : G) :
    ∃ n : ℕ, ∃ h : H, g = t ^ n * D.i h := by
  have hs : MulAction.stabilizer G D.x = D.i.range := by
    ext u
    exact D.stab u
  have ho : MulAction.orbit G D.x = Set.univ :=
    Set.eq_univ_of_forall fun y => ⟨D.s y, D.hs y⟩
  have hc : Nat.card (G ⧸ D.i.range) = 3 := by
    change D.i.range.index = 3
    rw [← hs, MulAction.index_stabilizer, ho, Set.ncard_univ, Nat.card_eq_fintype_card, hcard]
  let q := QuotientGroup.mk' D.i.range
  have hne : q t ≠ 1 := mt (QuotientGroup.eq_one_iff t).mp ht
  have hm : q g ∈ Submonoid.powers (q t) := mem_powers_of_prime_card hc hne
  obtain ⟨n, hn⟩ := (Submonoid.mem_powers_iff _ _).mp hm
  rw [← map_pow] at hn
  obtain ⟨h, hh⟩ := (QuotientGroup.eq (s := D.i.range) (a := t ^ n) (b := g)).mp hn
  exact ⟨n, h, by rw [hh, mul_inv_cancel_left]⟩

omit [D.i.range.Normal] in
include he hν hinv in
private theorem cyclic_weight (n : ℕ) (h : H) :
    (D.rep χ).ρ (D.i h) ((D.rep χ).ρ (t ^ n) (D.basis χ D.x)) =
      (↑((ν h)⁻¹ ^ n * χ h) : ℂ) • (D.rep χ).ρ (t ^ n) (D.basis χ D.x) := by
  induction n generalizing h with
  | zero => simp
  | succ n ih =>
    obtain ⟨u, rfl⟩ := e.surjective h
    have hu : D.i (e u) * t = t * D.i u := by rw [he, inv_mul_cancel_right]
    have hχ : χ (e u) = ν u * χ u := by rw [hν, div_mul_cancel]
    rw [pow_succ', map_mul, Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, hu,
      map_mul, Module.End.mul_apply, ih, map_smul, hinv, hχ, pow_succ, mul_assoc,
      inv_mul_cancel_left]

include hcard ht he hν hinv in
private theorem cyclic_basis_weight (y : X) :
    ∃ n : ℕ, ∀ h : H, (D.rep χ).ρ (D.i h) (D.basis χ y) =
      (↑((ν h)⁻¹ ^ n * χ h) : ℂ) • D.basis χ y := by
  obtain ⟨n, u, hu⟩ := D.cyclic_decomposition hcard t ht (D.s y)
  have hy := D.hs y
  rw [hu, mul_smul, D.i_smul_x] at hy
  refine ⟨n, fun h => ?_⟩
  have h0 := D.cyclic_weight t e he χ ν hν hinv n h
  rw [D.rep_basis χ (t ^ n), hy, map_smul, smul_comm] at h0
  exact smul_right_injective _ (χ (D.cocycle (t ^ n) D.x)).ne_zero h0

include hcard ht he hν hinv in
private theorem cyclic_commutators :
    (∀ h : H, (D.rep χ).ρ t * (D.rep χ).ρ (D.i h) =
      (ν h : ℂ) • ((D.rep χ).ρ (D.i h) * (D.rep χ).ρ t)) ∧
    ∀ h k : H, (D.rep χ).ρ (D.i h) * (D.rep χ).ρ (D.i k) =
      (D.rep χ).ρ (D.i k) * (D.rep χ).ρ (D.i h) := by
  constructor
  · intro h
    have hw : (D.rep χ).ρ (D.i (e h)) = (ν h : ℂ) • (D.rep χ).ρ (D.i h) := by
      apply (D.basis χ).ext
      intro y
      obtain ⟨n, hweight⟩ := D.cyclic_basis_weight hcard t ht e he χ ν hν hinv y
      have hχ : χ (e h) = ν h * χ h := by rw [hν, div_mul_cancel]
      rw [LinearMap.smul_apply, hweight, hweight, hinv, hχ, mul_left_comm, Units.val_mul,
        mul_smul]
    rw [← map_mul, ← show D.i (e h) * t = t * D.i h by rw [he, inv_mul_cancel_right],
      map_mul, hw, smul_mul_assoc]
  · intro h k
    apply (D.basis χ).ext
    intro y
    obtain ⟨n, hweight⟩ := D.cyclic_basis_weight hcard t ht e he χ ν hν hinv y
    simp only [Module.End.mul_apply, hweight, map_smul]
    exact smul_comm _ _ _

include hcard ht in
/-- If an invertible group operator commutes up to a scalar with both the
stabilizer and the generator, the scalars give a character on the whole group. -/
private theorem selfTwist_of_commutators (V : FDRep ℂ G) [Nontrivial V]
    (a : G) (z : ℂˣ) (μ : H →* ℂˣ)
    (htz : V.ρ a * V.ρ t = (z : ℂ) • (V.ρ t * V.ρ a))
    (hμ : ∀ h, V.ρ a * V.ρ (D.i h) = (μ h : ℂ) • (V.ρ (D.i h) * V.ρ a)) :
    ∃ f : SelfTwist.X V, f.val t = z ∧ ∀ h, f.val (D.i h) = μ h := by
  let P (g : G) (w : ℂˣ) := V.ρ a * V.ρ g = (w : ℂ) • (V.ρ g * V.ρ a)
  have h1 : P 1 1 := by simp [P]
  have hmul {g k : G} {u v : ℂˣ} (hg : P g u) (hk : P k v) : P (g * k) (u * v) := by
    unfold P at hg hk ⊢
    rw [map_mul, ← mul_assoc, hg, smul_mul_assoc, mul_assoc, hk, mul_smul_comm,
      ← mul_smul, Units.val_mul, mul_assoc]
  have hpow (n : ℕ) : P (t ^ n) (z ^ n) := by
    induction n with
    | zero => simpa using h1
    | succ n ih => rw [pow_succ, pow_succ]; exact hmul ih htz
  have hscalar (g : G) : ∃ w, P g w := by
    obtain ⟨n, h, rfl⟩ := D.cyclic_decomposition hcard t ht g
    exact ⟨_, hmul (hpow n) (hμ h)⟩
  have huniq {g : G} {u v : ℂˣ} (hu : P g u) (hv : P g v) : u = v := by
    have hn : V.ρ g * V.ρ a ≠ 0 := by
      rw [← map_mul, ← Representation.asGroupHom_apply]
      exact (Representation.asGroupHom V.ρ (g * a)).isUnit.ne_zero
    exact Units.ext (smul_left_injective ℂ hn (hu.symm.trans hv))
  choose f hf using hscalar
  let φ : G →* ℂˣ :=
    { toFun := f
      map_one' := huniq (hf 1) h1
      map_mul' := fun g k => huniq (hf (g * k)) (hmul (hf g) (hf k)) }
  refine ⟨⟨φ, ?_⟩, huniq (hf t) htz, fun h => huniq (hf (D.i h)) (hμ h)⟩
  let L : V ≃ₗ[ℂ] V := LinearEquiv.ofLinear (V.ρ a) (V.ρ a⁻¹)
    (by change V.ρ a * V.ρ a⁻¹ = 1; rw [← map_mul, mul_inv_cancel, map_one])
    (by change V.ρ a⁻¹ * V.ρ a = 1; rw [← map_mul, inv_mul_cancel, map_one])
  refine ⟨Action.mkIso L.toFGModuleCatIso (fun g => ?_)⟩
  ext : 1
  change V.ρ a * V.ρ g = ((f g : ℂ) • V.ρ g) * V.ρ a
  rw [smul_mul_assoc]
  exact hf g

include hcard ht he hν hne hinv in
/-- The two group operators produce independent self-twists, distinguished
by their values at the quotient generator and an element of the stabilizer. -/
theorem cyclic_selfTwists :
    ∃ (u : H) (f g : SelfTwist.X (D.rep χ)), ν u ≠ 1 ∧
      f.val t = 1 ∧ (∀ h, f.val (D.i h) = ν h) ∧
      g.val t = (ν u)⁻¹ ∧ ∀ h, g.val (D.i h) = 1 := by
  have hdim : 0 < Module.finrank ℂ (D.rep χ) := by rw [D.finrank_rep, hcard]; decide
  letI := Module.nontrivial_of_finrank_pos hdim
  obtain ⟨u, hu⟩ := not_forall.mp (mt (MonoidHom.ext (f := ν) (g := 1)) hne)
  obtain ⟨htc, hhc⟩ := D.cyclic_commutators hcard t ht e he χ ν hν hinv
  obtain ⟨f, hft, hfi⟩ := D.selfTwist_of_commutators hcard t ht (D.rep χ) t 1 ν
    (by rw [Units.val_one, one_smul]) htc
  obtain ⟨g, hgt, hgi⟩ := D.selfTwist_of_commutators hcard t ht (D.rep χ) (D.i u)
    (ν u)⁻¹ 1 (by
      rw [Units.val_inv_eq_inv_val, eq_comm, inv_smul_eq_iff₀ (ν u).ne_zero]
      exact htc u) (fun h => by simpa using hhc u h)
  exact ⟨u, f, g, hu, hft, hfi, hgt, hgi⟩

include hcard ht he hν hne hinv in
/-- A nontrivial invariant conjugate ratio in cyclic cubic induction gives
all nine possible self-twists. -/
theorem cyclic_selfTwist_card : Nat.card (SelfTwist.X (D.rep χ)) = 9 := by
  have hdim : Module.finrank ℂ (D.rep χ) = 3 := (D.finrank_rep χ).trans hcard
  have hpos : 0 < Module.finrank ℂ (D.rep χ) := hdim.symm ▸ (by decide : 0 < 3)
  letI := SelfTwist.fintype (D.rep χ) hpos
  rw [Nat.card_eq_fintype_card]
  refine le_antisymm ?_ ?_
  · simpa [hdim, hcard] using SelfTwist.card_le (D.rep χ) hpos
  obtain ⟨u, f, g, hu, hft, hfi, hgt, hgi⟩ :=
    D.cyclic_selfTwists hcard t ht e he χ ν hν hne hinv
  have hord : orderOf (ν u) = 3 := by
    apply orderOf_eq_prime _ hu
    have hf := SelfTwist.pow_finrank (D.rep χ) f.val f.property
    rw [hdim] at hf
    simpa only [MonoidHom.pow_apply, hfi, MonoidHom.one_apply] using
      DFunLike.congr_fun hf (D.i u)
  let p : Fin 3 × Fin 3 → SelfTwist.X (D.rep χ) := fun ij => f ^ ij.1.val * g ^ ij.2.val
  have hp : Function.Injective p := by
    rintro ⟨i, j⟩ ⟨k, l⟩ heq
    have hEq (x : G) := congrArg (fun a : SelfTwist.X (D.rep χ) => a.val x) heq
    apply Prod.ext
    · apply Fin.ext
      simpa only [p, Subgroup.coe_mul, Subgroup.coe_pow, MonoidHom.mul_apply,
        MonoidHom.pow_apply, hfi, hgi, one_pow, mul_one, pow_inj_mod, hord,
        Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt k.isLt] using hEq (D.i u)
    · apply Fin.ext
      simpa only [p, Subgroup.coe_mul, Subgroup.coe_pow, MonoidHom.mul_apply,
        MonoidHom.pow_apply, hft, hgt, one_pow, one_mul, pow_inj_mod, orderOf_inv, hord,
        Nat.mod_eq_of_lt j.isLt, Nat.mod_eq_of_lt l.isLt] using hEq t
  simpa using Fintype.card_le_of_injective p hp

end GL3LLC.MonomialInduction.Frame
