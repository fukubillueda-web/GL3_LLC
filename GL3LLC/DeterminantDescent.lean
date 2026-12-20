import GL3LLC.DeterminantDescentOperators
import GL3LLC.DeterminantDescentScalar

/-!
# Descent with prescribed determinant

The normalized intertwiners multiply up to a scalar on the finite quotient.
Coprimality makes this cocycle a coboundary among roots of unity, so the
corrected operators retain the prescribed determinant. The same coprimality
forces any two extensions on the fixed underlying space to coincide.
-/

namespace GL3LLC.DeterminantDescent

open CubicInductionConstant

variable {G : Type} [Group G] (N : Subgroup G) [N.Normal] (V : FDRep ℂ N)

/-- The scalar comparing two products depends only on the two cosets.
One may change the first lift on the left and the second on the right. -/
private theorem exists_factor [Nontrivial V]
    (hV : ∀ U : Submodule ℂ V, (∀ n v, v ∈ U → V.ρ n v ∈ U) → U = ⊥ ∨ U = ⊤)
    (T : G → (Module.End ℂ V)ˣ) (hT : ∀ g, Intertwines V g (T g))
    (hleft : ∀ (x : N) (g : G), T (x.val * g) = V.ρ.toHomUnits x * T g)
    (hright : ∀ (g : G) (x : N), T (g * x.val) = T g * V.ρ.toHomUnits x) :
    ∃ c : (G ⧸ N) → (G ⧸ N) → ℂˣ, ∀ g h : G,
      T g * T h = scalar V (c (g : G ⧸ N) (h : G ⧸ N)) * T (g * h) := by
  choose c hc using fun a b : G ⧸ N =>
    Intertwines.compare hV ((hT a.out).mul (hT b.out)) (hT (a.out * b.out))
  have haux (a b : G ⧸ N) (x y : N) :
      T (x.val * a.out) * T (b.out * y.val) =
        scalar V (c a b) * T ((x.val * a.out) * (b.out * y.val)) := by
    rw [hleft, hright, mul_assoc x.val, ← mul_assoc a.out, hleft, hright, mul_assoc,
      ← mul_assoc (T a.out), hc]
    simp only [← mul_assoc]
    rw [(scalar_commute V _ _).eq]
  refine ⟨c, fun g h => ?_⟩
  let a : G ⧸ N := g
  let b : G ⧸ N := h
  have hx : g * a.out⁻¹ ∈ N := by
    apply (QuotientGroup.eq_one_iff _).mp
    change QuotientGroup.mk' N (g * a.out⁻¹) = 1
    rw [map_mul, map_inv, QuotientGroup.mk'_apply, QuotientGroup.mk'_apply,
      QuotientGroup.out_eq']
    exact mul_inv_cancel a
  have hy : b.out⁻¹ * h ∈ N := QuotientGroup.eq.mp (QuotientGroup.out_eq' b)
  have he := haux a b ⟨_, hx⟩ ⟨_, hy⟩
  simp only [inv_mul_cancel_right, mul_inv_cancel_left] at he
  exact he

private theorem factor_cocycle [Nontrivial V] (T : G → (Module.End ℂ V)ˣ)
    (c : (G ⧸ N) → (G ⧸ N) → ℂˣ)
    (hmul : ∀ g h : G, T g * T h = scalar V (c g h) * T (g * h)) :
    ∀ a b d, c a b * c (a * b) d = c b d * c a (b * d) := by
  intro a b d
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective a
  obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective b
  obtain ⟨k, rfl⟩ := QuotientGroup.mk_surjective d
  apply scalar_injective V
  rw [map_mul, map_mul, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul]
  apply mul_right_cancel (b := T (g * h * k))
  rw [mul_assoc, ← hmul, ← mul_assoc, ← hmul, mul_assoc (T g), hmul h k,
    ← mul_assoc (T g), ← (scalar_commute V _ _).eq, mul_assoc _ (T g),
    hmul g (h * k), ← mul_assoc, mul_assoc g]

omit [N.Normal] in
private theorem factor_pow (T : G → (Module.End ℂ V)ˣ) (ω : G →* ℂˣ)
    (hdet : ∀ g, det V (T g) = ω g) (c : (G ⧸ N) → (G ⧸ N) → ℂˣ)
    (hmul : ∀ g h : G, T g * T h = scalar V (c g h) * T (g * h)) :
    ∀ a b, c a b ^ Module.finrank ℂ V = 1 := by
  intro a b
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective a
  obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective b
  have he := congrArg (det V) (hmul g h)
  rw [map_mul, map_mul, det_scalar, hdet, hdet, hdet, map_mul] at he
  exact mul_eq_right.mp he.symm

/-- Correct the intertwiners by a scalar on cosets. Multiplication on
the right by a subgroup element is unchanged by this correction. -/
private theorem corrected (T : G → (Module.End ℂ V)ˣ) (ω : G →* ℂˣ)
    (hdet : ∀ g, det V (T g) = ω g)
    (hright : ∀ (g : G) (x : N), T (g * x.val) = T g * V.ρ.toHomUnits x)
    (c : (G ⧸ N) → (G ⧸ N) → ℂˣ)
    (hmul : ∀ g h : G, T g * T h = scalar V (c g h) * T (g * h))
    (q : (G ⧸ N) → ℂˣ) (hq : ∀ a, q a ^ Module.finrank ℂ V = 1)
    (hc : ∀ a b, c a b = q a * q b / q (a * b)) :
    ∃ R : G →* (Module.End ℂ V)ˣ, (∀ x : N, R x.val = V.ρ.toHomUnits x) ∧
      ∀ g, det V (R g) = ω g := by
  let D (g : G) := scalar V (q g)⁻¹ * T g
  have hm (g h : G) : D (g * h) = D g * D h := by
    have hq' : (q g)⁻¹ * (q h)⁻¹ * c g h = (q (g * h : G))⁻¹ := by
      rw [hc, QuotientGroup.mk_mul, ← mul_inv, div_eq_mul_inv, inv_mul_cancel_left]
    unfold D
    rw [mul_assoc _ (T g), ← mul_assoc (T g), ← (scalar_commute V _ _).eq,
      mul_assoc _ (T g), hmul, ← mul_assoc, ← mul_assoc,
      ← map_mul, ← map_mul, hq']
  let R : G →* (Module.End ℂ V)ˣ := MonoidHom.mk' D hm
  refine ⟨R, ?_, ?_⟩
  · intro x
    have hx : (x.val : G ⧸ N) = 1 := (QuotientGroup.eq_one_iff _).mpr x.property
    have he : R (1 * x.val) = R 1 * V.ρ.toHomUnits x := by
      change D (1 * x.val) = D 1 * V.ρ.toHomUnits x
      unfold D
      rw [hright, QuotientGroup.mk_mul, hx, mul_one, mul_assoc]
    simpa only [one_mul, map_one] using he
  · intro g
    change det V (scalar V (q g)⁻¹ * T g) = ω g
    rw [map_mul, det_scalar, inv_pow, hq, inv_one, one_mul, hdet]

omit [N.Normal] in
private theorem extension_intertwines (ρ : Representation ℂ G V)
    (hρ : ∀ x : N, ρ x.val = V.ρ x) (g : G) :
    Intertwines V g (ρ.toHomUnits g) := by
  intro x y hxy
  apply Units.ext
  change ρ g * V.ρ x = V.ρ y * ρ g
  rw [← hρ, ← hρ, ← map_mul, ← map_mul, hxy]

/-- Equal determinants and equality on the subgroup force equality on all
of `G`. The scalar relating the operators at `g` has order dividing both
the index and the dimension. -/
theorem unique [Nontrivial V]
    (hV : ∀ U : Submodule ℂ V, (∀ n v, v ∈ U → V.ρ n v ∈ U) → U = ⊥ ∨ U = ⊤)
    (hcop : N.index.Coprime (Module.finrank ℂ V))
    (ρ σ : Representation ℂ G V) (hρ : ∀ x : N, ρ x.val = V.ρ x)
    (hσ : ∀ x : N, σ x.val = V.ρ x)
    (hdet : ∀ g, LinearMap.det (ρ g) = LinearMap.det (σ g)) : ρ = σ := by
  apply MonoidHom.ext
  intro g
  obtain ⟨u, hu⟩ := Intertwines.compare hV (extension_intertwines N V ρ hρ g)
    (extension_intertwines N V σ hσ g)
  have hd : u ^ Module.finrank ℂ V = 1 := by
    have he : det V (ρ.toHomUnits g) = det V (σ.toHomUnits g) := Units.ext (hdet g)
    rw [hu, map_mul, det_scalar] at he
    exact mul_eq_right.mp he
  have hi : u ^ N.index = 1 := by
    let x : N := ⟨g ^ N.index, N.pow_index_mem g⟩
    have he : ρ.toHomUnits g ^ N.index = σ.toHomUnits g ^ N.index := by
      rw [← map_pow, ← map_pow]
      exact Units.ext ((hρ x).trans (hσ x).symm)
    rw [hu, (scalar_commute V u _).mul_pow, ← map_pow] at he
    apply scalar_injective V
    rw [map_one]
    exact mul_eq_right.mp he
  have hu1 : u = 1 := by
    apply orderOf_eq_one_iff.mp
    apply Nat.eq_one_of_dvd_one
    rw [← hcop.gcd_eq_one]
    exact Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hi) (orderOf_dvd_of_pow_eq_one hd)
  rw [hu1, map_one, one_mul] at hu
  exact congrArg Units.val hu

/-- Descent with prescribed determinant, on the original vector space.
This is the representation-theoretic assertion of
`prop:general-determinant-descent` in the manuscript. -/
theorem exists_unique [Finite (G ⧸ N)]
    (hV : ∀ U : Submodule ℂ V, (∀ n v, v ∈ U → V.ρ n v ∈ U) → U = ⊥ ∨ U = ⊤)
    (hdim : 0 < Module.finrank ℂ V)
    (hinv : ∀ g : G, ∃ A : (Module.End ℂ V)ˣ, ∀ x y : N,
      g * x.val = y.val * g → A.val * V.ρ x = V.ρ y * A.val)
    (ω : G →* ℂˣ) (hω : ∀ x : N, ω x.val = determinantCharacter V x)
    (hcop : N.index.Coprime (Module.finrank ℂ V)) :
    ∃! ρ : Representation ℂ G V, (∀ x : N, ρ x.val = V.ρ x) ∧
      ∀ g, LinearMap.det (ρ g) = (ω g : ℂ) := by
  letI : Nontrivial V := Module.nontrivial_of_finrank_pos hdim
  obtain ⟨T, hT, hdet, hleft, hright⟩ := exists_operators V hdim hinv ω hω
  obtain ⟨c, hc⟩ := exists_factor N V hV T hT hleft hright
  have hcard : (Nat.card (G ⧸ N)).Coprime (Module.finrank ℂ V) := by
    rwa [← N.index_eq_card]
  obtain ⟨q, hq, hδ⟩ := coboundary _ hcard c (factor_cocycle N V T c hc)
    (factor_pow N V T ω hdet c hc)
  obtain ⟨R, hR, hd⟩ := corrected N V T ω hdet hright c hc q hq hδ
  let ρ : Representation ℂ G V := (Units.coeHom _).comp R
  have hρ (x : N) : ρ x.val = V.ρ x := congrArg Units.val (hR x)
  have hdetρ (g : G) : LinearMap.det (ρ g) = (ω g : ℂ) := congrArg Units.val (hd g)
  exact ⟨ρ, ⟨hρ, hdetρ⟩, fun σ hσ =>
    unique N V hV hcop σ ρ hσ.1 hρ fun g => (hσ.2 g).trans (hdetρ g).symm⟩

end GL3LLC.DeterminantDescent
