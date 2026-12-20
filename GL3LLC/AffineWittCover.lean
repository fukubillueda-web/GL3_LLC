import GL3LLC.AffineArtinSchreier
import GL3LLC.WittReciprocity

/-!
# The finite étale Artin–Schreier–Witt cover

Splitting off the last Witt coordinate reduces the next stage of
Frobenius minus the identity to a monic Artin–Schreier equation over
the previous cover. This also proves the universal property over
arbitrary characteristic-three algebras.
-/

open Polynomial

namespace GL3LLC.AffineEtale.ASW

open WittPolar

noncomputable section

local notation "W" => TruncatedWittVector 3

variable {R S : Type} [CommRing R] [CommRing S] {d : ℕ}

private abbrev cut : W (d + 1) R →+* W d R :=
  TruncatedWittVector.truncate (Nat.le_succ d)

private def snoc (x : W d R) (t : R) : W (d + 1) R :=
  TruncatedWittVector.mk 3 (Fin.snoc (α := fun _ => R) (fun i => x.coeff i) t)

omit [CommRing R] in
private theorem snoc_lower (x : W d R) (t : R) (i : Fin d) :
    (snoc x t).coeff i.castSucc = x.coeff i := by
  rw [snoc, TruncatedWittVector.coeff_mk, Fin.snoc_castSucc]

omit [CommRing R] in
private theorem snoc_last (x : W d R) (t : R) :
    (snoc x t).coeff (Fin.last d) = t := by
  rw [snoc, TruncatedWittVector.coeff_mk, Fin.snoc_last]

private theorem cut_coeff (x : W (d + 1) R) (i : Fin d) :
    (cut x).coeff i = x.coeff i.castSucc :=
  TruncatedWittVector.coeff_truncate (Nat.le_succ d) i x

private theorem cut_snoc (x : W d R) (t : R) : cut (snoc x t) = x := by
  ext1 i
  rw [cut_coeff, snoc_lower]

private theorem ext_step {x y : W (d + 1) R} (h : cut x = cut y)
    (e : x.coeff (Fin.last d) = y.coeff (Fin.last d)) : x = y := by
  ext1 i
  cases i using Fin.lastCases with
  | last => exact e
  | cast i => rw [← cut_coeff, ← cut_coeff, h]

private theorem snoc_cut (x : W (d + 1) R) : snoc (cut x) (x.coeff (Fin.last d)) = x :=
  ext_step (cut_snoc _ _) (snoc_last _ _)

private theorem cut_map (f : R →+* S) (x : W (d + 1) R) :
    cut (mapW _ f x) = mapW _ f (cut x) := (mapW_truncate d f _ x).symm

private theorem map_snoc (f : R →+* S) (x : W d R) (t : R) :
    mapW _ f (snoc x t) = snoc (mapW _ f x) (f t) := by
  apply ext_step
  · rw [cut_map, cut_snoc, cut_snoc]
  rw [mapW_coeff, snoc_last, snoc_last]

private theorem snoc_V (d : ℕ) (x : WittVector 3 R) :
    WittVector.truncate (d + 1) (WittVector.verschiebung^[d] x) =
      snoc (0 : W d R) (x.coeff 0) := by
  ext1 i
  rw [WittVector.coeff_truncate]
  cases i using Fin.lastCases with
  | last =>
    rw [snoc_last, Fin.val_last]
    simpa only [zero_add] using WittVector.iterate_verschiebung_coeff x d 0
  | cast i =>
    rw [snoc_lower, TruncatedWittVector.coeff_zero]
    exact WittVector.iterate_verschiebung_coeff_eq_zero _ i.isLt

private theorem snoc_add (d : ℕ) (s t : R) :
    snoc (0 : W d R) (s + t) = snoc (0 : W d R) s + snoc (0 : W d R) t := by
  let u := WittVector.mk 3 (fun _ => s)
  let v := WittVector.mk 3 (fun _ => t)
  have h (r : ℕ) : WittVector.verschiebung^[r] (u + v) =
      WittVector.verschiebung^[r] u + WittVector.verschiebung^[r] v := by
    induction r with
    | zero => rfl
    | succ r ih => simp only [Function.iterate_succ_apply', ih, map_add]
  have he := congrArg (WittVector.truncate (d + 1)) (h d)
  rw [map_add, snoc_V, snoc_V, snoc_V, WittVector.add_coeff_zero] at he
  exact he

private theorem snoc_split (x : W d R) (t : R) :
    snoc x t = snoc x 0 + snoc (0 : W d R) t := by
  let a := snoc x 0
  let b := snoc (0 : W d R) t
  have h (j : ℕ) : a.out.coeff j = 0 ∨ b.out.coeff j = 0 := by
    by_cases hj : j < d + 1
    · change a.out.coeff (⟨j,hj⟩ : Fin (d+1)).val = 0 ∨ b.out.coeff (⟨j,hj⟩ : Fin (d+1)).val = 0
      rw [TruncatedWittVector.coeff_out, TruncatedWittVector.coeff_out]
      generalize (⟨j,hj⟩ : Fin (d+1)) = i
      cases i using Fin.lastCases with
      | last => exact Or.inl (snoc_last _ _)
      | cast i => exact Or.inr ((snoc_lower _ _ _).trans (TruncatedWittVector.coeff_zero _ _ _ i))
    exact Or.inl (dif_neg hj)
  apply ext_step
  · rw [map_add, cut_snoc, cut_snoc, cut_snoc, add_zero]
  change (snoc x t).coeff (Fin.last d) = (a.out + b.out).coeff (Fin.last d).val
  rw [WittVector.coeff_add_of_disjoint _ _ _ h, TruncatedWittVector.coeff_out,
    TruncatedWittVector.coeff_out, snoc_last]
  unfold a b
  rw [snoc_last, snoc_last, zero_add]

private theorem add_last (x : W (d + 1) R) (t : R) :
    (x + snoc (0 : W d R) t).coeff (Fin.last d) = x.coeff (Fin.last d) + t := by
  conv_lhs => rw [← snoc_cut x, snoc_split, add_assoc, ← snoc_add, ← snoc_split, snoc_last]

/-- The new Artin–Schreier parameter, computed in the previous cover. -/
private def step (a : W (d + 1) R) (y : W d R) : R :=
  (snoc y 0 + a).coeff (Fin.last d)

private theorem map_step (f : R →+* S) (a : W (d + 1) R) (y : W d R) :
    f (step a y) = step (mapW _ f a) (mapW _ f y) := by
  rw [step, step, ← mapW_coeff _ f, map_add, map_snoc, map_zero]

private theorem map_alg [Algebra R S] {T : Type} [CommRing T] [Algebra R T]
    (f : S →ₐ[R] T) (a : W d R) :
    mapW _ f.toRingHom (mapW _ (algebraMap R S) a) = mapW _ (algebraMap R T) a := by
  ext1 i
  simp only [mapW_coeff, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, f.commutes]

private def Sol [CharP S 3] [Algebra R S] (a : W d R) (x : W d S) : Prop :=
  mapW _ (_root_.frobenius S 3) x - x = mapW _ (algebraMap R S) a

/-- One more Witt coordinate requires one more ordinary Artin–Schreier root. -/
private theorem sol_step [CharP S 3] [Algebra R S] (a : W (d + 1) R) (x : W (d + 1) S) :
    Sol a x ↔ Sol (cut a) (cut x) ∧
      x.coeff (Fin.last d) ^ 3 = x.coeff (Fin.last d) +
        step (mapW _ (algebraMap R S) a) (cut x) := by
  have he : (mapW _ (algebraMap R S) a + x).coeff (Fin.last d) =
      x.coeff (Fin.last d) + step (mapW _ (algebraMap R S) a) (cut x) := by
    conv_lhs => rw [← snoc_cut x, snoc_split, ← add_assoc, add_last]
    rw [step, add_comm, add_comm (snoc _ _)]
  unfold Sol
  rw [sub_eq_iff_eq_add, sub_eq_iff_eq_add]
  constructor
  · intro h
    have hc := congrArg cut h
    rw [cut_map, map_add, cut_map] at hc
    have ht := congrArg (TruncatedWittVector.coeff (Fin.last d)) h
    rw [he, mapW_coeff, frobenius_def] at ht
    exact ⟨hc, ht⟩
  rintro ⟨hc, ht⟩
  apply ext_step
  · rw [cut_map, map_add, cut_map, hc]
  rw [he, mapW_coeff, frobenius_def, ht]

private theorem Sol.map [Algebra R S] [CharP S 3] {T : Type} [CommRing T] [Algebra R T]
    [CharP T 3] {a : W d R} {y : W d S} (h : Sol a y) (f : S →ₐ[R] T) :
    Sol a (mapW _ f.toRingHom y) := by
  have he : mapW _ f.toRingHom (mapW _ (_root_.frobenius S 3) y) =
      mapW _ (_root_.frobenius T 3) (mapW _ f.toRingHom y) := by
    ext1 i
    simp only [mapW_coeff, frobenius_def, map_pow]
  unfold Sol at *
  rw [← he, ← map_sub, h, map_alg]

private theorem map_composite {T : Type} [CommRing T] (f : R →+* S) (g : S →+* T)
    (x : W d R) : mapW _ (g.comp f) x = mapW _ g (mapW _ f x) := by
  ext1 i
  rfl

private theorem lift_layer {A : Type} [CommRing A] [Algebra R A] [Algebra R S]
    (a : A) (f : A →ₐ[R] S) (y : S) (he : y ^ 3 = y + f a) :
    ∃ g : AdjoinRoot (AS.poly a) →ₐ[R] S,
      (∀ t, g (AdjoinRoot.of _ t) = f t) ∧ g (AdjoinRoot.root _) = y := by
  have hp : eval₂ f.toRingHom y (AS.poly a) = 0 := by
    rw [AS.poly, eval₂_sub, eval₂_pow, eval₂_X, eval₂_add, eval₂_X, eval₂_C, he]
    exact sub_self _
  exact ⟨AdjoinRoot.liftAlgHom _ f y hp,
    AdjoinRoot.liftAlgHom_of _ f y hp, AdjoinRoot.liftAlgHom_root _ f y hp⟩

/-- The universal property includes solutions over rings with nilpotents. -/
private def Universal (a : W d R) (A : Cover R) (z : W d A.S) : Prop :=
  ∀ (S : Type) [CommRing S] [Algebra R S] [CharP S 3] (x : W d S),
    Sol a x → ∃! t : A.S →ₐ[R] S, mapW _ t.toRingHom z = x

private theorem layer_fibers (A : Cover R) (a : A.S) (hf : ∀ x : Point R, Nonempty (Fiber x A))
    (x : Point R) : Nonempty (AdjoinRoot (AS.poly a) →ₐ[R] x.Ω) := by
  obtain ⟨f⟩ := hf x
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_root (AS.poly (f a)) (by rw [AS.degree_poly]; norm_num)
  simp only [IsRoot.def, AS.poly, eval_sub, eval_pow, eval_X, eval_add, eval_C,
    sub_eq_zero] at hy
  obtain ⟨g, _⟩ := lift_layer a f y hy
  exact ⟨g⟩

private theorem universal_step (a : W (d + 1) R) (A : Cover R) (z : W d A.S)
    (hu : Universal (cut a) A z) (S : Type) [CommRing S] [Algebra R S] [CharP S 3]
    (x : W (d + 1) S) (hx : Sol a x) :
    let P := AS.poly (step (mapW _ (algebraMap R A.S) a) z)
    ∃! g : AdjoinRoot P →ₐ[R] S,
      mapW _ g.toRingHom (snoc (mapW _ (AdjoinRoot.of P) z) (AdjoinRoot.root P)) = x := by
  let b := step (mapW _ (algebraMap R A.S) a) z
  let P := AS.poly b
  let inc := IsScalarTower.toAlgHom R A.S (AdjoinRoot P)
  obtain ⟨hx', ht⟩ := (sol_step a x).mp hx
  obtain ⟨f, hf, hf'⟩ := hu S (cut x) hx'
  have he : x.coeff (Fin.last d) ^ 3 = x.coeff (Fin.last d) + f b := by
    have h : f b = step (mapW _ (algebraMap R S) a) (cut x) := by
      change f.toRingHom (step _ _) = _
      rw [map_step, map_alg, hf]
    rwa [h]
  obtain ⟨g, hg, hg'⟩ := lift_layer b f _ he
  have hgf : g.comp inc = f := AlgHom.ext hg
  have map_g (k : AdjoinRoot P →ₐ[R] S) :
      mapW _ k.toRingHom (snoc (mapW _ (AdjoinRoot.of P) z) (AdjoinRoot.root P)) =
      snoc (mapW _ (k.comp inc).toRingHom z) (k (AdjoinRoot.root P)) := by
    rw [map_snoc, ← map_composite]
    rfl
  refine ⟨g, ?_, ?_⟩
  · refine (map_g g).trans ?_
    rw [hgf, hf, hg', snoc_cut]
  intro k hk
  rw [map_g] at hk
  have hprev : k.comp inc = f := by
    apply hf'
    rw [← hk, cut_snoc]
  have hroot : k (AdjoinRoot.root P) = g (AdjoinRoot.root P) := by
    rw [hg', ← hk, snoc_last]
  have hkg : k.toRingHom = g.toRingHom :=
    AdjoinRoot.ringHom_ext (p := P) (congrArg AlgHom.toRingHom (hprev.trans hgf.symm)) hroot
  exact AlgHom.ext fun t => DFunLike.congr_fun hkg t

variable [CharP R 3] [IsDomain R]

private theorem torsor_length (d : ℕ) (a : W d R) :
    ∃ (A : Cover R) (z : W d A.S) (_ : CharP A.S 3),
      Sol a z ∧ Universal a A z ∧ ∀ x : Point R, Nonempty (Fiber x A) := by
  induction d with
  | zero =>
    let A : Cover R := { S := R }
    refine ⟨A, 0, inferInstanceAs (CharP R 3), ?_, ?_, fun x => ⟨Algebra.ofId R x.Ω⟩⟩
    · exact TruncatedWittVector.ext fun i => Fin.elim0 i
    intro S _ _ _ x _
    exact ⟨Algebra.ofId R S, TruncatedWittVector.ext fun i => Fin.elim0 i,
      fun f _ => AlgHom.ext fun r => f.commutes r⟩
  | succ d ih =>
    obtain ⟨A, z, p, hz, hu, hf⟩ := ih (cut a)
    let b := step (mapW _ (algebraMap R A.S) a) z
    let P := AS.poly b
    letI : Module.Finite A.S (AdjoinRoot P) := (AdjoinRoot.powerBasis' (AS.monic b)).finite
    letI : Algebra.Etale A.S (AdjoinRoot P) := AS.etale b
    let B : Cover R := {
      S := AdjoinRoot P
      finite := Module.Finite.trans A.S _
      etale := Algebra.Etale.comp R A.S _ }
    have hf' : ∀ x : Point R, Nonempty (Fiber x B) := layer_fibers A b hf
    haveI : Nontrivial B.S := (hf' (genericPoint R)).some.toRingHom.domain_nontrivial
    haveI : CharP B.S 3 := CharP.of_ringHom_of_ne_zero (algebraMap R B.S) 3 (by decide)
    let inc : A.S →ₐ[R] B.S := IsScalarTower.toAlgHom R A.S (AdjoinRoot P)
    let y : B.S := AdjoinRoot.root P
    refine ⟨B, snoc (mapW _ inc.toRingHom z) y, inferInstance, ?_,
      universal_step a A z hu, hf'⟩
    rw [sol_step, cut_snoc, snoc_last]
    refine ⟨hz.map inc, ?_⟩
    have he : y ^ 3 = y + inc.toRingHom b := AS.equation b
    unfold b at he
    rwa [map_step, map_alg] at he

/-- The Artin–Schreier–Witt equations define a finite étale cover with
a lift at every geometric point. Its universal solution represents the
functor of solutions on all characteristic-three algebras over the base. -/
theorem torsor (n : ℕ) (a : TruncatedWittVector 3 (n + 1) R) :
    ∃ (A : Cover R) (z : TruncatedWittVector 3 (n + 1) A.S) (_ : CharP A.S 3),
      mapW _ (_root_.frobenius A.S 3) z - z = mapW _ (algebraMap R A.S) a ∧
      (∀ (S : Type) [CommRing S] [Algebra R S] [CharP S 3]
        (x : TruncatedWittVector 3 (n + 1) S),
        mapW _ (_root_.frobenius S 3) x - x = mapW _ (algebraMap R S) a →
        ∃! t : A.S →ₐ[R] S, mapW _ t.toRingHom z = x) ∧
      ∀ p : Point R, Nonempty (Fiber p A) :=
  torsor_length (n + 1) a

end

end GL3LLC.AffineEtale.ASW
