import GL3LLC.WeilDeligneBlocks

/-!
# Centered Weil–Deligne blocks in arbitrary finite dimension

For L4000, retain the actual complex representation on every summand.
The classical input uses exponents 0 through m. The centered convention in
the manuscript follows by a half-integral unramified twist on each summand.
The classification in dimension three used in the main proof is unchanged.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.Full.GeneralBlocks

open LocalWeil
noncomputable section

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- Both the number of summands and their lengths are positive. -/
structure Family (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] where
  n : ℕ
  m : Fin (n+1) → ℕ
  V : Fin (n+1) → FDRep ℂ (W F)
  sm : ∀ i, smooth F (V i)
  irr : ∀ i, LocalWeil.Irreducible F (V i)

/-- A permutation of the blocks and actual isomorphisms of their Weil factors. -/
def Equivalent (A B : Family F) : Prop :=
  ∃ e : Fin (A.n+1) ≃ Fin (B.n+1), ∀ i, A.m i = B.m (e i) ∧
    ∃ T : A.V i ≃ₗ[ℂ] B.V (e i), ∀ (g : W F) (v : A.V i),
      T ((A.V i).ρ g v) = (B.V (e i)).ρ g (T v)

/-- Rows are the coordinates of a vector in the direct sum. Monodromy shifts
each copy of a Weil factor to the next one and kills its last copy. -/
def Realizes (D : Parameter F) (A : Family F) (w : ℕ → ℕ → ℂ) : Prop :=
  ∃ T : D.rep ≃ₗ[ℂ] ((i : Fin (A.n+1)) → Fin (A.m i+1) → A.V i),
    (∀ g v i j, T (D.rep.ρ g v) i j =
      ((residueCard F : ℂ) ^ (-(degree F g : ℂ) * w (A.m i) j.val)) •
        (A.V i).ρ g (T v i j)) ∧
    (∀ v i, T (D.N v) i 0 = 0) ∧
    (∀ v i (j : Fin (A.m i)), T (D.N v) i j.succ = T v i j.castSucc)

def uncentered (_ j : ℕ) : ℂ := j

/-- Classical structure theorem in the convention of Definition 11.6.1
and Proposition 11.6.2 (see CitedInputSources.generalBlocks). -/
axiom uncentered_blocks (D : Parameter F) (h : 0 < D.dim) :
    (∃ A, Realizes D A uncentered) ∧
    ∀ A B, Realizes D A uncentered → Realizes D B uncentered → Equivalent A B

def normPower (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (s : ℂ) : W F →* ℂˣ where
  toFun g := Units.mk0 ((residueCard F : ℂ) ^ (-(degree F g : ℂ) * s))
    (Complex.cpow_ne_zero_iff.mpr (.inl (residue_ne_zero F)))
  map_one' := by
    have he := degree_mul F 1 1
    rw [one_mul] at he
    apply Units.ext
    simp [show degree F 1 = 0 by omega]
  map_mul' g k := by
    apply Units.ext
    simp only [Units.val_mk0, Units.val_mul, degree_mul, Int.cast_add, neg_add, add_mul,
      Complex.cpow_add _ _ (residue_ne_zero F)]

def shift (A : Family F) (s : ℕ → ℂ) : Family F where
  n := A.n
  m := A.m
  V i := MonomialInduction.twist (A.V i) (normPower F (s (A.m i)))
  sm i := smooth_unramified_twist F _ (A.sm i) _ (by
    intro g hg
    apply Units.ext
    simp [normPower, (degree_zero_iff F g).mpr hg])
  irr i := CubicWeil.irreducible_twist F _ _ (A.irr i)

theorem reweight {D : Parameter F} {A : Family F} {u w : ℕ → ℕ → ℂ}
    (h : Realizes D A u) (s : ℕ → ℂ) (he : ∀ m j, u m j = w m j + s m) :
    Realizes D (shift A s) w := by
  obtain ⟨T,ht,hz,hn⟩ := h
  refine ⟨T,?_,hz,hn⟩
  intro g v i j
  change T (D.rep.ρ g v) i j =
    ((residueCard F : ℂ) ^ (-(degree F g : ℂ) * w (A.m i) j.val)) •
      (((residueCard F : ℂ) ^ (-(degree F g : ℂ) * s (A.m i))) • (A.V i).ρ g (T v i j))
  rw [ht, he, mul_add, Complex.cpow_add _ _ (residue_ne_zero F), mul_smul]

theorem cancel_shift {A B : Family F} {s : ℕ → ℂ}
    (h : Equivalent (shift A s) (shift B s)) : Equivalent A B := by
  obtain ⟨e,he⟩ := h
  refine ⟨e, fun i => ?_⟩
  obtain ⟨hm,T,hT⟩ := he i
  change A.m i = B.m (e i) at hm
  let U : A.V i ≃ₗ[ℂ] B.V (e i) := T
  refine ⟨hm,U,fun g v => ?_⟩
  have hi := hT g v
  change U ((normPower F (s (A.m i)) g : ℂ) • (A.V i).ρ g v) =
    (normPower F (s (B.m (e i))) g : ℂ) • (B.V (e i)).ρ g (U v) at hi
  rw [map_smul,← hm] at hi
  exact smul_right_injective _ (normPower F (s (A.m i)) g).ne_zero hi

/-- L4000 in arbitrary dimension, with the exact weights j − (a−1)/2. -/
theorem centered_blocks (D : Parameter F) (h : 0 < D.dim) :
    (∃ A, Realizes D A weight) ∧
    ∀ A B, Realizes D A weight → Realizes D B weight → Equivalent A B := by
  obtain ⟨⟨A,ha⟩,hu⟩ := uncentered_blocks D h
  refine ⟨⟨_,reweight ha (fun m => m / (2:ℂ)) ?_⟩,?_⟩
  · intro m j
    simp [uncentered,weight]
  · intro B C hb hc
    have he (m j : ℕ) : weight m j = uncentered m j + (-(m:ℂ) / 2) := by
      unfold weight uncentered
      ring
    exact cancel_shift (hu _ _ (reweight hb _ he) (reweight hc _ he))

/-- L4020 for an arbitrary number of blocks of arbitrary ranks. -/
theorem Realizes.dim {D : Parameter F} {A : Family F} {w : ℕ → ℕ → ℂ}
    (h : Realizes D A w) :
    D.dim = ∑ i, (A.m i + 1) * Module.finrank ℂ (A.V i) := by
  obtain ⟨T,_⟩ := h
  unfold Parameter.dim
  rw [T.finrank_eq, Module.finrank_pi_fintype]
  exact Finset.sum_congr rfl fun i _ => by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]

end
end GL3LLC.Full.GeneralBlocks
