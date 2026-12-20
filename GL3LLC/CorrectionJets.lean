import GL3LLC.Trusted
import LanglandsFirstMainLemma.Lamprecht.CriticalPolarCoordinate
import LanglandsFirstMainLemma.LocalField.Lattices

open LanglandsFirstMainLemma

namespace GL3LLC.CorrectionJets

noncomputable def teichScaledAddChar
    (K : Type*) [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (psi : LocalAddCharData K) (s : K)
    (hadd : forall x y : ResidueField K,
      psi.character
        (((teichmuller K (x + y) : K) -
          ((teichmuller K x : K) + (teichmuller K y : K))) * s) = 1) :
    FiniteAddChar (ResidueField K) where
  toFun z := (psi.character ((teichmuller K z : K) * s) : Complex)
  map_zero_eq_one' := by
    simp
  map_add_eq_mul' := by
    intro x y
    let err : K :=
      (teichmuller K (x + y) : K) -
        ((teichmuller K x : K) + (teichmuller K y : K))
    have herr := hadd x y
    have hdecomp :
        (teichmuller K (x + y) : K) * s =
          err * s +
            ((teichmuller K x : K) * s +
              (teichmuller K y : K) * s) := by
      dsimp [err]
      ring
    have hmap1 := ContinuousAddChar.map_add_eq_mul psi.character
      (err * s)
      (((teichmuller K x : K) * s) + ((teichmuller K y : K) * s))
    have hmap2 := ContinuousAddChar.map_add_eq_mul psi.character
      ((teichmuller K x : K) * s) ((teichmuller K y : K) * s)
    rw [hdecomp, hmap1, herr, one_mul, hmap2]
    rfl

theorem teichScaledAddChar_apply
    (K : Type*) [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (psi : LocalAddCharData K) (s : K)
    (hadd : forall x y : ResidueField K,
      psi.character
        (((teichmuller K (x + y) : K) -
          ((teichmuller K x : K) + (teichmuller K y : K))) * s) = 1)
    (z : ResidueField K) :
    teichScaledAddChar K psi s hadd z =
      (psi.character ((teichmuller K z : K) * s) : Complex) := rfl

noncomputable def teichScaledCoefficient
    (K : Type*) [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (Psi : FiniteAddChar (ResidueField K)) (hPsi : Psi ≠ 1)
    (psi : LocalAddCharData K) (s : K)
    (hadd : forall x y : ResidueField K,
      psi.character
        (((teichmuller K (x + y) : K) -
          ((teichmuller K x : K) + (teichmuller K y : K))) * s) = 1) :
    ResidueField K := by
  letI := residueFieldFintype K
  exact finiteAddCharCoefficient Psi hPsi (teichScaledAddChar K psi s hadd)

theorem teichScaledCoefficient_spec
    (K : Type*) [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (Psi : FiniteAddChar (ResidueField K)) (hPsi : Psi ≠ 1)
    (psi : LocalAddCharData K) (s : K)
    (hadd : forall x y : ResidueField K,
      psi.character
        (((teichmuller K (x + y) : K) -
          ((teichmuller K x : K) + (teichmuller K y : K))) * s) = 1)
    (z : ResidueField K) :
    Psi (teichScaledCoefficient K Psi hPsi psi s hadd * z) =
      (psi.character ((teichmuller K z : K) * s) : Complex) := by
  letI := residueFieldFintype K
  rw [teichScaledCoefficient]
  exact finiteAddCharCoefficient_apply Psi hPsi
    (teichScaledAddChar K psi s hadd) z

theorem teichScaledCoefficient_unique
    (K : Type*) [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (Psi : FiniteAddChar (ResidueField K)) (hPsi : Psi ≠ 1)
    (psi : LocalAddCharData K) (s : K)
    (hadd : forall x y : ResidueField K,
      psi.character
        (((teichmuller K (x + y) : K) -
          ((teichmuller K x : K) + (teichmuller K y : K))) * s) = 1)
    (a : ResidueField K)
    (ha : forall z : ResidueField K,
      Psi (a * z) =
        (psi.character ((teichmuller K z : K) * s) : Complex)) :
    teichScaledCoefficient K Psi hPsi psi s hadd = a := by
  letI := residueFieldFintype K
  apply finiteAddCharCoefficient_unique Psi hPsi
  ext z
  rw [AddChar.mulShift_apply, teichScaledAddChar_apply]
  exact ha z

theorem teichScaled_additivity_of_error_and_order
    (K : Type*) [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (psi : LocalAddCharData K)
    (e i : ℤ) (s : K)
    (hs : ord K s = ((-i : ℤ) : WithTop ℤ))
    (herr : forall x y : ResidueField K,
      (teichmuller K (x + y) : K) -
          ((teichmuller K x : K) + (teichmuller K y : K)) ∈
        lattice K e)
    (hdepth : -psi.conductor <= e - i) :
    forall x y : ResidueField K,
      psi.character
        (((teichmuller K (x + y) : K) -
          ((teichmuller K x : K) + (teichmuller K y : K))) * s) = 1 := by
  intro x y
  have hsMem : s ∈ lattice K (-i) := by
    rw [mem_lattice, hs]
  have hprod :
      ((teichmuller K (x + y) : K) -
          ((teichmuller K x : K) + (teichmuller K y : K))) * s ∈
        lattice K (e - i) := by
    simpa only [sub_eq_add_neg, add_assoc] using
      (mul_mem_lattice K (herr x y) hsMem)
  exact (psi.isConductor.trivialOnLattice_iff.mpr hdepth) _ hprod

/-- Mixed-characteristic-three specialization used for the finite additive
jets in Lemma `lem:correction-character-properties`.  The sole external
input is the standard Teichmuller addition-error estimate recorded in
`Trusted.lean`; the passage from that estimate to additivity is proved here. -/
theorem teichScaled_additivity_mixed_char_three
    (K : Type*) [Field K] [CharZero K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (psi : LocalAddCharData K)
    (e i : ℤ) (he : 0 < e)
    (h3 : ord K (3 : K) = (e : WithTop ℤ))
    (s : K) (hs : ord K s = ((-i : ℤ) : WithTop ℤ))
    (hdepth : -psi.conductor <= e - i) :
    forall x y : ResidueField K,
      psi.character
        (((teichmuller K (x + y) : K) -
          ((teichmuller K x : K) + (teichmuller K y : K))) * s) = 1 := by
  apply teichScaled_additivity_of_error_and_order
    K psi e i s hs
  · intro x y
    exact GL3LLC.teichmuller_add_error_mem_lattice_three
      K e he h3 x y
  · exact hdepth

/-- The unique coefficient representing a Teichmuller-scaled additive
character in residue-field coordinates.  This is the formal existence part
of the coefficients W_i,D_i in the manuscript. -/
noncomputable def teichScaledCoefficient_three
    (K : Type*) [Field K] [CharZero K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (Psi : FiniteAddChar (ResidueField K)) (hPsi : Psi ≠ 1)
    (psi : LocalAddCharData K)
    (e i : ℤ) (he : 0 < e)
    (h3 : ord K (3 : K) = (e : WithTop ℤ))
    (s : K) (hs : ord K s = ((-i : ℤ) : WithTop ℤ))
    (hdepth : -psi.conductor <= e - i) :
    ResidueField K :=
  teichScaledCoefficient K Psi hPsi psi s
    (teichScaled_additivity_mixed_char_three
      K psi e i he h3 s hs hdepth)

/-- The defining identity for the coefficient above. -/
theorem teichScaledCoefficient_three_spec
    (K : Type*) [Field K] [CharZero K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (Psi : FiniteAddChar (ResidueField K)) (hPsi : Psi ≠ 1)
    (psi : LocalAddCharData K)
    (e i : ℤ) (he : 0 < e)
    (h3 : ord K (3 : K) = (e : WithTop ℤ))
    (s : K) (hs : ord K s = ((-i : ℤ) : WithTop ℤ))
    (hdepth : -psi.conductor <= e - i)
    (z : ResidueField K) :
    Psi (teichScaledCoefficient_three
      K Psi hPsi psi e i he h3 s hs hdepth * z) =
      (psi.character ((teichmuller K z : K) * s) : Complex) := by
  unfold teichScaledCoefficient_three
  exact teichScaledCoefficient_spec
    K Psi hPsi psi s
      (teichScaled_additivity_mixed_char_three
        K psi e i he h3 s hs hdepth) z

/-- Uniqueness of the residue-field coefficient, completing the formal
existence-and-uniqueness assertion for each finite additive jet. -/
theorem teichScaledCoefficient_three_unique
    (K : Type*) [Field K] [CharZero K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (Psi : FiniteAddChar (ResidueField K)) (hPsi : Psi ≠ 1)
    (psi : LocalAddCharData K)
    (e i : ℤ) (he : 0 < e)
    (h3 : ord K (3 : K) = (e : WithTop ℤ))
    (s : K) (hs : ord K s = ((-i : ℤ) : WithTop ℤ))
    (hdepth : -psi.conductor <= e - i)
    (a : ResidueField K)
    (ha : forall z : ResidueField K,
      Psi (a * z) =
        (psi.character ((teichmuller K z : K) * s) : Complex)) :
    teichScaledCoefficient_three
      K Psi hPsi psi e i he h3 s hs hdepth = a := by
  unfold teichScaledCoefficient_three
  exact teichScaledCoefficient_unique
    K Psi hPsi psi s
      (teichScaled_additivity_mixed_char_three
        K psi e i he h3 s hs hdepth) a ha

end GL3LLC.CorrectionJets