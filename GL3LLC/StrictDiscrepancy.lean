import GL3LLC.DeepNormalForm

/-!
# Character of the discrepancy in strict normalization

On each principal unit layer of depth at least `jmin m w`, the error
in the quadratic logarithm has depth at least `3*j`. After multiplication
by the parameter this lies in the kernel of the trace character.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.CubicParameter

open ArtinTraceCharacter CubicStationaryArithmetic StationaryQuadraticConductor

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {m : ℕ} (A : CubicParameter F m)
  (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1) (hchar : residueCharacteristic F = 3)
  [Algebra.IsSeparable F A.E] (w : ℕ) (hdiff : A.HasDifferent w) (hmw : m - w < 3 * jmin m w)

include hψ hchar hdiff hmw

private theorem strict_quadratic_mul (j : ℕ) (hj : jmin m w ≤ j)
    (u v : unitFiltration A.E j) :
    let Q (t : unitFiltration A.E j) := ψ.character (Algebra.trace F A.E
      (A.β * ((t.val : A.E) - 1 - ((t.val : A.E) - 1) ^ 2 / 2)))
    Q (u * v) = Q u * Q v := by
  unfold jmin at hj hmw
  have hpos : 0 < j := by omega
  have h2F : ord F (2 : F) = 0 :=
    ord_natCast_eq_zero_of_lt_residueCharacteristic F (by norm_num)
      (by rw [hchar]; norm_num)
  have h2 : ord A.E (2 : A.E) = 0 := by
    rw [← map_ofNat (algebraMap F A.E) 2, ord_algebraMap, h2F, smul_zero]
  have h2ne : (2 : A.E) ≠ 0 := (ord_ne_top_iff A.E).mp (by simp [h2])
  let x := (u.val : A.E) - 1
  let y := (v.val : A.E) - 1
  have hx : x ∈ lattice A.E (j : ℤ) := unit_displacement_mem A.E hpos u.property
  have hy : y ∈ lattice A.E (j : ℤ) := unit_displacement_mem A.E hpos v.property
  have hxy : x * y / 2 ∈ lattice A.E (j : ℤ) := by
    rw [div_mem_lattice_iff A.E 2 _ 0 _ h2]
    exact lattice_antitone A.E (by omega) (mul_mem_lattice A.E hx hy)
  let ε := -(A.β * (x * y * (x + y + x * y / 2)))
  let ψE := traceAddCharData F A.E ψ
  have herr : ψE.character ε = 1 := by
    have hc := CubicTraceImage.traceAddCharData_conductor F A.E A.degree A.res w
      A.pi A.uniformizer hdiff ψ hψ
    have hb : A.β ∈ lattice A.E (-(m : ℤ)) := (mem_lattice A.E).mpr A.order.ge
    apply (ψE.trivialOnLattice_iff (1 - (w : ℤ))).mpr (by dsimp [ψE]; omega)
    apply neg_mem_lattice
    exact lattice_antitone A.E (by omega) (mul_mem_lattice A.E hb
      (mul_mem_lattice A.E (mul_mem_lattice A.E hx hy)
        (add_mem_lattice A.E (add_mem_lattice A.E hx hy) hxy)))
  have heq : A.β * (x + y + x * y - (x + y + x * y) ^ 2 / 2) =
      A.β * (x - x ^ 2 / 2) + A.β * (y - y ^ 2 / 2) + ε := by
    dsimp [ε]
    field_simp
    ring
  have huv : ((u * v).val : A.E) - 1 = x + y + x * y := by
    rw [Subgroup.coe_mul, Units.val_mul]
    dsimp [x, y]
    ring
  change ψE.character (A.β * (((u * v).val : A.E) - 1 - (((u * v).val : A.E) - 1)^2 / 2)) =
    ψE.character (A.β * (x - x^2 / 2)) * ψE.character (A.β * (y - y^2 / 2))
  rw [huv, heq, ContinuousAddChar.map_add_eq_mul, herr, mul_one,
    ContinuousAddChar.map_add_eq_mul]

/-- The discrepancy between the corrected simple character and the quadratic
trace formula is a character on the entire principal unit layer. -/
theorem quadratic_discrepancy (k : ContinuousQuasiChar A.E) (j : ℕ) (hj : jmin m w ≤ j) :
    ∃ c : unitFiltration A.E j →* ℂˣ,
      ∀ u : unitFiltration A.E j, ∀ hu : u.val ∈ unitFiltration A.E 1,
        c u * ψ.character (Algebra.trace F A.E
          (A.β * ((u.val : A.E) - 1 - ((u.val : A.E) - 1) ^ 2 / 2))) =
          A.PrincipalValue u.val hu * k u.val := by
  have hu (u : unitFiltration A.E j) : u.val ∈ unitFiltration A.E 1 :=
    unitFiltration_antitone A.E (by unfold jmin at hj hmw; omega) u.property
  let t (u : unitFiltration A.E j) : A.H := ⟨A.unitEmb u.val,
    AutomorphicCubic.principal_mem_simple F A.E A.degree A.res A.pi A.uniformizer m u.val (hu u)⟩
  have ht (u v : unitFiltration A.E j) : t (u * v) = t u * t v :=
    Subtype.ext (map_mul A.unitEmb u.val v.val)
  let Q (u : unitFiltration A.E j) := ψ.character (Algebra.trace F A.E
    (A.β * ((u.val : A.E) - 1 - ((u.val : A.E) - 1) ^ 2 / 2)))
  have hQ (u v : unitFiltration A.E j) : Q (u * v) = Q u * Q v :=
    A.strict_quadratic_mul ψ hψ hchar w hdiff hmw j hj u v
  refine ⟨MonoidHom.mk' (fun u => A.θ (t u) * k u.val / Q u) ?_, ?_⟩
  · intro u v
    rw [ht, map_mul, Subgroup.coe_mul, map_mul, hQ, div_mul_div_comm, mul_mul_mul_comm]
  · intro u _
    exact div_mul_cancel (A.θ (t u) * k u.val) (Q u)

omit hmw in
theorem strict_discrepancy (hstrict : 2 * w < m) (k : ContinuousQuasiChar A.E) (j : ℕ) (hj : jmin m w ≤ j) :
    ∃ c : unitFiltration A.E j →* ℂˣ,
      ∀ u : unitFiltration A.E j, ∀ hu : u.val ∈ unitFiltration A.E 1,
        c u * ψ.character (Algebra.trace F A.E
          (A.β * ((u.val : A.E) - 1 - ((u.val : A.E) - 1) ^ 2 / 2))) =
          A.PrincipalValue u.val hu * k u.val :=
  A.quadratic_discrepancy ψ hψ hchar w hdiff (by unfold jmin; omega) k j hj

end GL3LLC.CubicParameter
