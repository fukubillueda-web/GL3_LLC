import GL3LLC.WittDeformationFamily
import GL3LLC.WittFormalTrivialization
import GL3LLC.FourierDt
import GL3LLC.LaurentEmbedding

/-!
# Polar Witt extension of the cubic deformation

Use the outer variable for the inverse Laurent parameter and the inner
one for the deformation line. The original coordinates and deformation
monomial combine by Witt addition. Evaluation at the inverse parameter
recovers the deformed vector on each fiber. At zero the vector with the
Fourier kernel admits the unique vanishing Artin–Schreier–Witt solution,
compatible with coefficient maps.
-/

open scoped Polynomial LaurentSeries PowerSeries

namespace GL3LLC.Fourier

open WittPolar HahnSeries WittFormalTrivialization
noncomputable section
variable {k L : Type} [Field k] [Field L] {n : ℕ}

section PolynomialExtension

/-- A finite polar part written as a polynomial in the inverse parameter.
The inner polynomial ring is the coordinate ring of the deformation line. -/
def polarCoordinate (x : k⸨X⸩) : Polynomial k[X] :=
  ∑ j ∈ Finset.Ico x.order 0,
    Polynomial.C (Polynomial.C (x.coeff j)) * Polynomial.X ^ (-j).toNat

private theorem eval_zero_monomial {R : Type} [CommRing R]
    (c : R) (l : ℕ) (hl : 0 < l) :
    Polynomial.eval₂RingHom (RingHom.id R) 0
      (Polynomial.C c * Polynomial.X ^ l) = 0 := by
  rw [map_mul, map_pow,
    show Polynomial.eval₂RingHom (RingHom.id R) 0 Polynomial.X = 0 from Polynomial.eval₂_X _ _,
    zero_pow hl.ne', mul_zero]

theorem polarCoordinate_zero (x : k⸨X⸩) :
    Polynomial.eval₂RingHom (RingHom.id k[X]) 0 (polarCoordinate x) = 0 := by
  rw [polarCoordinate, map_sum]
  apply Finset.sum_eq_zero
  intro j hj
  rw [Finset.mem_Ico] at hj
  exact eval_zero_monomial _ _ (by omega)

private theorem eval_inv_monomial {R : Type} [CommRing R] (y : R →+* L) (c : R) (l : ℕ) :
    Polynomial.eval₂RingHom ((C : L →+* L⸨X⸩).comp y) (parameterUnit L : L⸨X⸩)⁻¹
      (Polynomial.C c * Polynomial.X ^ l) = single (-(l:ℤ)) (y c) := by
  let f := (C : L →+* L⸨X⸩).comp y
  let u := (parameterUnit L : L⸨X⸩)⁻¹
  rw [map_mul, map_pow, show Polynomial.eval₂RingHom f u (Polynomial.C c) = f c from
    Polynomial.eval₂_C _ _, show Polynomial.eval₂RingHom f u Polynomial.X = u from
    Polynomial.eval₂_X _ _]
  unfold f u
  rw [RingHom.comp_apply, C_apply, parameterUnit_val, inv_single, inv_one, single_pow,
    one_pow, single_mul_single, zero_add, mul_one, nsmul_eq_mul, mul_neg_one]

theorem polarCoordinate_eval (x : k⸨X⸩) (hx : Polar x) (y : k[X] →+* L) :
    Polynomial.eval₂RingHom ((C : L →+* L⸨X⸩).comp y) (parameterUnit L : L⸨X⸩)⁻¹
      (polarCoordinate x) = WittLift.map y (WittLift.map Polynomial.C x) := by
  have ht : x = truncLT 0 x := by
    ext i
    rw [HahnSeries.coeff_truncLT]
    split
    · rfl
    · exact by_contra fun h => by have := (hx i h).1; omega
  conv_rhs => rw [ht, LaurentEmbedding.trunc_sum]
  rw [polarCoordinate, map_sum, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_Ico] at hj
  rw [eval_inv_monomial, map_single, map_single, show -(((-j).toNat:ℕ):ℤ) = j by omega]

/-- The original polar polynomials plus the deformation monomial, added
in the Witt group with all the higher-coordinate corrections. -/
def polarExtension (a : WittPolar.Vector k n) (e l : ℕ) :
    TruncatedWittVector 3 (n+1) (Polynomial k[X]) :=
  TruncatedWittVector.mk 3 (fun i => polarCoordinate (a.coeff i)) +
  TruncatedWittVector.mk 3 (fun i : Fin (n+1) =>
    if i.val = n-e then Polynomial.C Polynomial.X * Polynomial.X ^ l else 0)

variable (a : WittPolar.Vector k n) (e l : ℕ)

theorem polarExtension_zero (hl : 0 < l) :
    mapW (n+1) (Polynomial.eval₂RingHom (RingHom.id k[X]) 0) (polarExtension a e l) = 0 := by
  rw [polarExtension, map_add]
  conv_rhs => rw [← add_zero (0 : TruncatedWittVector 3 (n+1) k[X])]
  apply congrArg₂ (· + ·)
  · ext1 i
    rw [mapW_coeff, TruncatedWittVector.coeff_mk, polarCoordinate_zero,
      TruncatedWittVector.coeff_zero]
  · ext1 i
    rw [mapW_coeff, TruncatedWittVector.coeff_mk, TruncatedWittVector.coeff_zero]
    split
    · exact eval_zero_monomial _ _ hl
    exact map_zero _

theorem polarExtension_eval (ha : Standard a) (y : k[X] →+* L) :
    mapW (n+1) (Polynomial.eval₂RingHom ((C : L →+* L⸨X⸩).comp y)
      (parameterUnit L : L⸨X⸩)⁻¹) (polarExtension a e l) =
      mapW (n+1) (WittLift.map y) (deformed a e l) := by
  rw [polarExtension, map_add, deformed, map_add, spike_map]
  apply congrArg₂ (· + ·)
  · ext1 i
    rw [mapW_coeff, TruncatedWittVector.coeff_mk, polarCoordinate_eval _ (ha i) y,
      mapW_coeff, mapW_coeff]
  · ext1 i
    rw [mapW_coeff, TruncatedWittVector.coeff_mk, spike_coeff]
    split
    · exact eval_inv_monomial _ _ _
    exact map_zero _

theorem exists_polarExtension (ha : Standard a) (hl : 0 < l) :
    ∃ P : TruncatedWittVector 3 (n+1) (Polynomial k[X]),
      mapW (n+1) (Polynomial.eval₂RingHom (RingHom.id k[X]) 0) P = 0 ∧
      ∀ (L : Type) [Field L] [Finite L] [CharP L 3] (y : k[X] →+* L),
        mapW (n+1) (Polynomial.eval₂RingHom ((C : L →+* L⸨X⸩).comp y)
          (parameterUnit L : L⸨X⸩)⁻¹) P = mapW (n+1) (WittLift.map y) (deformed a e l) :=
  ⟨polarExtension a e l, polarExtension_zero a e l hl, fun _ _ _ _ y => polarExtension_eval a e l ha y⟩

end PolynomialExtension

section Kernel

variable {R S : Type} [CommRing R] [CommRing S]
  (a : WittPolar.Vector k n) (e l r : ℕ) (b : k) (y : k[X] →+* R) (s : R)

/-- Evaluate the sum with the Fourier kernel in any coefficient ring.
The term b·s·Xʳ is added at the last Witt coordinate. -/
def polarKernel (z : R) : TruncatedWittVector 3 (n+1) R :=
  mapW (n+1) (Polynomial.eval₂RingHom y z) (polarExtension a e l) +
    TruncatedWittVector.mk 3 (fun i : Fin (n+1) =>
      if i = Fin.last n then y (Polynomial.C b) * s * z^r else 0)

private theorem polar_eval_map (z : R) (g : R →+* S) :
    g.comp (Polynomial.eval₂RingHom y z) =
      Polynomial.eval₂RingHom (g.comp y) (g z) := by
  apply Polynomial.ringHom_ext
  · intro c
    rw [RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
      Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, RingHom.comp_apply]
  rw [RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X,
    Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]

theorem polarKernel_map (z : R) (g : R →+* S) :
    mapW (n+1) g (polarKernel a e l r b y s z) =
      polarKernel a e l r b (g.comp y) (g s) (g z) := by
  rw [polarKernel, map_add, polarKernel]
  apply congrArg₂ (· + ·)
  · ext1 i
    rw [mapW_coeff, mapW_coeff, mapW_coeff, ← RingHom.comp_apply, polar_eval_map]
  · ext1 i
    rw [mapW_coeff, TruncatedWittVector.coeff_mk, TruncatedWittVector.coeff_mk]
    split
    · rw [map_mul, map_mul, map_pow, RingHom.comp_apply]
    exact map_zero _

theorem polarKernel_zero (hl : 0 < l) (hr : 0 < r) :
    polarKernel a e l r b y s 0 = 0 := by
  have h := congrArg (mapW (n+1) y) (polarExtension_zero a e l hl)
  rw [map_zero] at h
  have h' : mapW (n+1) (Polynomial.eval₂RingHom y 0) (polarExtension a e l) = 0 := by
    rw [← h]
    ext1 i
    rw [mapW_coeff, mapW_coeff, mapW_coeff, ← RingHom.comp_apply, polar_eval_map,
      RingHom.comp_id, map_zero]
  rw [polarKernel, h', zero_add]
  ext1 i
  simp only [TruncatedWittVector.coeff_mk, TruncatedWittVector.coeff_zero, zero_pow hr.ne',
    mul_zero, ite_self]

theorem polarKernel_infinity (ha : Standard a) (y : k[X] →+* L) (s : L) :
    polarKernel a e l r b ((C : L →+* L⸨X⸩).comp y) (C s) (parameterUnit L : L⸨X⸩)⁻¹ =
      mapW (n+1) (WittLift.map y) (deformed a e l) +
        last n (single (-(r:ℤ)) (y (Polynomial.C b) * s)) := by
  rw [polarKernel, polarExtension_eval a e l ha y]
  apply congrArg (_ + ·)
  ext1 i
  rw [TruncatedWittVector.coeff_mk, last_coeff]
  split
  · rw [RingHom.comp_apply, ← map_mul, C_apply, parameterUnit_val, inv_single, inv_one,
      single_pow, single_mul_single, one_pow, mul_one, zero_add, nsmul_eq_mul, mul_neg_one]
  rfl

/-- Germ at X=0 in the coefficient ring R. Taking s=t⁻¹ allows a
Laurent polynomial base for the stationary phase family. -/
def polarGerm : TruncatedWittVector 3 (n+1) R⟦X⟧ :=
  polarKernel a e l r b (PowerSeries.C.comp y) (PowerSeries.C s) PowerSeries.X

theorem polarGerm_vanishing (hl : 0 < l) (hr : 0 < r) :
    Vanishing (polarGerm a e l r b y s) := by
  have hc : PowerSeries.constantCoeff.comp (PowerSeries.C.comp y) = y := by
    apply RingHom.ext
    intro x
    simp only [RingHom.comp_apply, PowerSeries.constantCoeff_C]
  have h : mapW (n+1) PowerSeries.constantCoeff (polarGerm a e l r b y s) = 0 := by
    rw [polarGerm, polarKernel_map, hc, PowerSeries.constantCoeff_X,
      PowerSeries.constantCoeff_C, polarKernel_zero _ _ _ _ _ _ _ hl hr]
  intro i
  have he := congrArg (TruncatedWittVector.coeff i) h
  rwa [mapW_coeff, TruncatedWittVector.coeff_zero] at he

theorem polarGerm_map (g : R →+* S) :
    mapW (n+1) (PowerSeries.map g) (polarGerm a e l r b y s) =
      polarGerm a e l r b (g.comp y) (g s) := by
  have hc : (PowerSeries.map g).comp (PowerSeries.C.comp y) = PowerSeries.C.comp (g.comp y) := by
    apply RingHom.ext
    intro x
    simp only [RingHom.comp_apply, PowerSeries.map_C]
  rw [polarGerm, polarGerm, polarKernel_map, hc, PowerSeries.map_X, PowerSeries.map_C]

variable [CharP R 3] [CharP S 3]

/-- The normalized trivialization of the polar part with the Fourier kernel. -/
def polarSolution : TruncatedWittVector 3 (n+1) R⟦X⟧ :=
  solution (polarGerm a e l r b y s)

theorem polarSolution_spec (hl : 0 < l) (hr : 0 < r) :
    let f := polarGerm a e l r b y s
    let h := polarSolution a e l r b y s
    Vanishing h ∧ Frob h - h = f ∧
      ∀ h', Vanishing h' → Frob h' - h' = f → h' = h := by
  obtain ⟨hz, he⟩ := solution_spec _ (polarGerm_vanishing a e l r b y s hl hr)
  exact ⟨hz, he, fun _ hz' he' => solution_unique _ hz' hz he' he⟩

/-- The same canonical solution works after any coefficient specialization,
including an automorphism of the residue field. -/
theorem polarSolution_map (g : R →+* S) :
    mapW (n+1) (PowerSeries.map g) (polarSolution a e l r b y s) =
      polarSolution a e l r b (g.comp y) (g s) := by
  rw [polarSolution, polarSolution, solution_map, polarGerm_map]

end Kernel

end
end GL3LLC.Fourier
