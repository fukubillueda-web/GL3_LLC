import GL3LLC.FourierTorusLine
import GL3LLC.FourierPolarExtension

/-!
# The polar Artin–Schreier–Witt line on the relative torus

For each puncture the displacement on the finite étale cover equals
the one in the local reciprocity formula with the opposite sign.
A polynomial Witt vector vanishing at the origin has a formal solution
there, and evaluation at the inverse parameter gives its other germ.
-/

open LanglandsFirstMainLemma
open scoped LaurentSeries Polynomial PowerSeries GL3LLC.CloseFields GL3LLC.Fourier

namespace GL3LLC.Fourier.Geometry

open AffineEtale LocalWeil WittPolar WittFormalTrivialization

noncomputable section

section Displacement

variable {R : Type} [CommRing R] [IsDomain R] [CharP R 3]
  {n : ℕ} {a : ASW.W (n+1) R} (D : ASW.Solution a) (x : Point R)

private theorem asw_lc :
    IsLocallyConstant (D.line x (MonoidHom.id ℂˣ)).val := by
  let b := (D.points x).some
  letI : TopologicalSpace (Equiv.Perm (Fiber x D.A)) := ⊥
  letI : DiscreteTopology (Equiv.Perm (Fiber x D.A)) := ⟨rfl⟩
  have hc : IsLocallyConstant (fun g : Loop x => g.app D.A) :=
    fun s => IsOpen.preimage (Loop.continuous_app x D.A) (isOpen_discrete s)
  exact hc.comp (fun p => ASW.additive _ (D.delta b (p b)))

private theorem asw_finite :
    Set.Finite (Set.range (D.line x (MonoidHom.id ℂˣ)).val) := by
  apply (Set.finite_range (ASW.additive (n+1))).subset
  rintro _ ⟨g, rfl⟩
  let b := (D.points x).some
  exact ⟨D.delta b (g.app D.A b), rfl⟩

variable {K : Type} [Field K] [Finite K] [CharP K 3]

/-- The cover records the initial lift minus its translate.
The local reciprocity formula uses the translate minus the initial lift. -/
theorem asw_galois (u : R →+* K⸨X⸩) (p : AffineEtale.Path x (geometricPoint u))
    (g : W K⸨X⸩) :
    (D.line x (MonoidHom.id ℂˣ)).val (Loop.transport p (galoisLoop u g.val)) =
      character (mapW (n+1) u a) (recMap K⸨X⸩ g) := by
  let b := (D.points x).some
  let c := p.app D.A b
  let c' := (galoisLoop u g.val).app D.A c
  have he : Root (mapW (n+1) u a) (D.coord c) := by
    refine (D.equation c).trans ?_
    ext1
    rfl
  obtain ⟨⟨z, hz⟩, hv⟩ := (character_spec _).2 _ he g
  have hd : D.delta c c' = -(z : ASW.W (n+1) (ZMod 3)) := by
    letI := ASW.Solution.pointChar (geometricPoint u)
    apply ASW.constW_injective (geometricPoint u).Ω
    rw [D.delta_spec, map_neg, map_natCast, ← neg_sub (D.coord c')]
    exact congrArg Neg.neg hz
  change ASW.additive _ (D.delta b ((p.app D.A).symm c')) = _
  rw [← D.delta_path p, Equiv.apply_symm_apply, hd]
  exact Units.ext ((ASW.additive_neg n z).trans (hv z hz).symm)

end Displacement

variable {k K : Type} [Field k] [CharP k 3] [Field K] [Finite K] [CharP K 3] {n : ℕ}

/-- The finite geometric monodromy of a torus Witt vector gives a
single line with the specified local characters at both punctures. -/
theorem torus_witt_line (a : ASW.W (n+1) (Torus k)) :
    ∃ L : Line k, ∀ o : Source, L.realizes o
      (fun _ _ _ _ y => character (mapW (n+1) (puncture y o) a)) := by
  letI : CharP (Torus k) 3 :=
    CharP.of_ringHom_of_ne_zero (LaurentPolynomial.C.comp Polynomial.C : k →+* Torus k)
      3 (by decide)
  obtain ⟨A, z, h, hz, hu, hf⟩ := ASW.torsor n a
  let D : ASW.Solution a := ⟨A, z, hz, hu, hf⟩
  let x := genericPoint (Torus k)
  let L : Line k :=
    ⟨1, (D.line x (MonoidHom.id ℂˣ)).val, asw_lc D x, asw_finite D x⟩
  refine ⟨L, ?_⟩
  intro o K _ _ _ y g
  rw [Line.value, show L.α = 1 from rfl, one_pow, one_zpow, one_mul]
  exact asw_galois D x _ (path_exists x (geometricPoint (puncture y o))).some g

omit [CharP k 3] [Finite K] [CharP K 3] in
private theorem eval_witt_laurent (P : ASW.W (n+1) (Polynomial k[X]))
    (y : k[X] →+* K) (u : K⸨X⸩ˣ) :
    mapW (n+1) (LaurentPolynomial.eval₂ ((HahnSeries.C : K →+* K⸨X⸩).comp y) u)
        (mapW _ Polynomial.toLaurent P) =
      mapW (n+1) (Polynomial.eval₂RingHom ((HahnSeries.C : K →+* K⸨X⸩).comp y)
        (u : K⸨X⸩)) P := by
  ext1 i
  exact LaurentPolynomial.eval₂_toLaurent _ _ _

omit [CharP k 3] in
private theorem eval_witt_comp {S T : Type} [CommRing S] [CommRing T]
    (P : ASW.W (n+1) (Polynomial k[X])) (f : k[X] →+* S) (z : S) (g : S →+* T) :
    mapW (n+1) g (mapW _ (Polynomial.eval₂RingHom f z) P) =
      mapW (n+1) (Polynomial.eval₂RingHom (g.comp f) (g z)) P := by
  have he : g.comp (Polynomial.eval₂RingHom f z) =
      Polynomial.eval₂RingHom (g.comp f) (g z) := by
    apply Polynomial.ringHom_ext
    · intro r
      simp only [RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
    simp only [RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
  ext1 i
  exact DFunLike.congr_fun he (P.coeff i)

omit [CharP k 3] in
/-- A polynomial Witt vector vanishing at zero becomes a Frobenius
coboundary in the Laurent field, with a root in its power series ring. -/
theorem polynomial_witt_zero (P : ASW.W (n+1) (Polynomial k[X]))
    (hP : mapW (n+1) (Polynomial.eval₂RingHom (RingHom.id k[X]) 0) P = 0)
    (y : k[X] →+* K) :
    character (mapW (n+1) (Polynomial.eval₂RingHom ((HahnSeries.C : K →+* K⸨X⸩).comp y)
      (parameterUnit K : K⸨X⸩)) P) = 1 := by
  let f := mapW (n+1) (Polynomial.eval₂RingHom (PowerSeries.C.comp y) PowerSeries.X) P
  have hv : Vanishing f := by
    have hc : PowerSeries.constantCoeff.comp (PowerSeries.C.comp y) = y := by
      apply RingHom.ext
      intro r
      rw [RingHom.comp_apply, RingHom.comp_apply, PowerSeries.constantCoeff_C]
    have hz : mapW (n+1) PowerSeries.constantCoeff f = 0 := by
      have h := congrArg (mapW (n+1) y) hP
      rw [eval_witt_comp, RingHom.comp_id, map_zero, map_zero] at h
      unfold f
      rw [eval_witt_comp, hc, PowerSeries.constantCoeff_X, h]
    intro i
    exact (congrArg (TruncatedWittVector.coeff i) hz).trans (TruncatedWittVector.coeff_zero _ _ _ _)
  let ι := HahnSeries.ofPowerSeries ℤ K
  have hι : ι.comp (PowerSeries.C.comp y) = (HahnSeries.C : K →+* K⸨X⸩).comp y := by
    apply RingHom.ext
    intro r
    exact HahnSeries.ofPowerSeries_C _
  have hx : ι PowerSeries.X = (parameterUnit K : K⸨X⸩) :=
    HahnSeries.ofPowerSeries_X.trans (parameterUnit_val K).symm
  have he : ASW.F (n+1) K⸨X⸩ (mapW _ ι (solution f)) - mapW _ ι (solution f) =
      mapW _ (Polynomial.eval₂RingHom ((HahnSeries.C : K →+* K⸨X⸩).comp y)
        (parameterUnit K : K⸨X⸩)) P := by
    rw [ASW.F_map, ← map_sub, show ASW.F _ _ (solution f) - solution f = f from
      (solution_spec f hv).2]
    unfold f
    rw [eval_witt_comp, hι, hx]
  rw [← he]
  exact character_coboundary _

/-- Extension across zero and evaluation at infinity in the variable t⁻¹. -/
theorem polynomial_witt_line (P : ASW.W (n+1) (Polynomial k[X]))
    (hP : mapW (n+1) (Polynomial.eval₂RingHom (RingHom.id k[X]) 0) P = 0) :
    ∃ L : Line k, L.realizes .zero (fun _ _ _ _ _ => 1) ∧
      L.realizes .infinity (fun K _ _ _ y =>
        character (mapW (n+1) (Polynomial.eval₂RingHom ((HahnSeries.C : K →+* K⸨X⸩).comp y)
          (parameterUnit K : K⸨X⸩)⁻¹) P)) := by
  obtain ⟨L, hL⟩ := torus_witt_line (mapW _ Polynomial.toLaurent P)
  refine ⟨L, ?_, ?_⟩
  · intro K _ _ _ y g
    rw [hL .zero K y g]
    simp only [puncture, eval_witt_laurent, polynomial_witt_zero P hP]
  intro K _ _ _ y g
  rw [hL .infinity K y g]
  simp only [puncture, eval_witt_laurent, Units.val_inv_eq_inv_val]

/-- The fixed torus line of the polar part of the cubic deformation.
Its zero germ is trivial and its infinity germ is the deformed ASW character. -/
theorem polar_line [Finite k] (D : Deformation k) :
    ∃ L : Line k, L.realizes .zero (fun _ _ _ _ _ => 1) ∧
      L.realizes .infinity (fun _ _ _ _ y =>
        character (mapW (D.n+1) (WittLift.map y) (deformed D.a D.e D.l))) := by
  obtain ⟨L, hz, hi⟩ := polynomial_witt_line (polarExtension D.a D.e D.l)
    (polarExtension_zero D.a D.e D.l D.hl)
  refine ⟨L, hz, ?_⟩
  intro K _ _ _ y g
  simp only [hi K y g, polarExtension_eval D.a D.e D.l D.ha y]

end

end GL3LLC.Fourier.Geometry
