import GL3LLC.StrictKappaCrossFieldBridge

open LanglandsFirstMainLemma
open scoped LaurentSeries PowerSeries BigOperators

namespace GL3LLC.StrictIwahoriFiniteJetBridge

open GL3LLC.StrictKappaFiniteJetBridge
open GL3LLC.StrictKappaParameterChange
open GL3LLC.StrictKappaCrossFieldBridge
open GL3LLC.StrictKappaTransportCompatibility
open GL3LLC.LocalCorrectionCharacter
open GL3LLC.TruncatedCorrection
open GL3LLC.TruncatedCorrection

/-!
The parameter-change lemma in the manuscript is a congruence in one common
Iwahori order.  The old two-field interface stopped one step before using it:
it asked for `hcoordinate` directly.  The object below is the missing finite
quotient.  Its `quotient_congruent` field is the actual quotient statement;
the two realization fields say that the two standard truncated-DVR
coordinates are the coordinates of this quotient.  Thus no character or
common-jet equality is an input.

The ambient order itself is deliberately not modelled as a matrix order: the
available BH input already presents its finite quotient through the valued
ambient field.  This is exactly the amount of order structure used by the
manuscript proof after the parameter and uniformizer congruences have been
chosen.
-/

section

variable (F E E' A : Type*)
  [Field F] [Field E] [Field E'] [Field A]
  [CharZero F] [CharZero E] [CharZero E'] [CharZero A]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [ValuativeRel E'] [TopologicalSpace E'] [IsNonarchimedeanLocalField E']
  [ValuativeRel A] [TopologicalSpace A] [IsNonarchimedeanLocalField A]
  [Algebra F E] [Algebra F E'] [Algebra F A]

noncomputable def transportTruncatedRing
    {k k' : Type*} [Field k] [Field k']
    (ρ : k' ≃+* k) (N : ℕ) :
    (k'⟦X⟧ ⧸ truncationIdeal k' N) →+*
      (k⟦X⟧ ⧸ truncationIdeal k N) := by
  let f : k'⟦X⟧ →+* (k⟦X⟧ ⧸ truncationIdeal k N) :=
    (Ideal.Quotient.mk (truncationIdeal k N)).comp
      (PowerSeries.map ρ.toRingHom)
  apply Ideal.Quotient.lift (truncationIdeal k' N) f
  intro x hx
  change Ideal.Quotient.mk (truncationIdeal k N)
      (PowerSeries.map ρ.toRingHom x) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem]
  obtain ⟨v, hv⟩ := Ideal.mem_span_singleton.mp hx
  apply Ideal.mem_span_singleton.mpr
  refine ⟨PowerSeries.map ρ.toRingHom v, ?_⟩
  have hmap := congrArg (PowerSeries.map ρ.toRingHom) hv
  simpa [map_mul, PowerSeries.map_X, map_pow] using hmap

theorem quotient_mk_eq_of_sub_mem
    {R : Type*} [CommRing R] (I : Ideal R) {x y : R}
    (hxy : x - y ∈ I) :
    Ideal.Quotient.mk I x = Ideal.Quotient.mk I y :=
  (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).2 hxy

theorem transportTruncatedRing_mk
    {k k' : Type*} [Field k] [Field k']
    (ρ : k' ≃+* k) (N : ℕ) (u : k'⟦X⟧) :
    transportTruncatedRing ρ N
        (Ideal.Quotient.mk (truncationIdeal k' N) u) =
      Ideal.Quotient.mk (truncationIdeal k N)
        (PowerSeries.map ρ.toRingHom u) := by
  simp [transportTruncatedRing]

theorem transportTruncatedUnits_quotientUnits
    {k k' : Type*} [Field k] [Field k']
    (ρ : k' ≃+* k) (N : ℕ) (hN : 0 < N)
    (q : (k'⟦X⟧ ⧸ truncationIdeal k' N)ˣ) :
    transportTruncatedUnits ρ N
        ((truncatedUnitsEquivQuotientUnits k' N hN).symm q) =
      (truncatedUnitsEquivQuotientUnits k N hN).symm
        (Units.map (transportTruncatedRing ρ N).toMonoidHom q) := by
  obtain ⟨u, rfl⟩ := quotientUnitsMap_surjective k' N hN q
  let E' := truncatedUnitsEquivQuotientUnits k' N hN
  let E := truncatedUnitsEquivQuotientUnits k N hN
  have hinv :
      E'.symm (quotientUnitsMap k' N u) =
        QuotientGroup.mk' (truncatedUnitKernel k' N) u := by
    apply E'.injective
    rw [E'.apply_symm_apply]
    rfl
  rw [hinv, transportTruncatedUnits_mk]
  apply E.injective
  rw [E.apply_symm_apply]
  change quotientUnitsMap k N (transportPowerSeriesUnits ρ u) =
    Units.map (transportTruncatedRing ρ N).toMonoidHom
      (quotientUnitsMap k' N u)
  apply Units.ext
  change Ideal.Quotient.mk (truncationIdeal k N)
      (PowerSeries.map ρ.toRingHom (u : k'⟦X⟧)) =
    transportTruncatedRing ρ N
      (Ideal.Quotient.mk (truncationIdeal k' N) (u : k'⟦X⟧))
  exact (transportTruncatedRing_mk ρ N (u : k'⟦X⟧)).symm

structure CommonIwahoriFiniteQuotient
    (C : CitedStrictParameterChange F E E' A)
    (D : KappaData E) (D' : KappaData E')
    (B : CommonFiniteJetInput F E E' A C D D') where
  Q : Type*
  [qRing : CommRing Q]
  ambientQuotient : A →+* Q
  leftQuotient :
    (ringOfIntegers E ⧸
      IsLocalRing.maximalIdeal (ringOfIntegers E) ^ (D.n + 1)) ≃+* Q
  rightQuotient :
    (ringOfIntegers E' ⧸
      IsLocalRing.maximalIdeal (ringOfIntegers E') ^ (D'.n + 1)) ≃+* Q
  quotient_congruent : ∀ {x y : A},
    CongruentAtDepth ((D.n + 1 : ℕ) : ℤ) x y →
      ambientQuotient x = ambientQuotient y
  left_ambient : ∀ u : Eˣ,
    leftQuotient
        (Ideal.Quotient.mk
          (IsLocalRing.maximalIdeal (ringOfIntegers E) ^ (D.n + 1))
          (unitGroupMulEquivRingOfIntegers E
            (unitGroupUnitPart E D.pi D.hpi u) : ringOfIntegers E)) =
      ambientQuotient (C.ι (u : E))
  right_ambient : ∀ u' : E'ˣ,
    rightQuotient
        (Ideal.Quotient.mk
          (IsLocalRing.maximalIdeal (ringOfIntegers E') ^ (D'.n + 1))
          (unitGroupMulEquivRingOfIntegers E'
            (unitGroupUnitPart E' D'.pi D'.hpi u') : ringOfIntegers E')) =
      ambientQuotient (C.ι' (u' : E'))
  leftCoordinate :
    Q →+* (PowerSeries (ResidueField E) ⧸
      truncationIdeal (ResidueField E) (D.n + 1))
  rightCoordinate :
    Q →+*
      (PowerSeries (ResidueField E') ⧸
          truncationIdeal (ResidueField E') (D'.n + 1))
  left_coordinate : ∀ x,
    leftCoordinate (leftQuotient x) =
      truncatedDVREquiv E D.e D.he D.h3 (D.n + 1)
        (Nat.succ_pos D.n) D.hprec D.pi D.hpi x
  right_coordinate : ∀ x,
    rightCoordinate (rightQuotient x) =
      truncatedDVREquiv E' D'.e D'.he D'.h3 (D'.n + 1)
        (Nat.succ_pos D'.n) D'.hprec D'.pi D'.hpi x
  coordinate_transport : ∀ q,
    (by
      rw [← B.hdepth]
      exact transportTruncatedRing B.residue (D'.n + 1)
        (rightCoordinate q)) = leftCoordinate q

/- A reduced version of the common-Iwahori interface.  The canonical
   truncated-DVR coordinates are taken directly, so the four auxiliary
   coordinate-map/realization fields of `CommonIwahoriFiniteQuotient` are
   unnecessary. -/
structure ReducedCommonIwahoriFiniteQuotient
    (C : CitedStrictParameterChange F E E' A)
    (D : KappaData E) (D' : KappaData E')
    (B : CommonFiniteJetInput F E E' A C D D') where
  Q : Type*
  [qRing : CommRing Q]
  ambientQuotient : A →+* Q
  leftQuotient :
    (ringOfIntegers E ⧸
      IsLocalRing.maximalIdeal (ringOfIntegers E) ^ (D.n + 1)) ≃+* Q
  rightQuotient :
    (ringOfIntegers E' ⧸
      IsLocalRing.maximalIdeal (ringOfIntegers E') ^ (D'.n + 1)) ≃+* Q
  quotient_congruent : ∀ {x y : A},
    CongruentAtDepth ((D.n + 1 : ℕ) : ℤ) x y →
      ambientQuotient x = ambientQuotient y
  left_ambient : ∀ u : Eˣ,
    leftQuotient
        (Ideal.Quotient.mk
          (IsLocalRing.maximalIdeal (ringOfIntegers E) ^ (D.n + 1))
          (unitGroupMulEquivRingOfIntegers E
            (unitGroupUnitPart E D.pi D.hpi u) : ringOfIntegers E)) =
      ambientQuotient (C.ι (u : E))
  right_ambient : ∀ u' : E'ˣ,
    rightQuotient
        (Ideal.Quotient.mk
          (IsLocalRing.maximalIdeal (ringOfIntegers E') ^ (D'.n + 1))
          (unitGroupMulEquivRingOfIntegers E'
            (unitGroupUnitPart E' D'.pi D'.hpi u') : ringOfIntegers E')) =
      ambientQuotient (C.ι' (u' : E'))
  coordinate_transport : ∀ q : Q,
    (by
      rw [← B.hdepth]
      exact transportTruncatedRing B.residue (D'.n + 1)
        (truncatedDVREquiv E' D'.e D'.he D'.h3 (D'.n + 1)
          (Nat.succ_pos D'.n) D'.hprec D'.pi D'.hpi
          (rightQuotient.symm q))) =
      truncatedDVREquiv E D.e D.he D.h3 (D.n + 1)
        (Nat.succ_pos D.n) D.hprec D.pi D.hpi
        (leftQuotient.symm q)

theorem hcoordinate_of_reduced_common_iwahori
    (C : CitedStrictParameterChange F E E' A)
    (D : KappaData E) (D' : KappaData E')
    (B : CommonFiniteJetInput F E E' A C D D')
    (I : ReducedCommonIwahoriFiniteQuotient F E E' A C D D' B)
    (u : Eˣ) (u' : E'ˣ)
    (hclose : CongruentAtDepth ((D.n + 1 : ℕ) : ℤ)
      (C.ι (u : E)) (C.ι' (u' : E'))) :
    localFiniteJet E D u =
      (by
        rw [← B.hdepth]
        exact transportTruncatedUnits B.residue (D'.n + 1)
          (localFiniteJet E' D' u')) := by
  rcases D with ⟨e, he, h3, pi, hpi, Psi, H, n, hn, hprec, hH, hHord⟩
  rcases D' with
    ⟨e', he', h3', pi', hpi', Psi', H', n', hn', hprec', hH', hHord'⟩
  rcases B with ⟨hdepth, residue⟩
  cases hdepth
  let D : KappaData E :=
    ⟨e, he, h3, pi, hpi, Psi, H, n, hn, hprec, hH, hHord⟩
  let D' : KappaData E' :=
    ⟨e', he', h3', pi', hpi', Psi', H', n, hn', hprec', hH', hHord'⟩
  let B : CommonFiniteJetInput F E E' A C D D' := ⟨rfl, residue⟩
  let uO : (ringOfIntegers E)ˣ :=
    unitGroupMulEquivRingOfIntegers E
      (unitGroupUnitPart E D.pi D.hpi u)
  let uO' : (ringOfIntegers E')ˣ :=
    unitGroupMulEquivRingOfIntegers E'
      (unitGroupUnitPart E' D'.pi D'.hpi u')
  let qL :=
    Ideal.Quotient.mk
      (IsLocalRing.maximalIdeal (ringOfIntegers E) ^ (D.n + 1))
      (uO : ringOfIntegers E)
  let qR :=
    Ideal.Quotient.mk
      (IsLocalRing.maximalIdeal (ringOfIntegers E') ^ (D'.n + 1))
      (uO' : ringOfIntegers E')
  have hQ : I.leftQuotient qL = I.rightQuotient qR := by
    dsimp [qL, qR]
    rw [show uO = unitGroupMulEquivRingOfIntegers E
        (unitGroupUnitPart E D.pi D.hpi u) from rfl,
      show uO' = unitGroupMulEquivRingOfIntegers E'
        (unitGroupUnitPart E' D'.pi D'.hpi u') from rfl,
      I.left_ambient, I.right_ambient]
    exact I.quotient_congruent hclose
  letI : CommRing I.Q := I.qRing
  let q : I.Q := I.leftQuotient qL
  have hleft : I.leftQuotient.symm q = qL := by
    simp [q]
  have hright : I.rightQuotient.symm q = qR := by
    apply I.rightQuotient.injective
    rw [I.rightQuotient.apply_symm_apply]
    simpa [q] using hQ
  have hformal :
      truncatedDVREquiv E D.e D.he D.h3 (D.n + 1)
          (Nat.succ_pos D.n) D.hprec D.pi D.hpi qL =
        transportTruncatedRing residue (D'.n + 1)
          (truncatedDVREquiv E' D'.e D'.he D'.h3 (D'.n + 1)
            (Nat.succ_pos D'.n) D'.hprec D'.pi D'.hpi qR) := by
    have ht := I.coordinate_transport q
    rw [hleft, hright] at ht
    exact ht.symm
  unfold localFiniteJet
  simp only [ringUnitToTruncatedFormal, MonoidHom.comp_apply]
  let EL := truncatedUnitsEquivQuotientUnits
    (ResidueField E) (D.n + 1) (Nat.succ_pos D.n)
  let ER := truncatedUnitsEquivQuotientUnits
    (ResidueField E') (D'.n + 1) (Nat.succ_pos D'.n)
  let uQL := Units.map
    (truncatedDVREquiv E D.e D.he D.h3 (D.n + 1)
      (Nat.succ_pos D.n) D.hprec D.pi D.hpi).toMonoidHom
    (Units.map
      (Ideal.Quotient.mk
        (IsLocalRing.maximalIdeal (ringOfIntegers E) ^ (D.n + 1))).toMonoidHom
      uO)
  let uQR := Units.map
    (truncatedDVREquiv E' D'.e D'.he D'.h3 (D'.n + 1)
      (Nat.succ_pos D'.n) D'.hprec D'.pi D'.hpi).toMonoidHom
    (Units.map
      (Ideal.Quotient.mk
        (IsLocalRing.maximalIdeal (ringOfIntegers E') ^ (D'.n + 1))).toMonoidHom
      uO')
  change EL.symm uQL =
    transportTruncatedUnits residue (D'.n + 1) (ER.symm uQR)
  rw [transportTruncatedUnits_quotientUnits residue (D'.n + 1)
    (Nat.succ_pos D'.n)]
  change EL.symm uQL =
    EL.symm (Units.map (transportTruncatedRing residue (D'.n + 1)).toMonoidHom uQR)
  apply congrArg (fun q => EL.symm q)
  apply Units.ext
  simpa [uQL, uQR, qL, qR] using hformal

theorem hcoordinate_of_common_iwahori_finite_quotient
    (C : CitedStrictParameterChange F E E' A)
    (D : KappaData E) (D' : KappaData E')
    (B : CommonFiniteJetInput F E E' A C D D')
    (I : CommonIwahoriFiniteQuotient F E E' A C D D' B)
    (u : Eˣ) (u' : E'ˣ)
    (hclose : CongruentAtDepth ((D.n + 1 : ℕ) : ℤ)
      (C.ι (u : E)) (C.ι' (u' : E'))) :
    localFiniteJet E D u =
      (by
        rw [← B.hdepth]
        exact transportTruncatedUnits B.residue (D'.n + 1)
          (localFiniteJet E' D' u')) := by
  rcases D with ⟨e, he, h3, pi, hpi, Psi, H, n, hn, hprec, hH, hHord⟩
  rcases D' with
    ⟨e', he', h3', pi', hpi', Psi', H', n', hn', hprec', hH', hHord'⟩
  rcases B with ⟨hdepth, residue⟩
  cases hdepth
  let D : KappaData E :=
    ⟨e, he, h3, pi, hpi, Psi, H, n, hn, hprec, hH, hHord⟩
  let D' : KappaData E' :=
    ⟨e', he', h3', pi', hpi', Psi', H', n, hn', hprec', hH', hHord'⟩
  let B : CommonFiniteJetInput F E E' A C D D' := ⟨rfl, residue⟩
  let uO : (ringOfIntegers E)ˣ :=
    unitGroupMulEquivRingOfIntegers E
      (unitGroupUnitPart E D.pi D.hpi u)
  let uO' : (ringOfIntegers E')ˣ :=
    unitGroupMulEquivRingOfIntegers E'
      (unitGroupUnitPart E' D'.pi D'.hpi u')
  have hQ :
      I.leftQuotient
          (Ideal.Quotient.mk
            (IsLocalRing.maximalIdeal (ringOfIntegers E) ^ (D.n + 1))
            (uO : ringOfIntegers E)) =
        I.rightQuotient
          (Ideal.Quotient.mk
            (IsLocalRing.maximalIdeal (ringOfIntegers E') ^ (D'.n + 1))
            (uO' : ringOfIntegers E')) := by
    rw [show uO = unitGroupMulEquivRingOfIntegers E
        (unitGroupUnitPart E D.pi D.hpi u) from rfl,
      show uO' = unitGroupMulEquivRingOfIntegers E'
        (unitGroupUnitPart E' D'.pi D'.hpi u') from rfl,
      I.left_ambient, I.right_ambient]
    exact I.quotient_congruent hclose
  have hformal :
      truncatedDVREquiv E D.e D.he D.h3 (D.n + 1)
          (Nat.succ_pos D.n) D.hprec D.pi D.hpi
          (Ideal.Quotient.mk
            (IsLocalRing.maximalIdeal (ringOfIntegers E) ^ (D.n + 1))
            (uO : ringOfIntegers E)) =
        transportTruncatedRing residue (D'.n + 1)
          (truncatedDVREquiv E' D'.e D'.he D'.h3 (D'.n + 1)
            (Nat.succ_pos D'.n) D'.hprec D'.pi D'.hpi
            (Ideal.Quotient.mk
              (IsLocalRing.maximalIdeal (ringOfIntegers E') ^ (D'.n + 1))
              (uO' : ringOfIntegers E'))) := by
    calc
      _ = I.leftCoordinate (I.leftQuotient
          (Ideal.Quotient.mk
            (IsLocalRing.maximalIdeal (ringOfIntegers E) ^ (D.n + 1))
            (uO : ringOfIntegers E))) :=
        (I.left_coordinate _).symm
      _ = I.leftCoordinate (I.rightQuotient
          (Ideal.Quotient.mk
            (IsLocalRing.maximalIdeal (ringOfIntegers E') ^ (D'.n + 1))
            (uO' : ringOfIntegers E'))) := congrArg I.leftCoordinate hQ
      _ = transportTruncatedRing residue (D'.n + 1)
          (I.rightCoordinate (I.rightQuotient
            (Ideal.Quotient.mk
              (IsLocalRing.maximalIdeal (ringOfIntegers E') ^ (D'.n + 1))
              (uO' : ringOfIntegers E')))) :=
        (I.coordinate_transport _).symm
      _ = transportTruncatedRing residue (D'.n + 1)
          (truncatedDVREquiv E' D'.e D'.he D'.h3 (D'.n + 1)
            (Nat.succ_pos D'.n) D'.hprec D'.pi D'.hpi
            (Ideal.Quotient.mk
              (IsLocalRing.maximalIdeal (ringOfIntegers E') ^ (D'.n + 1))
              (uO' : ringOfIntegers E'))) := by
        rw [I.right_coordinate]
  unfold localFiniteJet
  simp only [ringUnitToTruncatedFormal, MonoidHom.comp_apply]
  let EL := truncatedUnitsEquivQuotientUnits
    (ResidueField E) (D.n + 1) (Nat.succ_pos D.n)
  let ER := truncatedUnitsEquivQuotientUnits
    (ResidueField E') (D'.n + 1) (Nat.succ_pos D'.n)
  let qL := Units.map
    (truncatedDVREquiv E D.e D.he D.h3 (D.n + 1)
      (Nat.succ_pos D.n) D.hprec D.pi D.hpi).toMonoidHom
    (Units.map
      (Ideal.Quotient.mk
        (IsLocalRing.maximalIdeal (ringOfIntegers E) ^ (D.n + 1))).toMonoidHom
      uO)
  let qR := Units.map
    (truncatedDVREquiv E' D'.e D'.he D'.h3 (D'.n + 1)
      (Nat.succ_pos D'.n) D'.hprec D'.pi D'.hpi).toMonoidHom
    (Units.map
      (Ideal.Quotient.mk
        (IsLocalRing.maximalIdeal (ringOfIntegers E') ^ (D'.n + 1))).toMonoidHom
      uO')
  change EL.symm qL =
    transportTruncatedUnits residue (D'.n + 1) (ER.symm qR)
  rw [transportTruncatedUnits_quotientUnits residue (D'.n + 1)
    (Nat.succ_pos D'.n)]
  change EL.symm qL =
    EL.symm (Units.map (transportTruncatedRing residue (D'.n + 1)).toMonoidHom qR)
  apply congrArg (fun q => EL.symm q)
  apply Units.ext
  simpa [qL, qR] using hformal

theorem kappaBeta_eq_of_matched_degree_two_of_common_iwahori
    (C : CitedStrictParameterChange F E E' A)
    (D : KappaData E) (D' : KappaData E')
    (B : CommonFiniteJetInput F E E' A C D D')
    (I : CommonIwahoriFiniteQuotient F E E' A C D D' B)
    (hPsi : ∀ z : ResidueField E',
      D.Psi (B.residue z) = D'.Psi z)
    (hHtransport : residueLaurentTransport B.residue D'.H = D.H)
    (M : MatchedDegreeTwoPrincipalUnits F E E' A C D D' B) :
    KappaData.kappa E D M.u = KappaData.kappa E' D' M.u' := by
  refine GL3LLC.StrictKappaCrossFieldBridge.kappaBeta_eq_of_matched_degree_two_with_residue_transport
    F E E' A C D D' B hPsi hHtransport ?_ M
  intro u u' hclose
  exact hcoordinate_of_common_iwahori_finite_quotient
    F E E' A C D D' B I u u' hclose

theorem kappaBeta_eq_of_matched_degree_two_of_reduced_common_iwahori
    (C : CitedStrictParameterChange F E E' A)
    (D : KappaData E) (D' : KappaData E')
    (B : CommonFiniteJetInput F E E' A C D D')
    (I : ReducedCommonIwahoriFiniteQuotient F E E' A C D D' B)
    (hPsi : ∀ z : ResidueField E',
      D.Psi (B.residue z) = D'.Psi z)
    (hHtransport : residueLaurentTransport B.residue D'.H = D.H)
    (M : MatchedDegreeTwoPrincipalUnits F E E' A C D D' B) :
    KappaData.kappa E D M.u = KappaData.kappa E' D' M.u' := by
  refine GL3LLC.StrictKappaCrossFieldBridge.kappaBeta_eq_of_matched_degree_two_with_residue_transport
    F E E' A C D D' B hPsi hHtransport ?_ M
  intro u u' hclose
  exact hcoordinate_of_reduced_common_iwahori
    F E E' A C D D' B I u u' hclose

end

end GL3LLC.StrictIwahoriFiniteJetBridge
