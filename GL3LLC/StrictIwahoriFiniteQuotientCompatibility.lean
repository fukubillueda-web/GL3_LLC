import GL3LLC.StrictIwahoriFiniteJetBridge

/-!
# Compatibility of the reduced and full strict Iwahori interfaces

The reduced common-Iwahori record stores the canonical truncated-DVR
transport directly.  The older record stores the same information using
coordinate maps out of the common quotient.  This file proves the conversion
between the two presentations by composing the canonical coordinates with the
inverse quotient equivalences.  No common quotient or BH realization is
constructed here; those remain explicit inputs.
-/

namespace GL3LLC.StrictIwahoriFiniteJetBridge

open GL3LLC.StrictKappaFiniteJetBridge
open GL3LLC.StrictKappaParameterChange
open GL3LLC.StrictKappaCrossFieldBridge
open GL3LLC.LocalCorrectionCharacter

section

variable (F E E' A : Type*)
  [Field F] [Field E] [Field E'] [Field A]
  [CharZero F] [CharZero E] [CharZero E'] [CharZero A]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [ValuativeRel E'] [TopologicalSpace E'] [IsNonarchimedeanLocalField E']
  [ValuativeRel A] [TopologicalSpace A] [IsNonarchimedeanLocalField A]
  [Algebra F E] [Algebra F E'] [Algebra F A]

noncomputable def ReducedCommonIwahoriFiniteQuotient.toCommon
    (C : CitedStrictParameterChange F E E' A)
    (D : KappaData E) (D' : KappaData E')
    (B : CommonFiniteJetInput F E E' A C D D')
    (I : ReducedCommonIwahoriFiniteQuotient F E E' A C D D' B) :
    CommonIwahoriFiniteQuotient F E E' A C D D' B := by
  letI : CommRing I.Q := I.qRing
  refine
    { Q := I.Q
      ambientQuotient := I.ambientQuotient
      leftQuotient := I.leftQuotient
      rightQuotient := I.rightQuotient
      quotient_congruent := I.quotient_congruent
      left_ambient := I.left_ambient
      right_ambient := I.right_ambient
      leftCoordinate :=
        (truncatedDVREquiv E D.e D.he D.h3 (D.n + 1)
          (Nat.succ_pos D.n) D.hprec D.pi D.hpi).toRingHom.comp
          I.leftQuotient.symm.toRingHom
      rightCoordinate :=
        (truncatedDVREquiv E' D'.e D'.he D'.h3 (D'.n + 1)
          (Nat.succ_pos D'.n) D'.hprec D'.pi D'.hpi).toRingHom.comp
          I.rightQuotient.symm.toRingHom
      left_coordinate := ?_
      right_coordinate := ?_
      coordinate_transport := ?_ }
  · intro x
    simp [RingHom.comp_apply]
  · intro x
    simp [RingHom.comp_apply]
  · intro q
    exact I.coordinate_transport q

end

end GL3LLC.StrictIwahoriFiniteJetBridge
