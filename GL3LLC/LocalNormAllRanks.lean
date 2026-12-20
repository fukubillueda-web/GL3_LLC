import GL3LLC.NormPullbackConstants
import GL3LLC.LocalStandardCartan

/-!
# Lemma 6.4 for arbitrary matrix rank

Use the half-value of the Godement–Jacquet factor on the determinant
twist. The only hypotheses on the two values are exactly the two
displayed identities. The proof needs no separability of E over F.
-/
open LanglandsFirstMainLemma

namespace GL3LLC.NormPullbackConstants

open GeneralIwahori Full.LocalStandard ArtinTraceCharacter

variable (F E T K : Type) [Field F] [Field E] [Field T] [Field K]
  [Algebra F E] [Algebra F T] [Algebra F K] [Algebra E K] [Algebra T K]
  [IsScalarTower F E K] [IsScalarTower F T K]
  [Module.Finite F E] [Module.Finite F T] [Module.Finite T K]
  (hK : Module.finrank E K = Module.finrank F T)

local notation "n" => Module.finrank F T
local notation "ι" => Units.map (RingHom.toMonoidHom (algebraMap E K))

variable [Module.Finite E K]
variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel T] [TopologicalSpace T] [IsNonarchimedeanLocalField T]
  [ValuativeExtension F T] [Algebra.IsSeparable F T]
  [TopologicalSpace E] [IsTopologicalRing E] [TopologicalSpace K] [IsModuleTopology E K]
  [IsTopologicalRing F] [IsModuleTopology F T]
  (ξ : ContinuousQuasiChar E) (ν : ContinuousQuasiChar F) (ψ : LocalAddCharData F)
  (X : Eˣ)

local notation "ψT" => traceAddCharData F T ψ
local notation "ξT" => ContinuousQuasiChar.compNorm (S := K) ξ
local notation "νT" => ContinuousQuasiChar.compNorm (S := T) ν

variable {b : ℕ} {V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
  (π : Representation ℂ (GroupN F b) V) (πT : Representation ℂ (GroupN T b) V')

include hK in
theorem any_rank (gF gT : ℂˣ)
    (hF : (datum (twistN π ν) ψ (1/2)).eps =
      (ξ X : ℂ)⁻¹ * (ν (normUnits F E X) : ℂ)⁻¹ *
      (ψ.character (Algebra.trace F E (X:E)) : ℂ) * gF)
    (hT : (datum (twistN πT νT) ψT (1/2)).eps =
      (ξT (ι X) : ℂ)⁻¹ * (νT (normUnits T K (ι X)) : ℂ)⁻¹ *
      ((ψT).character (Algebra.trace T K (ι X : K)) : ℂ) * gT) :
    (datum (twistN πT νT) ψT (1/2)).eps =
      (datum (twistN π ν) ψ (1/2)).eps ^ n * gT / (gF : ℂ) ^ n :=
  conceptual F E T K hK ξ ν ψ X _ _ gF gT gF.ne_zero hF hT

end GL3LLC.NormPullbackConstants
