import GL3LLC.BoundaryCubeResidueCompatibility
import GL3LLC.ResidualCharThree

open GL3LLC
open GL3LLC.ResidualCharThree
open LanglandsFirstMainLemma

namespace GL3LLC.BoundaryCanonicalResiduePhase

section

variable {k : Type*} [Field k] [Fintype k] [CharP k 3]

/-- The quartic boundary phase calculation for the canonical absolute-trace
residue character.  Frobenius invariance is supplied by the existing finite
field trace theorem, not postulated at the boundary. -/
theorem quartic_root_absolute_trace_phase
    (psi0 : FiniteAddChar (ZMod 3))
    {C D y : k} (hC : C ≠ 0) (hD : D ≠ 0)
    (hy : y ^ 4 - C * y ^ 3 + D ^ 2 = 0) :
    absoluteTraceAddCharThreeUnits k psi0 (-(C ^ 2 / D)) =
      absoluteTraceAddCharThreeUnits k psi0 (-(y ^ 2 / D)) := by
  exact GL3LLC.BoundaryCubeResidueCompatibility.quartic_root_residue_phase
    (absoluteTraceAddCharThreeUnits k psi0)
    (fun z => absoluteTraceAddCharThreeUnits_cube k psi0 z)
    hC hD hy

end

section InitialCompatibility

variable {F L k : Type*} [CommGroup F] [CommGroup L] [Field k]
  [Fintype k] [CharP k 3]

/-- The initial trace-zero cube compatibility with the canonical residue
character.  The three manuscript local evaluations remain explicit inputs;
the scalar compatibility itself is derived. -/
theorem initial_boundary_cube_compatibility_absolute_trace
    (psi0 : FiniteAddChar (ZMod 3))
    (xi : L →* ℂˣ) (ι : F →* L) (omega : F →* ℂˣ)
    {C D y : k} (hC : C ≠ 0) (hD : D ≠ 0)
    (hy : y ^ 4 - C * y ^ 3 + D ^ 2 = 0)
    (beta : L) (A : F) (phiGamma : ℂˣ)
    (hbase : xi.comp ι = omega)
    (hxi_unit : xi (beta ^ 3 / ι A) =
      absoluteTraceAddCharThreeUnits k psi0 (-(C ^ 2 / D)))
    (hphiGamma : phiGamma =
      absoluteTraceAddCharThreeUnits k psi0 (-(y ^ 2 / D))) :
    xi beta ^ 3 = omega A * phiGamma := by
  exact GL3LLC.BoundaryCubeResidueCompatibility.initial_boundary_cube_compatibility
    xi ι omega (absoluteTraceAddCharThreeUnits k psi0)
    (fun z => absoluteTraceAddCharThreeUnits_cube k psi0 z)
    hC hD hy beta A phiGamma hbase hxi_unit hphiGamma

end InitialCompatibility

end GL3LLC.BoundaryCanonicalResiduePhase
