import GL3LLC.AffineWittLine
import GL3LLC.FourierRelativeResidue
import GL3LLC.FourierSpecialization
import GL3LLC.AffineLangUnits
import GL3LLC.FourierRelativeNorm

/-!
# Character evaluation on the automorphic side

Specialize a universal logarithmic residue and use explicit Witt
reciprocity to compute the displacement. The finite étale Witt torsor
realizes the resulting additive character on the whole affine line.
Norm pullback follows by forming the relative determinant first.
-/

open LanglandsFirstMainLemma
open scoped LaurentSeries Polynomial GL3LLC.CloseFields GL3LLC.Fourier
namespace GL3LLC

open AffineEtale

noncomputable section

namespace WittPolar

open WittLift LocalWeil

variable {k : Type} [Field k] [Finite k] [CharP k 3] {n : ℕ}

/-- Abbes–Saito (2010), proof of Proposition 8.11, (8.11.3), p. 1541.
The unramified trace modulo 3^(n+1) is the sum of Frobenius conjugates
on the truncated Witt ring. The sign here is for geometric reciprocity. -/
axiom explicit_residue (a : Vector k n) (b : Geometric k n) (hb : Root a b)
    (g : W k⸨X⸩) (z : ℕ) (hz : Displacement g b z)
    (A : Fin (n+1) → (WittVector 3 k)⸨X⸩) (hA : ∀ i, red k (A i) = a.coeff i)
    (X Y : (WittVector 3 k)⸨X⸩) (hx : red k X = (recMap _ g : k⸨X⸩)) (hy : X*Y = 1) :
    (z : ASW.W (n+1) (ZMod 3)) = -ASW.trace k
      (WittVector.truncate (n+1) ((ghost A * WittLift.derivation (WittVector 3 k) X * Y).coeff (-1)))

theorem character_residue (a : Vector k n)
    (A : Fin (n+1) → (WittVector 3 k)⸨X⸩) (hA : ∀ i, red k (A i) = a.coeff i)
    (u : k⸨X⸩ˣ) (X Y : (WittVector 3 k)⸨X⸩)
    (hx : red k X = (u : k⸨X⸩)) (hy : X*Y = 1) :
    character a u = ASW.additive (n+1) (ASW.trace k
      (WittVector.truncate (n+1) ((ghost A * WittLift.derivation (WittVector 3 k) X * Y).coeff (-1)))) := by
  obtain ⟨g,rfl⟩ := (reciprocity _).1 u
  obtain ⟨⟨b,hb⟩,h⟩ := character_spec a
  obtain ⟨⟨z,hz⟩,he⟩ := h b hb g
  have hd := explicit_residue a b hb g z hz A hA X Y hx hy
  apply Units.ext
  rw [he z hz,← ASW.additive_neg, hd,neg_neg]

end WittPolar

namespace Fourier

open WittPolar

variable {k : Type} [Field k] [Finite k] [CharP k 3] {n : ℕ}
  {B : Type*} [CommGroup B] [TopologicalSpace B] (e : ℂˣ →* B)

omit [Finite k] in
theorem witt_evaluation (a : TruncatedWittVector 3 (n+1) k[X]⸨X⸩) :
    Evaluable (k := k) e (fun _ _ _ _ y => character (mapW (n+1) (WittLift.map y) a)) := by
  intro G
  obtain ⟨w,hw⟩ := relative_ghost a G
  apply (ASW.weilLine (WittVector.truncate (n+1) w) e).congr
  intro L _ _ _ y
  obtain ⟨A,X,Y,hA,hX,hY,he⟩ := hw L y
  dsimp only
  rw [character_residue _ A hA _ X Y hX hY,he]
  have eq : mapW (n+1) y (WittVector.truncate (n+1) w) =
      WittVector.truncate (n+1) (WittVector.map y w) := by
    ext1 i
    simp [WittVector.map_coeff]
  rw [eq]

omit [Finite k] in
theorem as_evaluation (P : k[X]⸨X⸩) :
    Evaluable (k := k) e (fun L _ _ _ y => asChar L (WittLift.map y P)) := by
  intro G
  obtain ⟨R,h⟩ := relative_as P G
  apply (AS.trace_character R e).congr
  exact fun _ _ _ _ y => congrArg e (h _ y).symm

variable [IsTopologicalGroup B]

namespace Deformation

variable (D : Deformation k)

theorem inducing_evaluation :
    Evaluable (k := k) e (fun _ _ _ _ y => D.inducing y) := by
  intro G
  apply ((constant_evaluation (D.Γ / character D.a) G e).mul
    (witt_evaluation e (deformed D.a D.e D.l) G)).congr
  intro K _ _ _ y
  dsimp only [inducing,familyGamma,deformedGamma,familyTame]
  rw [ContinuousMonoidHom.mul_apply,map_mul]

theorem theta_evaluation (hx : Evaluable e D.xiFamily) (ν : ContinuousQuasiChar k⸨X⸩) :
    Evaluable e (D.thetaFamily ν) := by
  intro G
  obtain ⟨H,h⟩ := D.relative_norm G
  apply ((hx G).mul (constant_evaluation ν H e)).congr
  intro K _ _ _ y
  dsimp only [xiFamily,thetaFamily,theta]
  rw [ContinuousMonoidHom.mul_apply,h K y,map_mul]

end Deformation
end Fourier
end
end GL3LLC
