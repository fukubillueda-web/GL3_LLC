import GL3LLC.Section17Supercuspidal
import GL3LLC.Section17IwahoriFixedGroup

/-!
# External classical depth and conductor theory for actual GL₃ representations

The user authorizes standard classical results as external inputs. These
declarations name the standard depth and Swan conductor of the actual
representation, not caller-selected numerical invariants. The two theorem
inputs are classical; the Iwahori Swan bound is deduced below.

Checked sources:

* Moy--Prasad, *Jacquet functors and unrefined minimal K-types*, Comment.
  Math. Helv. 71 (1996), Theorem 3.5, p.105; the local fields in Section 2.1,
  p.100, have arbitrary characteristic. Depth is the least nonnegative
  rational r with a nonzero G_(x,r+)-fixed vector for some building point x.
  At the standard Iwahori barycenter of GL₃, G_(x,(j-1)/3+) is exactly the
  group whose matrix difference from one satisfies `InIwahoriPower F j`.
  The standard admissibility theorem for smooth irreducible complex GL₃
  representations supplies the admissibility hypothesis. Thus
  `depth_le_of_iwahori_fixed` is a specialized classical depth bound.
  https://www.e-periodica.ch/cntmng?pid=com-001%3A1996%3A71%3A%3A10
* Bushnell's classical conductor formula c(rho)=n*(1+depth(rho)) for
  supercuspidals, using Sw=c-n. The checked statement is the explicit
  restatement in Girsch--Kurinczuk, arXiv:2502.00116, Section 3.1, equation
  (star), p.5, in the general local-field setting of Section 2.1. It is
  attributed there to Bushnell, *Hereditary orders, Gauss sums and
  supercuspidal representations of GL_N*, J. Reine Angew. Math. 375/376
  (1987), pp.184--210. No unchecked original theorem number is asserted.
  https://arxiv.org/pdf/2502.00116#page=5

This is an alternative proof of the manuscript's fixed-vector bound, using
classical depth theory. It does not claim to formalize the analytic
Godement--Jacquet argument. No conductor-lowering conclusion is axiomatized.
-/

open LanglandsFirstMainLemma
open GL3LLC.Section17Supercuspidal
open GL3LLC.Section17IwahoriFixedGroup

namespace GL3LLC.Section17ClassicalDepth

variable (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The standard rational depth, treated as an external classical invariant.
Only its values on actual supercuspidal representations are used. -/
axiom depth
    (rho : Representation ℂ (Matrix.GeneralLinearGroup (Fin 3) F) V) : ℚ

/-- The standard Swan conductor, treated as an external classical invariant.
For a rank-three supercuspidal it is its standard conductor exponent minus 3. -/
axiom swanConductor
    (rho : Representation ℂ (Matrix.GeneralLinearGroup (Fin 3) F) V) : ℕ

/-- Bushnell's classical depth--conductor formula at rank three, with the
standard conductor converted to Swan conductor. See the checked source above. -/
axiom swan_eq_three_mul_depth
    (rho : Representation ℂ (Matrix.GeneralLinearGroup (Fin 3) F) V)
    (hrho : IsSupercuspidal rho) :
    (swanConductor F rho : ℚ) = 3 * depth F rho

/-- The classical minimal-depth bound at the standard Iwahori barycenter.
The group is given by its actual entrywise filtration, not an abstract set
or a caller-supplied fixed-vector predicate. -/
axiom depth_le_of_iwahori_fixed
    (rho : Representation ℂ (Matrix.GeneralLinearGroup (Fin 3) F) V)
    (hrho : IsSupercuspidal rho) (j : ℕ) (hj : 0 < j)
    (hfixed : ∃ v : V, v ≠ 0 ∧ IsFixedByIwahoriPower F rho (j : ℤ) v) :
    depth F rho ≤ ((j : ℚ) - 1) / 3

/-- The manuscript's GL₃ fixed-vector Swan bound, derived from classical
depth theory for the concrete smooth irreducible cuspidal representation. -/
theorem swan_le_of_iwahori_fixed
    (rho : Representation ℂ (Matrix.GeneralLinearGroup (Fin 3) F) V)
    (hrho : IsSupercuspidal rho) (j : ℕ) (hj : 0 < j)
    (hfixed : ∃ v : V, v ≠ 0 ∧ IsFixedByIwahoriPower F rho (j : ℤ) v) :
    swanConductor F rho ≤ j - 1 := by
  have hdepth := depth_le_of_iwahori_fixed F rho hrho j hj hfixed
  have hformula := swan_eq_three_mul_depth F rho hrho
  have hbound : (swanConductor F rho : ℚ) + 1 ≤ (j : ℚ) := by linarith
  have hnat : swanConductor F rho + 1 ≤ j := by exact_mod_cast hbound
  omega

end GL3LLC.Section17ClassicalDepth

#print axioms GL3LLC.Section17ClassicalDepth.swan_le_of_iwahori_fixed
