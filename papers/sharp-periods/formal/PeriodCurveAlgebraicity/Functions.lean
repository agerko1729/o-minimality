module

public import PeriodCurveAlgebraicity.Paths

@[expose] public section

/-!
# Polynomial dependence survives taking a residue of the algebra of all functions
-/

noncomputable section

namespace SharpPeriods.CurveAlgebraicity

open Set Function Filter
open SharpLN.LN AlgebraicBundleSheet Cycles Cycles.Chains Volumes Boxes Charts
open scoped BigOperators Classical Topology
set_option autoImplicit false

variable {X B : Type} [CommRing B] [Algebra ℂ B]
def lift (t : X → ℝ) : X → ℂ := fun i => t i
theorem pair_eval {R A D : Type} [CommRing R] [CommRing A] [CommRing D] [Algebra R A] [Algebra R D]
    (h : A →ₐ[R] D) (x y : A) (p:MvPolynomial (Fin 2) R) :
    MvPolynomial.aeval ![h x,h y] p=h (MvPolynomial.aeval ![x,y] p) := by
  have e : ![h x,h y]=fun i => h (![x,y] i) := by funext i;fin_cases i <;> rfl
  rw [e,←MvPolynomial.comp_aeval]
  rfl

theorem dependent (f : (X → ℂ) →ₐ[ℂ] B) (t y:X → ℝ)
    (h : ∃p:RPoly 2,p≠0 ∧ ∀x,MvPolynomial.eval ![t x,y x] p=0) :
    ¬AlgebraicIndependent ℂ ![f (lift t),f (lift y)] := by
  obtain ⟨p,b,c⟩ := h
  let q := MvPolynomial.map (algebraMap ℝ ℂ) p
  have d : q≠0 := by
    intro z
    exact b (MvPolynomial.map_injective _ (algebraMap ℝ ℂ).injective (z.trans (map_zero _).symm))
  have e : MvPolynomial.aeval ![lift t,lift y] q=0 := by
    funext i
    let w := Pi.evalAlgHom ℂ (fun _:X => ℂ) i
    change w (MvPolynomial.aeval ![lift t,lift y] q)=0
    rw [←pair_eval]
    change MvPolynomial.aeval ![(algebraMap ℝ ℂ) (t i),(algebraMap ℝ ℂ) (y i)] q=0
    rw [show q=MvPolynomial.map _ p from rfl,MvPolynomial.aeval_map_algebraMap]
    change MvPolynomial.aeval ![(Algebra.ofId ℝ ℂ) (t i),(Algebra.ofId ℝ ℂ) (y i)] p=0
    rw [pair_eval,MvPolynomial.aeval_eq_eval,c,map_zero]
  exact fun a => d (a (by rw [pair_eval,e,map_zero,map_zero]))


end SharpPeriods.CurveAlgebraicity
