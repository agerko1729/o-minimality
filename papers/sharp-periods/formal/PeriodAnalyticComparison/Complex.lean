module

public import PeriodAnalyticComparison.Forms

@[expose] public section

/-!
# The induced morphism of analytic de Rham complexes
-/

namespace SharpPeriods.AnalyticComparison

open Set Function Filter CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicBundle GeometricPeriods GeometricComparison HodgeBundles HodgeComparison HodgeSheaf AnalyticDR

set_option autoImplicit false

noncomputable section

/-!
## Maps on sheaves of forms and horizontal sections
-/

section acSheaf

open scoped Classical Topology AlgebraicGeometry Schemes
open Opposite TopologicalSpace
variable {S : Schemes.Space} {M N : S.left.Modules} {F : Connection M} {G : Connection N} {f : M ⟶ N}
variable (h : RationalMorphism.Flat G F f) {x : Points S}
variable (k : ℕ) (U : Opens (Points S))

def onForms : (omega F k).sections U →ₗ[ℂ] (omega G k).sections U :=
  (push h k).restrict fun _ hs =>
    ⟨fun _ hx => analytic h (hs.1 _ hx),fun x hx => funext fun a => congrFun (hs.2 x hx) (probe h a)⟩

theorem form_cut {V : Opens (Points S)} (i : V ≤ U) (s : (omega F k).sections U) :
    onForms h k V ((omega F k).res i s) = (omega G k).res i (onForms h k U s) := by
  apply Rule.ext
  intro x hx
  rw [Rule.res_eq _ _ _ hx]
  exact funext fun a => congrFun ((omega F k).res_eq i s hx) (probe h a)

def onSolutions : (HodgeSheaf.solutions F).sections U →ₗ[ℂ] (HodgeSheaf.solutions G).sections U :=
  (fibers f).restrict fun _ hs =>
    ⟨fun _ hx => flat h (hs.1 _ hx),fun x hx => (congrArg (Map.fiber f x) (hs.2 x hx)).trans (map_zero _)⟩

theorem solution_cut {V : Opens (Points S)} (i : V ≤ U) (s : (HodgeSheaf.solutions F).sections U) :
    onSolutions h V ((HodgeSheaf.solutions F).res i s) = (HodgeSheaf.solutions G).res i (onSolutions h U s) := by
  apply Rule.ext
  intro x hx
  rw [Rule.res_eq _ _ _ hx]
  exact congrArg (Map.fiber f x) ((HodgeSheaf.solutions F).res_eq i s hx)

def solutionMap : (HodgeSheaf.solutions F).sheaf ⟶ (HodgeSheaf.solutions G).sheaf :=
  Rule.map (onSolutions h) (solution_cut h _)

def formMap : Ω F k ⟶ Ω G k := Rule.map (onForms h k) (form_cut h k _)

end acSheaf

/-!
## The induced morphism of analytic de Rham complexes
-/

section acComplex

open scoped Classical Topology AlgebraicGeometry Schemes
open Opposite TopologicalSpace
variable {S : Schemes.Space} {M N : S.left.Modules} {F : Connection M} {G : Connection N} {f : M ⟶ N}
variable (h : RationalMorphism.Flat G F f) {x : Points S}
variable [Smooth S.hom] [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]
  [SheafOfModules.IsLocallyFree N] [SheafOfModules.IsFiniteType N]
theorem derivative (k : ℕ) (U : Opens (Points S)) (s : (omega F k).sections U) :
    dLocal G k U (onForms h k U s) = onForms h (k+1) U (dLocal F k U s) := by
  apply Rule.ext
  intro x hx
  rw [dLocal_eq _ _ _ _ hx]
  exact funext fun a => (congrFun (dLocal_eq F k U s hx) (probe h a)).symm

theorem comm (k : ℕ) : formMap h k ≫ d G k = d F k ≫ formMap h (k+1) := by
  refine CategoryTheory.Sheaf.hom_ext (NatTrans.ext (funext fun U => ?_))
  exact ModuleCat.hom_ext (LinearMap.ext (derivative h k U.unop))

def degree : (i : ℤ) → (complex F).X i ⟶ (complex G).X i
  | .ofNat k => formMap h k
  | .negSucc _ => 0

theorem differential (i : ℤ) : degree h i ≫ (complex G).d i (i+1) = (complex F).d i (i+1) ≫ degree h (i+1) := by
  rw [complex_d,complex_d]
  cases i with
  | ofNat k => exact comm h k
  | negSucc k => exact zero_comp.trans zero_comp.symm

def chain : complex F ⟶ complex G := CochainComplex.ofHom (degree h) (differential h)

theorem leading_square : (leading F).into ≫ (chain h).f 0 = solutionMap h ≫ (leading G).into := by
  refine CategoryTheory.Sheaf.hom_ext (NatTrans.ext (funext fun U => ?_))
  refine ModuleCat.hom_ext (LinearMap.ext fun t => ?_)
  rfl

end acComplex

end
end SharpPeriods.AnalyticComparison
