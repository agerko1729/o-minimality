module

public import PeriodAnalyticDR.Calculus

@[expose] public section

/-!
# The analytic de Rham differentials as sheaf morphisms
-/

noncomputable section

open Set Filter CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped Classical Topology

namespace SharpPeriods.AnalyticDR

open AlgebraicGeometry AlgebraicBundle HodgeComparison HodgeSheaf
open Hodge (Vec)
open scoped AlgebraicGeometry Schemes

variable {X : Schemes.Space} {M : X.left.Modules} {F : Connection M}

variable {k : ℕ} {x : Points X} {s t : Forms F k}
variable [Smooth X.hom] [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]

variable (F k) (U : Opens (Points X))

def dLocal (s : (omega F k).sections U) : (omega F (k+1)).sections U :=
  ⟨Rule.cut U (exterior s.val), (omega F (k+1)).cut_mem U (fun _ hx =>
    LocalForm.derivative (s.property.1 _ hx))⟩

theorem dLocal_eq (s : (omega F k).sections U) (hx : x ∈ U) :
    (dLocal F k U s).val x = exterior s.val x := Rule.cut_eq U hx _

def dSection : (omega F k).sections U →ₗ[ℂ] (omega F (k+1)).sections U where
  toFun := dLocal F k U
  map_add' s t := by
    apply Rule.ext
    intro x hx
    change (dLocal F k U (s+t)).val x = (dLocal F k U s).val x + (dLocal F k U t).val x
    rw [dLocal_eq _ _ _ _ hx, dLocal_eq _ _ _ _ hx, dLocal_eq _ _ _ _ hx]
    exact exterior_add (s.property.1 _ hx) (t.property.1 _ hx)
  map_smul' c s := by
    apply Rule.ext
    intro x hx
    change (dLocal F k U (c • s)).val x = c • (dLocal F k U s).val x
    rw [dLocal_eq _ _ _ _ hx, dLocal_eq _ _ _ _ hx]
    exact congrFun (exterior_smul c s.val) x

theorem d_res {W : Opens (Points X)} (h : W ≤ U) (s : (omega F k).sections U) :
    dSection F k W ((omega F k).res h s) = (omega F (k+1)).res h (dSection F k U s) := by
  apply Rule.ext
  intro x hx
  rw [Rule.res_eq _ _ _ hx]
  change (dLocal F k W _).val x = (dLocal F k U s).val x
  rw [dLocal_eq _ _ _ _ hx, dLocal_eq _ _ _ _ (h hx)]
  exact exterior_congr (Rule.cut_near W hx s.val)

def Ω (k : ℕ) : Sheaves X := (omega F k).sheaf

def d : Ω F k ⟶ Ω F (k+1) := Rule.map (dSection F k) (d_res F k _)

theorem square_section (s : (omega F k).sections U) :
    dLocal F (k+1) U (dLocal F k U s) = 0 := by
  apply Rule.ext
  intro x hx
  rw [dLocal_eq _ _ _ _ hx]
  exact (exterior_congr (Rule.cut_near U hx (exterior s.val))).trans
    (LocalForm.square (s.property.1 x hx))

theorem square : d F k ≫ d F (k+1) = 0 := by
  refine CategoryTheory.Sheaf.hom_ext (NatTrans.ext (funext fun U => ?_))
  exact ModuleCat.hom_ext (LinearMap.ext (square_section F k U.unop))

end SharpPeriods.AnalyticDR
