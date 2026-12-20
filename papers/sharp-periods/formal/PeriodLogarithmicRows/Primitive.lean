module

public import PeriodLogarithmicRows.Frame

@[expose] public section

/-!
# Local analytic logarithms of the period units
-/

noncomputable section

namespace SharpPeriods.LogarithmicRows

open Set Function Filter AlgebraicGeometry CategoryTheory GeometricPeriods AlgebraicBundle
open RegularSections (Sect)
open RelativeBetti.Monodromy (forms)
open scoped Classical Schemes Topology AffineRings AlgebraicGeometry
set_option autoImplicit false

variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {m n : ℕ}


namespace UnitOn
variable (u : UnitOn S) (x : Schemes.Point S)

def localLog (y : Schemes.Point S) := Complex.log (u.f x)+Complex.log (u.f y/u.f x)

omit [Smooth S.hom] in
theorem near (h : u.f x≠0) : ∀ᶠ y in 𝓝 x,
    ContinuousAt (u.localLog x) y ∧ Complex.exp (u.localLog x y)=u.f y := by
  have g := u.f.continuous.div_const (u.f x)
  have v : u.f x/u.f x∈Complex.slitPlane := by simp [h]
  filter_upwards [g.continuousAt (Complex.isOpen_slitPlane.mem_nhds v)] with y hy
  refine ⟨continuousAt_const.add (g.continuousAt.clog hy),?_⟩
  rw [localLog,Complex.exp_add,Complex.exp_log h,Complex.exp_log (Complex.slitPlane_ne_zero hy),
    mul_div_cancel₀ _ h]

variable (U : Op S) (q : RationalEtale.Pt (Op.ring U))

omit [Smooth S.hom] in
theorem ne : u.f (Op.point U q)≠0 := by
  obtain ⟨a,h⟩ := u.regular U
  rw [h]
  exact (a.isUnit.map q).ne_zero

theorem analytic (D : Image P) (C : Chart D.M) {z : RationalEtale.Pt C.ring}
    (e : RationalSections.Local C.t z) :
    AnalyticAt ℂ (u.localLog (Op.point C.U z) ∘ RationalMorphism.track C e) (RationalEtale.coords C.t z) := by
  obtain ⟨a,h⟩ := u.regular C.U
  have t : (fun y => u.f (RationalMorphism.track C e y))=fun y => e.g y (a:Op.ring C.U) := funext fun _ => h _
  have p : AnalyticAt ℂ (fun y => u.f (RationalMorphism.track C e y)) (RationalEtale.coords C.t z) := by
    rw [t]; exact e.analytic _
  exact analyticAt_const.add (p.div_const.clog (by simp [RationalMorphism.center,u.ne]))
end UnitOn

namespace Frame
variable (A : Frame P m n)
abbrev logs (x : Schemes.Point S) := fun i j => (A.u i j).localLog x

theorem locally (U : Op S) (q : RationalEtale.Pt (Op.ring U)) (i : Fin n) :
    A.flat (A.logs (Op.point U q)) i∈P.germs (Op.point U q) := by
  let x := Op.point U q
  let s := {y | ∀ i j,ContinuousAt (A.logs x i j) y ∧ Complex.exp (A.logs x i j y)=(A.u i j).f y}
  have t : s∈𝓝 x := eventually_all.mpr fun i => eventually_all.mpr fun j =>
    (A.u i j).near x ((A.u i j).ne _ _)
  exact ⟨s,t,A.corrected _ (fun k j y hy => (hy k j).1.continuousWithinAt) (fun y hy k j => (hy k j).2) i⟩

end Frame


end SharpPeriods.LogarithmicRows
