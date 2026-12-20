module

public import PeriodLogarithmicRows.Cover

@[expose] public section

/-!
# Logarithmic corrections from field points of an algebraic chart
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
variable (u : UnitOn S) (U : Op S)
def entry : (Op.ring U)ˣ := (u.regular U).choose

omit [Smooth S.hom] in
theorem reads (x : RationalEtale.Pt (Op.ring U)) : u.f (Op.point U x)=x (u.entry U:Op.ring U) :=
  (u.regular U).choose_spec x

omit [Smooth S.hom] in
theorem branch {X : Type} [TopologicalSpace X] (f : X → Schemes.Point S) {v : X → ℂ}
    (h : Continuous v) (e : ∀ t,Complex.exp (v t)=u.f (f t)) (w : X) :
    ∀ᶠ t in 𝓝 w,u.localLog (f w) (f t)-v t=u.localLog (f w) (f w)-v w := by
  have d : Continuous (fun t => (v t-v w).im) := Complex.continuous_im.comp (h.sub continuous_const)
  have a : -Real.pi < (v w-v w).im := by simp [Real.pi_pos]
  have b : (v w-v w).im < Real.pi := by simp [Real.pi_pos]
  filter_upwards [d.continuousAt (Ioo_mem_nhds a b)] with t ht
  simp only [localLog,← e,← Complex.exp_sub,Complex.log_exp ht.1 ht.2.le,sub_self,Complex.exp_zero,
    Complex.log_one,add_zero]
  abel
end UnitOn

namespace Frame
variable (A : Frame P m n)
variable (D : Image P) (C : Chart D.M)
open RelativeBetti.DiscMonodromy (Germ)
variable (g : Germ C.ring)

abbrev values : MarkedDisc.Data n m :=
  fun i j z => g.point z ((A.u i j).entry C.U:C.ring)

def parts : MarkedDisc.Parts (A.values D C g) := fun i j =>
  (MarkedDisc.factor (g.meromorphic _) (.of_forall (fun z => (((A.u i j).entry C.U).isUnit.map (g.point z)).ne_zero))).some

theorem branches {c : ℝ} {G : BoundaryTransport.Tube C.ring c} {p : MarkedDisc.Parts (A.values D C G.toGerm)}
    (h : p.Valid c) (w : RelativeBetti.Monodromy.left c) (i : Fin n) (j : Fin m) :
    ∀ᶠ t in 𝓝 w,A.logs (point D C G w) i j (point D C G t)-p.log t.val i j=
      A.logs (point D C G w) i j (point D C G w)-p.log w.val i j :=
  (A.u i j).branch _ ((continuous_apply _).comp ((continuous_apply _).comp (p.continuous h)))
    (fun t => (p.exp h t i j).trans ((A.u i j).reads _ _).symm) w
end Frame


end SharpPeriods.LogarithmicRows
