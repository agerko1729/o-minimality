module

public import PeriodMarkedMotion.Endpoint

@[expose] public section

/-!
# A logarithmic cohomology class on the total pair
-/

noncomputable section

namespace SharpPeriods.MarkedMotion

open Set Function CategoryTheory Filter MarkedLine RelativeBetti
open scoped Topology
set_option autoImplicit false

variable {S : Type} [TopologicalSpace S] {n m : ℕ}

open PathCocycles (Arc dlog Logs)
variable {F : Family S n m} {T : TopPair.{0}}
namespace Total
variable (A : Total F T) (i : Fin n)

def coordUnit : C(T.right,ℂ) := ⟨fun z => A.coord z-F.a (A.base z) i,
  A.coord.continuous.sub ((F.poles i).comp A.base.continuous)⟩

theorem unit_ne (z : T.right) : A.coordUnit i z ≠ 0 := sub_ne_zero.mpr (A.inside z i)

/-- All logarithms are required on the parameter space only. There
need not be a continuous logarithm of the coordinate unit. -/
structure Lift where
  value : Fin (m+1) → C(T.right,ℂ)
  exp : ∀ j z,Complex.exp (value j z)=F.b (A.base z) j-F.a (A.base z) i

namespace Lift
variable {A i} (L : A.Lift i)

def correction (z : T.right) := ∑ j,L.value j z * A.indicator j z

theorem at_mark (z : T.right) {k : Fin (m+1)} (h : A.coord z=F.b (A.base z) k) :
    L.correction z=L.value k z := by
  simp [correction,A.indicator_eq h,mul_ite]

def integral (p : Arc T.right) := dlog (A.coordUnit i) p-(L.correction (p 1)-L.correction (p 0))

theorem cocycle : PathHomology.Cocycle T L.integral := by
  constructor
  · have a := PathCocycles.dlog_closed (A.coordUnit i) (A.unit_ne i)
    let b := fun p : Arc T.right => L.correction (p 1)-L.correction (p 0)
    have c : PathCocycles.Closed b := PathCocycles.Primitive.closed (v:=L.correction) fun _ => rfl
    intro x
    unfold integral
    exact (sub_add_sub_comm _ _ _ _).trans (congrArg₂ (·-·) (a x) (c x))
  intro p
  let q := T.hom.hom.comp p
  obtain ⟨j,hj⟩ := A.route p
  have d (t) : A.coord (q t)=F.b (A.base (q t)) j := hj t
  have e : Logs ((A.coordUnit i).comp q) ((L.value j).comp q) :=
    fun t => (L.exp j (q t)).trans (congrArg (·-F.a (A.base (q t)) i) (d t).symm)
  change dlog _ q-(L.correction (q 1)-L.correction (q 0))=0
  rw [dlog,e.increment_eq,L.at_mark _ (d 1),L.at_mark _ (d 0)]
  exact sub_self _

def cls : Cohomology T 1 := PathHomology.period T ℂ L.cocycle

end Lift
end Total


end SharpPeriods.MarkedMotion
