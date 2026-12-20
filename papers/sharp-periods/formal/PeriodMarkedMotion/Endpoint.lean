module

public import PeriodMarkedMotion.Total

@[expose] public section

/-!
# The relative constants on the total space and on its fibers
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
variable (A : Total F T)

def delta (j : Fin m) (p : Arc T.right) :=
  A.indicator j.succ (p 1)-A.indicator j.succ (p 0)

theorem constant (j : Fin m) : PathHomology.Cocycle T (A.delta j) where
  closed := PathCocycles.Primitive.closed (v:=A.indicator j.succ) fun _ => rfl
  relative p := by
    obtain ⟨k,hk⟩ := A.route p
    change A.indicator _ (T.hom (p 1))-A.indicator _ (T.hom (p 0))=0
    rw [A.indicator_eq (hk 1),A.indicator_eq (hk 0),sub_self]

def eta (j : Fin m) : Cohomology T 1 := PathHomology.period T ℂ (A.constant j)

variable {x : S} (f : F.space.pair x ⟶ T)

structure Includes : Prop where
  base : ∀ z : Line (F.a x),A.base (f.hom.right z)=x
  coord : ∀ z : Line (F.a x),A.coord (f.hom.right z)=z.val

theorem endpoint (h : A.Includes f) (j : Fin m) (z : Line (F.a x)) :
    A.indicator j.succ (f.hom.right z)=MarkedLine.endpoint (F.distinct x) j z := by
  simp only [indicator,h.coord,h.base,MarkedLine.endpoint,Subtype.ext_iff,Distinct.mark]

theorem constant_pull (h : A.Includes f) (j : Fin m) :
    pull 1 f (A.eta j)=MarkedLine.eta (F.distinct x) j := by
  refine (PathHomology.restriction f _).trans (PathHomology.equal ℂ _ _ fun p => ?_)
  exact congrArg₂ (·-·) (A.endpoint f h j (p 1)) (A.endpoint f h j (p 0))

end Total


end SharpPeriods.MarkedMotion
