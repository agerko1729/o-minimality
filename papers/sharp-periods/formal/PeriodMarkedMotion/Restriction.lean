module

public import PeriodMarkedMotion.Lift
public import PeriodMarkedLine

@[expose] public section

/-!
# Exact restriction of the logarithmic cocycle to a fiber
-/

noncomputable section

namespace SharpPeriods.MarkedMotion

open Set Function CategoryTheory Filter MarkedLine RelativeBetti
open scoped Topology
set_option autoImplicit false

variable {S : Type} [TopologicalSpace S] {n m : ℕ}

open PathCocycles (Arc dlog Logs)
variable {F : Family S n m} {T : TopPair.{0}}
open PuncturePeriods (pole)
variable (F : Family S n m)

abbrev Family.V (x : S) := MarkedLine.V (F.a x) (F.b x)

def shift (x : S) (z : Fin m → ℂ) : F.V x := ∑ j,z j • eta (F.distinct x) j

theorem shift_ray (x : S) (z : Fin m → ℂ) (s : Cuts (F.distinct x)) (k : Fin m) :
    shift F x z (s.betti (.inl k))=z k := by
  simp only [shift,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
  rw [s.betti_apply]
  simp [s.eta_ray,mul_ite]

theorem shift_loop (x : S) (z : Fin m → ℂ) (s : Cuts (F.distinct x)) (i : Fin n) :
    shift F x z (s.betti (.inr i))=0 := by
  simp only [shift,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
  rw [s.betti_apply]
  simp only [s.eta_loop,mul_zero,Finset.sum_const_zero]

namespace Total.Lift
variable {F} {A : Total F T} {i : Fin n} (L : A.Lift i) {x : S} (f : F.space.pair x ⟶ T)
  (h : A.Includes f)

def log (j : Fin (m+1)) := L.value j (f.hom.right ((F.distinct x).mark j))
def ratio (j : Fin m) := L.log f j.succ-L.log f 0
include h

theorem correction_eq (j : Fin (m+1)) :
    L.correction (f.hom.right ((F.distinct x).mark j)) = L.log f j := by
  apply L.at_mark
  rw [h.coord,h.base]
  rfl

theorem restrict_value (p : Arc (Line (F.a x))) (q : PathHomology.Returns (F.space.pair x) p) :
    pull 1 f L.cls (PathHomology.path (F.space.pair x) ℂ p q) =
      dlog (pole (F.a x) i) p-(L.correction (f.hom.right (p 1))-L.correction (f.hom.right (p 0))) := by
  have eq : (A.coordUnit i).comp (PathHomology.image f p)=(pole (F.a x) i).comp p := by
    apply ContinuousMap.ext
    intro t
    change A.coord (f.hom.right (p t))-F.a (A.base (f.hom.right (p t))) i=(p t).val-F.a x i
    rw [h.coord,h.base]
  have t := PathHomology.value (F.space.pair x) ℂ (L.cocycle.pull f) p q
  have v := PathHomology.restriction f L.cocycle
  refine ((DFunLike.congr_fun v _).trans t).trans ?_
  exact congrArg (fun d => PathCocycles.increment d-_) eq

end Total.Lift


end SharpPeriods.MarkedMotion
