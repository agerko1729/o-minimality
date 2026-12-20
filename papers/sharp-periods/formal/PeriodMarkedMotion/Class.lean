module

public import PeriodMarkedMotion.Restriction

@[expose] public section

/-!
# The flat representative of a varying logarithmic class
-/

noncomputable section

namespace SharpPeriods.MarkedMotion

open Set Function CategoryTheory Filter MarkedLine RelativeBetti
open scoped Topology
set_option autoImplicit false

variable {S : Type} [TopologicalSpace S] {n m : ℕ}

open PathCocycles (Arc dlog Logs)
variable {F : Family S n m} {T : TopPair.{0}}
theorem shift_add (F : Family S n m) (x : S) (u v : Fin m → ℂ) :
    shift F x (u+v)=shift F x u+shift F x v := by simp [shift,add_smul,Finset.sum_add_distrib]

theorem shift_sub (F : Family S n m) (x : S) (u v : Fin m → ℂ) :
    shift F x (u-v)=shift F x u-shift F x v := by simp [shift,sub_smul,Finset.sum_sub_distrib]

namespace Total.Lift
variable {A : Total F T} {i : Fin n} (L : A.Lift i) {x : S} (f : F.space.pair x ⟶ T)
  (h : A.Includes f)
include h

theorem pull : RelativeBetti.pull 1 f L.cls=omega (F.distinct x) i-shift F x (L.ratio f) := by
  let s := cuts (F.distinct x)
  apply s.ext
  intro j
  have d := L.restrict_value f h (s.arc j) (s.returns j)
  refine d.trans ?_
  change _ = omega (F.distinct x) i (s.cycle ℂ j)-shift F x (L.ratio f) (s.cycle ℂ j)
  have u := omega_value (F.distinct x) i (s.arc j) (s.returns j)
  refine congrArg₂ (·-·) u.symm ?_
  rw [← s.betti_apply]
  cases j with
  | inl j =>
    rw [shift_ray]
    change L.correction (f.hom.right (s.rays j 1))-L.correction (f.hom.right (s.rays j 0))=_
    rw [(s.rays j).target,(s.rays j).source,L.correction_eq f h,L.correction_eq f h]
    rfl
  | inr k =>
    rw [shift_loop]
    change L.correction (f.hom.right ((s.radius k).loop 1))-L.correction (f.hom.right ((s.radius k).loop 0))=_
    rw [(s.radius k).returns,sub_self]

end Total.Lift


end SharpPeriods.MarkedMotion
