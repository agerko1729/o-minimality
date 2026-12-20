module

public import PeriodHodgeCurves.Power

@[expose] public section

/-!
# Meromorphic interpolation through a matrix invertible off the center
-/

noncomputable section

open Set Function Filter CategoryTheory AlgebraicGeometry
open scoped Classical SharpPeriods.Schemes AlgebraicGeometry Topology

namespace SharpPeriods.HodgeCurves

open RationalFunctions
variable {m : ℕ} {M : ℂ → Matrix (Fin m) (Fin m) ℂ} {f u : ℂ → V m}

theorem matrix (hm : ∀ i j,MeromorphicAt (fun t => M t i j) 0)
    (he : ∀ᶠ y in 𝓝[≠] 0,(M y).det ≠ 0 ∧ (M y).mulVec (u y) = f y) :
    (∀ i,MeromorphicAt (fun t => u t i) 0) ↔ ∀ i,MeromorphicAt (fun t => f t i) 0 := by
  constructor
  · intro h i
    have e : MeromorphicAt (fun t => ∑ j,M t i j * u t j) 0 :=
      MeromorphicAt.fun_sum fun j _ => (hm i j).mul (h j)
    exact e.congr (he.mono fun t ht => congrFun ht.2 i)
  intro h i
  let N := update M 0 1
  let v := update f 0 (u 0)
  have hn : M =ᶠ[𝓝[≠] 0] N := by filter_upwards [self_mem_nhdsWithin] with z hz; exact (update_of_ne hz ..).symm
  have hv : f =ᶠ[𝓝[≠] 0] v := by filter_upwards [self_mem_nhdsWithin] with z hz; exact (update_of_ne hz ..).symm
  refine HodgeCoordinates.solve (M:=N) (f:=v) (fun a b => (hm a b).congr
    (hn.mono fun z e => congrFun (congrFun e a) b)) (fun a => (h a).congr (hv.mono fun z e => congrFun e a)) ?_ i
  filter_upwards [eventually_nhdsWithin_iff.mp he] with z hz
  by_cases e : z = 0
  · subst z; simp [N,v]
  simpa only [N,v,update_of_ne e] using hz e

end SharpPeriods.HodgeCurves
