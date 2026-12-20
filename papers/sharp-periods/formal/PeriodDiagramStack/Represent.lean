module

public import PeriodDiagramStack.Tame

@[expose] public section

/-!
# An ordinary singular cocycle agreeing exactly with the integral on the fiber
-/

noncomputable section

open Set Filter Function CategoryTheory AlgebraicGeometry
open scoped Classical Topology AlgebraicGeometry

namespace SharpPeriods.DiagramStack

open AlgebraicBundleDiagram AlgebraicBundleSheet AlgebraicBundleBase
open Diagram.System Cycles.Chains
open scoped AffineRings
variable {K : Type} [CommRing K] [Algebra ℂ K] {G : Diagram.Shape}
  (S : Rings K G) (E : S.Presentation) (x : Pt K) (k : ℕ)
open AlgebraicBundlePeriod AlgebraicBundleLine AlgebraicBundleTransport AlgebraicBundleLimits

def pad (u : (Inside.active S E {x}).E) : (Inside.ordinary S {x}).E :=
  fun i n σ => ((Inside.tame S E {x}).sets i).value (u i) n σ.val

theorem restrict_pad (u : (Inside.active S E {x}).E) : (Domain.test S E {x}).f (pad S E x u) = u := by
  funext i n σ
  exact dite_eq_left σ.prop

variable [Algebra.FiniteType ℂ K]

theorem represents (v : S.rel.Z) :
    ∃ w : (Inside.ordinary S {x}).Z, (Inside.ordinary S {x}).cls w = homology S E x (S.rel.cls v) ∧
      (Domain.test S E {x}).f w.val = integrate S E x v.val := by
  let C := Inside.ordinary S {x}
  let D := Inside.active S E {x}
  let A := Domain.test S E {x}
  let B := integration S E x
  obtain ⟨w,hw⟩ := C.onto (homology S E x (S.rel.cls v))
  have he : D.cls (B.z v - A.z w) = 0 := by
    rw [map_sub,sub_eq_zero]
    change B.h (S.rel.cls v) = A.h (C.cls w)
    rw [hw]
    exact (characterized S E x _).symm
  obtain ⟨q,hq⟩ := (D.exact _).mp he
  let y := pad S E x q
  let z : C.Z := ⟨C.d y,C.square y⟩
  refine ⟨w+z,?_,?_⟩
  · rw [map_add,(C.exact z).mpr ⟨y,rfl⟩,add_zero,hw]
  change A.f (w.val + C.d y) = B.f v.val
  have h : A.f y = q := restrict_pad S E x q
  rw [map_add,← A.chain,h,hq]
  exact add_sub_cancel _ _

end SharpPeriods.DiagramStack
