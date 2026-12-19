module

public import PeriodBaseChange.Total

@[expose] public section

/-!
# Induced semilinear map on the cohomology of the total complex
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBase

open Set Function
open scoped Classical

open Cech AlgebraicPairs DeRham Hartshorne

namespace Arrow

variable {m : ℕ} {K L : Type} [CommRing K] [Algebra ℂ K] [CommRing L] [Algebra ℂ L]
  {u : K →ₐ[ℂ] L} {A : Covering m K} {B : Covering m L} (f : Arrow u A B) (k : ℕ)

theorem graded {x : A.cochains.Cochain} (hx : x ∈ A.cochains.grade k) : f.total x ∈ B.cochains.grade k :=
  fun n i h => by rw [component,hx n i h,map_zero]

theorem cycle {x : A.cochains.Cochain} (hx : x ∈ A.cochains.cycles k) : f.total x ∈ B.cochains.cycles k :=
  ⟨f.graded k hx.1,(f.differential x).symm.trans ((congrArg f.total hx.2).trans f.total.map_zero)⟩

theorem boundary {x : A.cochains.Cochain} (hx : x ∈ A.cochains.boundaries k) :
    f.total x ∈ B.cochains.boundaries k := by
  cases k with
  | zero => exact (congrArg f.total hx).trans f.total.map_zero
  | succ k =>
    obtain ⟨v,hv,rfl⟩ := hx
    exact ⟨f.total v,f.graded k hv,(f.differential v).symm⟩

def cycles : A.cochains.cycles k →ₛₗ[u.toRingHom] B.cochains.cycles k :=
  (f.total.domRestrict _).codRestrict _ (fun x => f.cycle k x.2)

theorem same (x y : A.cochains.cycles k) (h : A.cochains.classOf k x = A.cochains.classOf k y) :
    B.cochains.classOf k (f.cycles k x) = B.cochains.classOf k (f.cycles k y) := by
  rw [A.cochains.same] at h
  rw [B.cochains.same]
  change f.total _ - f.total _ ∈ _
  rw [← map_sub]
  exact f.boundary k h

def send (x : A.cochains.Cohomology k) : B.cochains.Cohomology k :=
  B.cochains.classOf k (f.cycles k (A.cochains.surj k x).choose)

private theorem send_eq (x : A.cochains.cycles k) :
    f.send k (A.cochains.classOf k x) = B.cochains.classOf k (f.cycles k x) :=
  f.same k _ _ (A.cochains.surj k _).choose_spec

/-- Pullback is semilinear over the prescribed base change. -/
def induced : A.cochains.Cohomology k →ₛₗ[u.toRingHom] B.cochains.Cohomology k where
  toFun := f.send k
  map_add' a b := by
    obtain ⟨x,rfl⟩ := A.cochains.surj k a
    obtain ⟨y,rfl⟩ := A.cochains.surj k b
    rw [← map_add,send_eq,send_eq,send_eq,map_add,map_add]
  map_smul' r a := by
    obtain ⟨x,rfl⟩ := A.cochains.surj k a
    rw [← map_smul,send_eq,send_eq,map_smulₛₗ,map_smul]

theorem induced_class (x : A.cochains.cycles k) :
    f.induced k (A.cochains.classOf k x) = B.cochains.classOf k (f.cycles k x) := f.send_eq _ _

end Arrow
end SharpPeriods.RelativeBase
