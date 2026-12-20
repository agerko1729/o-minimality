module

public import PeriodHypercover.Limits

@[expose] public section

/-!
# The analytic matching space and its algebraic model
-/

noncomputable section

open Set Filter Function
open scoped Classical Topology

namespace SharpPeriods.Hypercover

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry Schemes

open Schemes FiniteSpace

namespace Truncated

variable {N k : ℕ} {D : Truncated N} {hk : k ≤ N} {n : ℕ}


namespace Boundary

variable {A B : Schemes.Space} (F : D.Boundary hk n A)

def comap (f : B ⟶ A) : D.Boundary hk n B where
  get hj u := f ≫ F.get hj u
  agree hi hj u v := by rw [F.agree hi hj,Category.assoc]

def map {E : Truncated N} (f : Hom D E) : E.Boundary hk n A where
  get hj u := F.get hj u ≫ f.app _ (hj.trans hk)
  agree hi hj u v := by rw [F.agree hi hj,Category.assoc,f.natural,Category.assoc]

def realize (p : Point A) : D.Match hk n :=
  ⟨fun j u => p ≫ F.get (Nat.le_of_lt_succ j.isLt) u,fun hi hj u v =>
    (F.comap p).agree hi hj u v⟩

theorem continuous_realize : Continuous F.realize :=
  Continuous.subtype_mk (continuous_pi fun _ => continuous_pi fun _ => continuous_along _) _

def point (x : D.Match hk n) : D.Boundary hk n (affine ℂ) :=
  ⟨fun hj u => D.entry x.val hj u,x.property⟩

theorem comap_realize (f : B ⟶ A) : (F.comap f).realize = F.realize ∘ along f := by
  funext p
  apply Subtype.ext
  funext j u
  exact (Category.assoc ..).symm

end Boundary

theorem continuous_entry {j : ℕ} (hj : j ≤ k) (u : Arrow j n) :
    Continuous (fun x : D.Match hk n => D.entry x.val hj u) :=
  (continuous_apply u).comp ((continuous_apply _).comp continuous_subtype_val)

def Shell.homeo (B : D.Shell hk n) : Point B.base.obj ≃ₜ D.Match hk n where
  toFun := B.face.realize
  invFun x := B.lift (Boundary.point x)
  left_inv p := B.ext' _ p fun hj u => B.read _ hj u
  right_inv x := Subtype.ext (funext fun j => funext fun u => B.read _ (Nat.le_of_lt_succ j.isLt) u)
  continuous_toFun := B.face.continuous_realize
  continuous_invFun := B.cont _ fun hj u => by
    have e : along (B.face.get hj u) ∘ (fun x => B.lift (Boundary.point x)) =
        (fun x : D.Match hk n => D.entry x.val hj u) := funext fun _ => B.read _ hj u
    rw [e]
    exact continuous_entry hj u

end Truncated

end SharpPeriods.Hypercover
