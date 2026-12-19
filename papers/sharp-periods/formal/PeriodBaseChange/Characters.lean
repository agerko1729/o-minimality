module

public import PeriodBaseChange.Arrow

@[expose] public section

/-!
# Complex points and the change of coefficient ring
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBase

open Set Function
open scoped Classical

open scoped AffineRings
open AlgebraicPairs AffineRings Cech

namespace Arrow

variable {m : ℕ} {K L : Type} [CommRing K] [Algebra ℂ K] [CommRing L] [Algebra ℂ L]
  {u : K →ₐ[ℂ] L} {A : Covering m K} {B : Covering m L}
  [∀ i, Algebra ℂ (A.ring i)] [∀ i, IsScalarTower ℂ K (A.ring i)]
  [∀ i, Algebra ℂ (B.ring i)] [∀ i, IsScalarTower ℂ L (B.ring i)]
  (f : Arrow u A B)

def complex (i : Index m) : A.ring i →ₐ[ℂ] B.ring i where
  toRingHom := (f.atNode i).map
  commutes' r := by
    rw [IsScalarTower.algebraMap_apply ℂ K (A.ring i),IsScalarTower.algebraMap_apply ℂ L (B.ring i)]
    exact ((f.atNode i).base _).trans (congrArg (algebraMap L (B.ring i)) (u.commutes r))

def point (i : Index m) : C(B.points i,A.points i) :=
  AffineRings.restrict (f.complex i) (f.along i)

theorem base (i : Index m) (x : B.points i) :
    A.basePoint i (f.point i x) = (B.basePoint i x).comp u :=
  AlgHom.ext (fun a => congrArg x.val ((f.atNode i).base a))

theorem realize (i j : Index m) (h : Le i j) (x : B.points j) :
    A.arrow i j h (f.point j x) = f.point i (B.arrow i j h x) :=
  Subtype.ext (AlgHom.ext (fun a => congrArg x.val (DFunLike.congr_fun (f.comm _ _ h) a)))

end Arrow
end SharpPeriods.RelativeBase
