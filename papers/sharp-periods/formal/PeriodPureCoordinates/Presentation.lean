module

public import PeriodPureCoordinates.Line
public import PeriodPureTwoRows.Coordinates

@[expose] public section

/-! # Row comparison from compatible affine coordinates. -/

noncomputable section

open Set Function
open scoped Classical
namespace SharpPeriods.PureCoordinates
open Cech AlgebraicPairs FormalComparison.Pair
variable {m : ℕ}

open AlgebraicBundleDiagram AlgebraicBundleCech PureGraded
variable {K : Type} [CommRing K] [Algebra ℂ K] (A : Covering m K)
  [∀i,Algebra ℂ (A.ring i)] [∀i,IsScalarTower ℂ K (A.ring i)] (n : ℕ)
attribute [local instance] rowGroup rowModule kernelAdd kernelModule

variable {V : Face m → Type} [∀i,AddCommGroup (V i)] [∀i,Module ℂ (V i)]
  (P : PureBott.Diagram (Koszul.index (Fin m)) V)

variable (R : Face m → Type) [∀s,CommRing (R s)] [∀s,Algebra K (R s)]
    [∀s,Algebra ℂ (R s)] [∀s,IsScalarTower ℂ K (R s)]

abbrev Restrict (K : Type) [CommRing K] (R : Face m → Type)
    [∀s,CommRing (R s)] [∀s,Algebra K (R s)] := ∀{s t : Face m},s≤t → R s →ₐ[K] R t

abbrev Coordinate {K : Type} [CommRing K] (A : Covering m K)
    (i : Index m) (D : Type) [CommRing D] [Algebra K D] := A.ring i ≃ₐ[K] D
abbrev Compatible {K : Type} [CommRing K] [Algebra ℂ K] (A : Covering m K)
    [∀i,Algebra ℂ (A.ring i)] := ∀i,IsScalarTower ℂ K (A.ring i)

structure Presentation (f : Restrict K R) where
  absolute : Absolute A
  e : ∀s,Coordinate A (chart s) (R s)
  pass : ∀{s t} (h : s≤t), (e t).toAlgHom.comp (toChart A h) = (f h).comp (e s).toAlgHom

variable {A R} {f : Restrict K R} (G : Presentation A R f)

def Presentation.model (u : ∀s,DeRham.Omega K (R s) n ≃ₗ[ℂ] V s)
    (e : ∀{s t} (h : s≤t) x,u t (DeRham.pull (f h) n x) = P.map h (u s x)) : Model A n P where
  absolute := G.absolute
  coord s := (PureTwoRows.pullLinear (G.e s) n).trans (u s)
  pass {s t} h x := by
    change u t (DeRham.pull (G.e t).toAlgHom n (DeRham.pull (toChart A h) n x)) = _
    rw [←DeRham.pull_comp,G.pass,DeRham.pull_comp]
    exact e h _
end SharpPeriods.PureCoordinates
