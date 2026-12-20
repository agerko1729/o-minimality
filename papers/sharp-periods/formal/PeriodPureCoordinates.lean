module

public import PeriodPureCoordinates.Atlas

@[expose] public section

/-! # Absolute scheme-pair cohomology in compatible coordinates on affine intersections. -/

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

structure Rows (X : Model A n P) : Prop where
  horizontal : ∀v, X.map (drow (system A) n v) = P.d (X.map v)
  vanishes : (∀j,Subsingleton (V j)) → ∀k,PureDegeneration.RowExact (system A) k n
  off : ∀q z,P.Generator q z → ∀k,n+q≠k → PureDegeneration.RowExact (system A) k n
  line : ∀q z,P.Generator q z → Nonempty (ℂ ≃ₗ[ℂ] Horizontal (system A) (n+q) n)

open CategoryTheory AlgebraicGeometry Schemes
structure Claims : Prop where
  read : ∀{m : ℕ} {K : Type} [CommRing K] [Algebra ℂ K] (A : Covering m K)
    [∀i,Algebra ℂ (A.ring i)] [∀i,IsScalarTower ℂ K (A.ring i)] (n : ℕ)
    (V : Face m → Type) [∀i,AddCommGroup (V i)] [∀i,Module ℂ (V i)]
    (P : PureBott.Diagram (Koszul.index (Fin m)) V) (X : Model A n P), Rows A n P X
  coordinates : ∀ {m : ℕ} {X Y : Schemes.Space} [IsEmpty Y.left] {C : Cover X m} {b : Y ⟶ X}
    (R : Face m → Type) [∀s,CommRing (R s)] [∀s,Algebra ℂ (R s)] (f : Restrict ℂ R),
    Atlas R f C → ∀(T : Regions C b) (p : X ⟶ affine ℂ),Nonempty (Presentation (T.covering p) R f)

theorem verified : Claims := by
  constructor
  · intro m K _ _ A _ _ n V _ _ P X
    exact ⟨X.horizontal,fun h k => X.vanishes k h,fun _ _ h k => X.off k h,fun _ _ h => X.line h⟩
  intro m X Y _ C b R _ _ f G T p
  exact ⟨G.presentation T p⟩
end SharpPeriods.PureCoordinates
