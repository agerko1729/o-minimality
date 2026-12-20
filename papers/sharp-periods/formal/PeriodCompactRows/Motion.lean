module

public import PeriodProperPrimitives
public import PeriodCompactMotion
public import PeriodBettiModel.Flat
public import PeriodRegularSections
public import PeriodBoundaryInvariance

@[expose] public section

/-!
# Horizontal correction of relative period sections
-/

noncomputable section

namespace SharpPeriods.CompactRows

open Set Function Filter CategoryTheory AlgebraicGeometry
open GeometricPeriods PureCup RegularSections
open Schemes (Space Point along)
open DeligneCech (points)
open Hodge (Vec)
open MixedComparison (V)
open AlgebraicBundle (Op)
open ProperPrimitives (route locus Patch)
open scoped Classical Schemes Topology AffineRings
set_option autoImplicit false
variable {S X : Space} [Smooth S.hom] {P : Pair S} {n : ℕ}


abbrev Flat (P : Pair S) (U : Set (Point S)) (v : Sect P) := P.space.Flat P.degree U v
abbrev Move (P : Pair S) {x y : Point S} (γ : Path x y) := BettiModel.move P.space P.degree P.stable γ

structure Motion (P : Pair S) (X : Space) (n : ℕ) where
  b : Fin n → (S ⟶ X)
  shift : ∀ x,(Fin n → ℂ) →ₗ[ℂ] V P x
  move : ∀ {x y : Point S} (γ : Path x y) p,Move P γ (shift x p)=shift y p

namespace Motion
variable (B : Motion P X n)
abbrev column (p : Fin n → ℂ) : Sect P := fun x => B.shift x p
theorem flat (p : Fin n → ℂ) : Flat P univ (B.column p) :=
  (BettiModel.flat P.space P.degree P.stable _ _).mpr fun _ _ => B.move _ p

abbrev adjust (v : Sect P) (p : Fin n → Point X → ℂ) : Sect P :=
  fun x => v x-B.shift x (route B.b p x)

def Follows (v : Sect P) := ∃ f : Raw (points X) 1,RelativePotential.Analytic f ∧
  ∀ t : Patch (n:=n) f,Flat P (locus B.b t.U) (B.adjust v t.p)

end Motion

abbrev first (P : Pair S) := {P with degree:=1}
variable [T2Space (Point X)] (L : CompactMotion.Marking P.space (points X) n)
  (b : Fin n → (S ⟶ X)) (e : ∀ j x,L.mark j x=along (b j) x)

def motion : Motion (first P) X n := ⟨b,L.shift,fun γ p => L.flat γ P.stable p⟩

include e in
theorem follows (f : Raw (points X) 1) (h : diff f=0) (t : RelativePotential.Analytic f) :
    (motion L b).Follows (fun x => L.period x f h) := by
  refine ⟨f,t,fun A => (BettiModel.flat P.space 1 P.stable _ _).mpr ?_⟩
  intro x y γ k
  have v := L.corrected_move γ P.stable h (L.local_route γ A.p A.U A.pulls (fun i j => (e j _).symm ▸ k i j))
  simp only [γ.source,γ.target,e] at v
  exact v

end SharpPeriods.CompactRows
