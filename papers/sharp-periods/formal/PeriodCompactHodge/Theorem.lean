module

public import PeriodCompactHodge.Polar
public import PeriodDeligneProjectiveCurves

@[expose] public section

/-!
# Intrinsic Hodge comparison and boundary admissibility in arbitrary genus
-/

noncomputable section

namespace SharpPeriods.CompactHodge

open Set Function Filter CategoryTheory AlgebraicGeometry PureCup
open Schemes (Space Point along affine)
open DeligneTerms (Pure)
open DeligneCech (points)
open DeligneRational (dual)
open DeligneMarked (Mark mixed)
open DelignePureAbsolute (absolute)
open RelativePotential (Gives)
open scoped Classical Schemes Topology
set_option autoImplicit false
variable (X : Space) [Pure X] {U : Mark X} (t : U.Finite)


open GeometricPeriods (Pair)
open CompactRows (first)
open CompactMotion (Marking)
open DeligneStrata (Structure)
attribute [local instance] hausdorff
variable {X} {S : Space} [Smooth S.hom] {P : Pair S} {n : ℕ}
  (L : Marking P.space (points X) n)

def Conclusion (h : Isomorphism L) := ∃ a : Pure X, @Result X a S _ P n L h ∧
  DeligneSystems.Admissible (@family X a S _ P n L h) 0 2

omit [Pure X] in
theorem curve [PureIntrinsic.Projective X] [IsIntegral X.left] [SmoothOfRelativeDimension 1 X.hom]
    (h : Isomorphism L) (b : Fin n → (S ⟶ X)) (k : ∀ j x,L.mark j x=along (b j) x) : Conclusion L h := by
  have g := DeligneProjectiveCurves.curve X
  have := g.pure
  have : IsProper X.hom := PureIntrinsic.proper X
  have := PureIntrinsic.points X
  have t := result L h b k
  exact ⟨g.pure,t,t.boundary (DelignePureAbsolute.ordinary X g.polar 1)⟩

structure Claims : Prop where
  canonical : ∀ (X : Space) [Pure X] [CompactSpace (Point X)] (x : H X),
    ∃! f : Raw (points X) 1,∀ (U : Mark X) (t : U.Finite),Gives (lift X t x).val f
  comparison : ∀ {X : Space} [Pure X] {S : Space} [Smooth S.hom] {P : Pair S} {n : ℕ}
    (L : Marking P.space (points X) n) (h : Isomorphism L) [CompactSpace (Point X)] [UniversallyClosed X.hom]
    (b : Fin n → (S ⟶ X)),(∀ j x,L.mark j x=along (b j) x) → Result L h
  curves : ∀ {X S : Space} [Smooth S.hom] {P : Pair S} {n : ℕ} (L : Marking P.space (points X) n)
    [PureIntrinsic.Projective X] [IsIntegral X.left] [SmoothOfRelativeDimension 1 X.hom] (h : Isomorphism L)
    (b : Fin n → (S ⟶ X)),(∀ j x,L.mark j x=along (b j) x) → Conclusion L h

theorem verified : Claims := ⟨@determines,@result,@curve⟩

end SharpPeriods.CompactHodge
