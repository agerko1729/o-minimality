module

public import PeriodGeometricDiagram.Equation
public import PeriodGeometricDiagram.Pull

@[expose] public section

/-!
# Reindexing fiber evaluations under scheme base change
-/

noncomputable section

open Set Filter Function CategoryTheory AlgebraicGeometry
open scoped Classical Topology AlgebraicGeometry

namespace SharpPeriods.GeometricDiagram

open AlgebraicBundleDiagram AlgebraicBundleSheet
open scoped AffineRings Schemes

variable {K : Type} [CommRing K] [Algebra ℂ K] {G : Diagram.Shape}
  (B : Rings K G) (k : ℕ)

variable {S X Y : Schemes.Space} [LocallyOfFiniteType S.hom]
  (p : X ⟶ S) (i : Y ⟶ X) (f : C(Pt K,Schemes.Point S))

open GeometricStrata
variable {B k p i f}
  {U : Set (Pt K)} {g : Schemes.affine K ⟶ S}

def Link.down [LocallyOfFiniteType (Schemes.affine K).hom] (L : Link B k (Schemes.pr₂ p g) (Schemes.pullMap p g i) (spec K) U) :
    Link B k p i (points g) U where
  homology u := (L.homology u).trans (lin p i k g (spec K u))
  travels γ h b c := (L.travels γ h b c).trans (Schemes.base_travels p i k g (γ.map (spec K).continuous) _ _)

omit [LocallyOfFiniteType S.hom] in
theorem moved {V : Type*} (a : ∀ s, Schemes.betti p i s k → V)
    {s t : Schemes.Point S} (e : s = t) (b : Schemes.betti p i s k) :
    a t (move p i k e b) = a s b := by subst t; rfl

variable [Smooth (Schemes.affine K).hom] [LocallyOfFiniteType X.hom] [CompactSpace X.left] [IsClosedImmersion i.left] [CompactSpace S.left]
  (T : RelativeBetti.Geometric.Supports p i (range g.left))
  (L : Link B k p i (points g) univ)

abbrev Link.changed : Link B (GeometricStrata.change p i k g T).degree (GeometricStrata.change p i k g T).p
    (GeometricStrata.change p i k g T).i (spec K) univ := L.change

theorem Link.evaluation {V : Type*} (a : ∀ s, Schemes.betti p i s k → V)
    (x : Schemes.Point (Schemes.affine K)) (b : cycles B k (FreeConnection.read x)) :
    a _ (lin p i k g x ((L.changed T).point x b)) = a _ (L.homology _ b) := by
  let c := fun y z => a _ (lin p i k g y z)
  have e := moved c (spec_read x) (L.change.homology _ b)
  refine e.trans ?_
  let M := lin p i k g (spec K (FreeConnection.read x))
  exact congrArg (a _) (M.apply_symm_apply _)

end SharpPeriods.GeometricDiagram
