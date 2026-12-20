module

public import PeriodRelativeBettiDisc.Local

@[expose] public section

/-!
# The local monodromy theorem for relative algebraic families at arbitrary analytic punctures
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.DiscMonodromy

open scoped BigOperators

open Set Filter Function CategoryTheory AlgebraicGeometry AlgebraicBundle Monodromy
open scoped Classical Topology Schemes RelativeBetti.Geometric

structure Claims : Prop where
  approximation : ∀ (B : Type) [CommRing B] [Algebra ℂ B] [Algebra.IsStandardSmooth ℂ B]
    (A : Germ B), ∀ᶠ c in atBot, deformable A c
  localSystem : ∀ (S : Schemes.Space) [Smooth S.hom] (P : GeometricPeriods.Pair S) (c : ℝ)
    (f : C(punctured c,Schemes.Point S)), Meromorphic f → ∀ (a : punctured c) (γ : Path a a),
      Conclusion P (γ.map f.continuous)
  boundary : ∀ (S T : Schemes.Space) [Smooth S.hom] [LocallyOfFiniteType T.hom]
    (u : S ⟶ T) [IsImmersion u.left] (g : ℂ → Schemes.Point T), HodgeComparison.Curve g 0 →
      Visits g u → ∀ᶠ c in atBot, ∃! f, GoodLift g u c f
  strata : ∀ (S T : Schemes.Space) [LocallyOfFiniteType T.hom] (u : S ⟶ T) [IsImmersion u.left]
    (B : Geometric.Partition S univ) (g : ℂ → Schemes.Point T), MeromorphicMap g → Visits g u →
      ∃! D : Geometric.Piece S, D ∈ B.pieces ∧ Visits g (D.enter ≫ u)
  families : ∀ (S T : Schemes.Space) [LocallyOfFiniteType S.hom] [LocallyOfFiniteType T.hom]
    (J : Type) [Finite J] (V W : J → Schemes.Space) (q : ∀ j, V j ⟶ S) (b : ∀ j, W j ⟶ V j)
    [∀ j, LocallyOfFiniteType (q j).left] [∀ j, QuasiCompact (q j).left] [∀ j, IsClosedImmersion (b j).left]
    (u : S ⟶ T) [IsImmersion u.left] (g : ℂ → Schemes.Point T),
      HodgeComparison.Curve g 0 ∨ MeromorphicMap g → Visits g u → Simultaneous V W q b u g

theorem verified : Claims where
  approximation _ _ _ _ A := standard A
  localSystem _ _ P _ f h _ γ := puncture f P h γ
  boundary _ _ _ _ u _ g := boundary g u
  strata _ _ _ u _ B g := partition u B g
  families _ _ _ _ _ _ V W q b _ _ _ u _ g h v :=
    families V W q b u g (h.elim (at_boundary g) id) v

end SharpPeriods.RelativeBetti.DiscMonodromy
