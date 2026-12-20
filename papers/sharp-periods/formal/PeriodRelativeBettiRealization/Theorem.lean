module

public import PeriodRelativeBettiRealization.Mixed
public import PeriodRelativeBettiRealization.Strata
public import PeriodRelativeBettiRealization.Language

@[expose] public section

/-!
# Uniform realization and sharpness for the scalar rational Riemann–Hilbert language
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.PerversePeriods

open scoped BigOperators

open CategoryTheory AlgebraicGeometry GeometricPeriods AlgebraicBundle
open scoped Schemes AlgebraicGeometry
attribute [local instance] HasDerivedCategory.standard


open SharpLN.LN SharpLN.Filtration Converse
open HodgeBundles

structure Claims : Prop where
  realization : ∀ {S : Schemes.Space} [Smooth S.hom] (P : Pair S) (d : ℤ), Unique P d
  ordinary : ∀ {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {d : ℤ} (D : Image P),
    D.shift = d → RegularSingular D.F → ∃ E : Realization P d, E.image = D
  comparison : ∀ {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {d : ℤ} (A B : Realization P d),
    (∃! e : A.M ≅ B.M, A.Corresponds B e) ∧
    ∀ e : A.M ≅ B.M, A.Corresponds B e ↔ A.Matches B e
  derived : ∀ {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {d : ℤ} {A B : Realization P d}
    {e : A.M ≅ B.M} (h : A.Corresponds B e),
    A.comparison ≪≫ (shiftFunctor _ d).mapIso (DerivedCategory.Q.mapIso h.complexes) = B.comparison
  integral : ∀ {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {d : ℤ} {A B : Realization P d}
    {e : A.M ≅ B.M}, A.Corresponds B e → ∀ x : Schemes.Point S,
    (Map.fiber e.hom x) ⁻¹' MixedComparison.integral B.image x = MixedComparison.integral A.image x ∧
    (Map.fiber e.hom x) ⁻¹' MixedComparison.rational B.image x = MixedComparison.rational A.image x
  mixed : ∀ {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {d : ℤ} {A B : Realization P d}
    {e : A.M ≅ B.M}, A.Corresponds B e → ∀ {l : ℕ} {depth : Fin l → ℕ}
    (F : Bifiltered A.image.F depth) (m : Hodge.Decomposition.Graded A.image.identify F),
    MixedComparison.Transfers A.image B.image F m e
  evaluation : ∀ {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {d : ℤ} (A : Realization P d)
    {U : S.left.Opens} (s : Γ(A.M,U)) (x : Schemes.Point S) (b : P.cycles x),
    (A.dual x b).eval s = A.period s x b
  transport : ∀ {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {d : ℤ} (A : Realization P d)
    {x y : Schemes.Point S} (γ : Path x y) (u : P.cycles x) (v : P.cycles y),
    P.Travels γ u v ↔ A.dual y v = parallel A.L.connection (.mk γ) (A.dual x u)
  strata : ∀ {S : Schemes.Space} [LocallyOfFiniteType S.hom] [CompactSpace S.left]
    {I : Type} [Finite I] (V W : I → Schemes.Space) (p : ∀ j, V j ⟶ S) (i : ∀ j, W j ⟶ V j)
    [∀ j, LocallyOfFiniteType (V j).hom] [∀ j, CompactSpace (V j).left]
    [∀ j, IsClosedImmersion (i j).left], Conclusion V W p i
  language : ∀ n (X : Set (RealSpace n)), (Def constructed X ↔ Def periods X) ∧
    (Def periods X ↔ Def GeometricScalar.periods X)
  canonical : LocalPeriods.LocalClass.Conclusion constructed
  estimates : LocalPeriods.LocalClass.Conclusion periods

theorem verified : Claims where
  realization := unique
  ordinary := realizes
  comparison A B := ⟨A.compare B,fun e => Realization.corresponds_iff e⟩
  derived := Realization.Corresponds.square
  integral := Realization.Corresponds.coefficients
  mixed := Realization.Corresponds.mixed
  evaluation := Realization.eval
  transport := Realization.paths
  strata := simultaneous
  language n X := ⟨equivalent n X,all_choice.equivalent n X⟩
  canonical := unconditional
  estimates := estimates

end SharpPeriods.PerversePeriods
