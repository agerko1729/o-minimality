module

public import PeriodRelativeBettiBaseChange.Lattice
public import PeriodRelativeBettiBaseChange.Uniform
public import PeriodRelativeBettiBaseChange.Obstruction
public import PeriodRelativeBettiBaseChange.Periods

@[expose] public section

/-!
# Base change and the perverse comparison of the original relative direct images
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.BaseChange

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry LongExact Schemes AlgebraicBundle
open scoped Schemes Geometric AlgebraicGeometry TensorProduct
open SharpLN.LN SharpLN.Filtration Converse Set
attribute [local instance] HasDerivedCategory.standard

structure Claims : Prop where
  universal : ∀ {S X : Space} [LocallyOfFiniteType X.hom] [CompactSpace X.left] (p : X ⟶ S)
    [UniversallyClosed p.left], IsProperMap (along p)
  proper : ∀ {S T : Space} [LocallyOfFiniteType S.hom] [LocallyOfFiniteType T.hom] [CompactSpace T.left]
    (A : Node S) (u : T ⟶ S) [IsProper A.p.left], IsIso (derived A u) ∧ IsIso (derivedC A u)
  openBase : ∀ {S T : Space} [LocallyOfFiniteType S.hom] [LocallyOfFiniteType T.hom] [CompactSpace T.left]
    (A : Node S) (u : T ⟶ S), Topology.IsOpenEmbedding (along u) → IsIso (derived A u) ∧ IsIso (derivedC A u)
  analytic : ∀ {S T : Space} [LocallyOfFiniteType S.hom] [LocallyOfFiniteType T.hom] [CompactSpace T.left]
    (A : Node S) (u : T ⟶ S) [T2Space (Point A.X)] [T2Space (Point T)],
    IsProperMap (along A.p) → IsIso (derived A u) ∧ IsIso (derivedC A u)
  full : ∀ {S T : Space} [LocallyOfFiniteType S.hom] [LocallyOfFiniteType T.hom] [CompactSpace T.left]
    (A : Node S) (u : T ⟶ S), (IsIso (derived A u) ↔ Computes A u) ∧ (IsIso (derivedC A u) ↔ Computes A u) ∧
      (Computes A u → Nonempty (originalQ A u ≅ (image (A.change u)).obj) ∧
        Nonempty (originalC A u ≅ (imageC (A.change u)).obj))
  criterion : ∀ {S T : Space} [LocallyOfFiniteType S.hom] [LocallyOfFiniteType T.hom] [CompactSpace T.left]
    (A : Node S) (u : T ⟶ S), Local.Stable (A.change u).space → (Computes A u ↔ ∀ k x, Good (pos A k) (along u x))
  generic : ∀ {S : Space} [LocallyOfFiniteType S.hom] {I : Type} [Finite I] (P : I → Node S),
    ∃ D : Set S.left, IsOpen D ∧ Dense D ∧ ∀ (V : Space) [LocallyOfFiniteType V.hom]
    [CompactSpace V.left] (g : V ⟶ S), (∀ x,Schemes.origin (along g x) ∈ D) → ∀ i,
      IsIso (derived (P i) g) ∧ IsIso (derivedC (P i) g)
  stalks : ∀ {S : Space} [LocallyOfFiniteType S.hom] (A : Position S) [IsProper A.p.left] (x : Point S),
    Good A x ∧ FiniteDimensional ℚ (stalk A x)
  higherImages : ∀ {S T : Space} [LocallyOfFiniteType S.hom] [LocallyOfFiniteType T.hom] [CompactSpace T.left]
    (A : Node S) (u : T ⟶ S) (k : ℕ),
      (Lift.degree (ShQ T) k).map (derived A u) = (shift A u k).hom ≫ higher (pos A k) u ∧
      (Lift.degree (ShC T) k).map (derivedC A u) = (shiftC A u k).hom ≫ higherC A u k
  restriction : ∀ {S T : Space} [LocallyOfFiniteType S.hom] [LocallyOfFiniteType T.hom] [CompactSpace T.left]
    (A : Position S) (u : T ⟶ S) (x : Point T),
      (Transfer.source (Image.map u) x A.higher).hom ≫ (site x).map (higher A u) ≫ spec (target A u) x =
        spec A (along u x) ≫ (groups A u x).hom
  strata : ∀ {S : Space} [LocallyOfFiniteType S.hom] [CompactSpace S.left] {I : Type} [Finite I]
    (P : I → Node S) [∀ i, IsProper (P i).p.left], Conclusion P
  arrows : ∀ {S T : Space} [LocallyOfFiniteType S.hom] [LocallyOfFiniteType T.hom] [CompactSpace T.left]
    (u : T ⟶ S) (A : Triple S) j,
      OriginalLES.onPair u A j ≫ (A.change u).arrow j = (pullQ u).map (A.arrow j) ≫ OriginalLES.onPair u A j.next
  common : ∀ {S : Space} [LocallyOfFiniteType S.hom] [CompactSpace S.left] {I : Type} [Finite I]
    (P : I → Triple S) [∀ i, IsProper (P i).p.left], OriginalLES.Common P
  dense : ∀ {S : Space} [LocallyOfFiniteType S.hom] [CompactSpace S.left] {I : Type} [Finite I]
    (P : I → Triple S), OriginalLES.Uniform P
  realizes : ∀ {S T : Space} [LocallyOfFiniteType S.hom] [Smooth T.hom] [CompactSpace T.left] (A : Node S)
    (u : T ⟶ S) (h : Computes A u) (hg : Local.Stable (A.change u).space) (k : ℕ) (d : ℤ),
      Nonempty (Regular.Comparison A u h hg k d (PerversePeriods.canonical (Regular.P A u hg k) d).L) ∧
      ∀ D E : Regular.represented A u hg k d,(∃! e : D.M ≅ E.M, Regular.Corresponds h D E e) ∧
        ∀ e, Regular.Corresponds h D E e ↔ D.Matches E e
  coefficients : ∀ {S T : Space} [LocallyOfFiniteType S.hom] [Smooth T.hom] [CompactSpace T.left]
    {A : Node S} {u : T ⟶ S} (h : Computes A u) {hg : Local.Stable (A.change u).space} {k : ℕ} {d : ℤ}
    (D : Regular.represented A u hg k d) (x : Point T),
      (Function.Injective (Regular.toDR D x) ∧ Set.range (Regular.toDR D x) = MixedComparison.rational D.image x) ∧
      (∀ (c : ℂ) z, Regular.scale D x h (c ⊗ₜ z) = c • Regular.toDR D x z) ∧
      Set.range (Regular.integral D x) = MixedComparison.integral D.image x ∧
      ∀ z, Regular.integral D x z = 0 ↔ z ∈ Submodule.torsion ℤ (Regular.integers (A := A) (u := u) (k := k) x)
  evaluation : ∀ {S T : Space} [LocallyOfFiniteType S.hom] [Smooth T.hom] [CompactSpace T.left]
    {A : Node S} {u : T ⟶ S} {hg : Local.Stable (A.change u).space} {k : ℕ} {d : ℤ}
    (D : Regular.represented A u hg k d) (x : Point T) v (c : betti A.p A.i (along u x) k),
      Regular.toDR D x v (Regular.dual D x c) = Scalar.includeQ _ _ (spec (pos A k) _ v) c
  transport : ∀ {S T : Space} [LocallyOfFiniteType S.hom] [Smooth T.hom] [CompactSpace T.left]
    {A : Node S} {u : T ⟶ S} {hg : Local.Stable (A.change u).space} {k : ℕ} {d : ℤ}
    (D : Regular.represented A u hg k d) {x y : Point T} (γ : Path x y) b c,
    Schemes.Travels A.p A.i k (γ.map (continuous_along u)) b c ↔
      Regular.dual D y c = parallel D.L.connection (.mk γ) (Regular.dual D x b)
  periods : ∀ {S T : Space} [LocallyOfFiniteType S.hom] [Smooth T.hom] [CompactSpace T.left]
    {A : Node S} {u : T ⟶ S} {hg : Local.Stable (A.change u).space} {k : ℕ} {d : ℤ}
    (D : Regular.represented A u hg k d) {n v : ℕ} (U : Locus.Domain T n) (a : Locus.Reading D.M n v)
    (f : RealSpace n → Hodge.Vec v), Locus.Charted U a → Regular.Branch D U a f →
      Def PerversePeriods.constructed (Cycles.mapGraph (Locus.domain U) (Grid.split ∘ f))
  failure : ¬Nonempty (originalQ Example.position.toNode (Example.param 0) ≅ (image Example.B.toNode).obj) ∧
    ¬Nonempty (originalC Example.position.toNode (Example.param 0) ≅ (imageC Example.B.toNode).obj)

theorem verified : Claims where
  universal := Ultra.proper
  proper := proper_both
  openBase := open_both
  analytic A u _ _ h := both A u (analytic_computes A u h)
  full A u := ⟨derived_iff A u,derivedC_iff A u,fun h => ⟨⟨baseQ A u h⟩,⟨baseC A u h⟩⟩⟩
  criterion := stable_iff
  generic := generic_both
  stalks A _ x := ⟨scheme_good A x,finite A x (scheme_good A x)⟩
  higherImages A u k := ⟨cohomology A u k,cohomologyC A u k⟩
  restriction := specialization
  strata P _ := strata P
  arrows := OriginalLES.compatible
  common P _ := OriginalLES.common P
  dense P := OriginalLES.uniform P
  realizes A u h hg k d := ⟨⟨Regular.canonical A u h hg k d⟩,fun D E => ⟨Regular.unique h D E,Regular.agreement h D E⟩⟩
  coefficients h _ _ _ D x := ⟨Regular.rational D x h,Regular.scaled D x h,Regular.integral_range D x,Regular.integral_kernel D x⟩
  evaluation := Regular.evaluates
  transport := Regular.paths
  periods := Regular.graphs
  failure := ⟨Example.not_full,Example.not_fullC⟩

end SharpPeriods.RelativeBetti.BaseChange
