module

public import PeriodRelativeBettiExact.Strata
public import PeriodRelativeBettiExact.NaturalDR
public import PeriodRelativeBettiExact.Unital
public import PeriodRelativeBettiExact.Parallel
public import PeriodRelativeBettiExact.Flags

@[expose] public section

/-!
# The exact comparison for a pair, its ambient space and its closed subspace
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.LongExact

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry HodgeComparison HodgeBundles CategoryTheory.Pretriangulated
open scoped Schemes AlgebraicGeometry
attribute [local instance] HasDerivedCategory.standard

structure Claims : Prop where
  topological : ∀ (K : Type) [CommRing K] (A : Row), Function.Injective (A.arrow K initial) ∧
    ∀ j, Function.Exact (A.arrow K j) (A.arrow K j.next)
  derived : ∀ {S : Schemes.Space} [LocallyOfFiniteType S.hom] (A : Triple S),
    A.triangle ∈ distTriang (DerivedCategory (ShQ S)) ∧ Mono (A.arrow initial) ∧
    ∀ j, A.model.arrow j = A.arrow j ∧ (A.sequence j).Exact
  natural : ∀ {S : Schemes.Space} [LocallyOfFiniteType S.hom] {A B C : Triple S} (f : A.Hom B) (g : B.Hom C),
    (Triple.Hom.id A).triangle = 𝟙 _ ∧ (f.comp g).triangle = g.triangle ≫ f.triangle ∧
    ∀ j, (DerivedCategory.homologyFunctor (ShQ S) j.k).map (f.derived j.tag) = (f.operation j).higher ∧
      (f.operation j).higher ≫ A.arrow j = B.arrow j ≫ (f.operation j.next).higher
  realized : ∀ {S : Schemes.Space} [Smooth S.hom] {A : Triple S} {h : A.Stable} {d : ℤ}
    (D : A.System h d) j, (∃! u : PerverseMorphisms.arrow (D j) (D j.next),
      PerverseMorphisms.Compares (D j) (D j.next) u (A.operation j).perverse) ∧
    AlgebraicBundleAction.Linear (D j.next).L (D j).L (D.map j) ∧
    (∀ s, Function.Injective (Map.stalk (D.map initial) s) ∧ Function.Exact (Map.stalk (D.map j) s) (Map.stalk (D.map j.next) s)) ∧
    ∀ U : S.left.Opens, IsAffineOpen U → Function.Exact (Map.app (D.map j) U) (Map.app (D.map j.next) U)
  fibers : ∀ {S : Schemes.Space} [Smooth S.hom] {A : Triple S} {h : A.Stable} {d : ℤ}
    (D : A.System h d) j (x : Schemes.Point S),
    (∀ z, Map.fiber (D.map j) x (D.realization j x z) = D.realization j.next x ((A.fiber x).arrow ℂ j z)) ∧
    ∀ (K : Type) [CommRing K] (f : Change K) z,
      Map.fiber (D.map j) x ((D j).image.identify.toDR x ((A.fiber x).evaluate f j z)) =
        (D j.next).image.identify.toDR x ((A.fiber x).evaluate f j.next ((A.fiber x).arrow K j z))
  horizontal : ∀ {S : Schemes.Space} [Smooth S.hom] {A : Triple S} {h : A.Stable} {d : ℤ}
    (D : A.System h d) j {s t : Schemes.Point S} (γ : Path s t),
    (∀ z, A.moveQ h j.next γ ((A.fiber s).arrow ℚ j z) = (A.fiber t).arrow ℚ j (A.moveQ h j γ z)) ∧
    ∀ v, D.carry j.next γ (Map.fiber (D.map j) s v) = Map.fiber (D.map j) t (D.carry j γ v)
  maps : ∀ {S : Schemes.Space} [Smooth S.hom] {A B C : Triple S} {h : A.Stable} {k : B.Stable} {l : C.Stable}
    {d : ℤ} (D : A.System h d) (E : B.System k d) (F : C.System l d) (f : A.Hom B) (g : B.Hom C) j,
    (f.lift D E j).val ≫ D.map j = E.map j ≫ (f.lift D E j.next).val ∧
      ((Triple.Hom.id A).lift D D j).val = 𝟙 _ ∧
      ((f.comp g).lift D F j).val = (g.lift E F j).val ≫ (f.lift D E j).val
  flags : ∀ {S : Schemes.Space} [Smooth S.hom] {A : Triple S} {h : A.Stable} {d : ℤ}
    (D : A.System h d) j {l : ℕ} {w : ℕ → ℤ} (F : PerverseMorphisms.Flags (D j) l w)
    (G : PerverseMorphisms.Flags (D j.next) l w), D.Compatible j F G → MixedStalks.Filtered (D.step j) F G
  strata : ∀ {S : Schemes.Space} [LocallyOfFiniteType S.hom] [CompactSpace S.left]
    {I : Type} [Finite I] (F : I → Triple S), Simultaneous F

theorem verified : Claims where
  topological K _ A := ⟨A.injective K,A.consecutive K⟩
  derived A := ⟨A.distinguished,A.mono,fun j => ⟨A.computes j,A.exact_sheaf j⟩⟩
  natural f g := ⟨Triple.Hom.triangle_id _,f.triangle_comp g,fun j => ⟨f.computes j,f.natural j⟩⟩
  realized D j := ⟨⟨D.step j,D.compares j,D.unique j⟩,D.linear j,
    fun s => ⟨D.injective_stalk s,D.exact_stalks j s⟩,fun _ h => D.exact_affine j h⟩
  fibers D j x := ⟨D.complex j x,fun _ _ f => D.coefficients j x f⟩
  horizontal D j _ _ γ := ⟨Triple.rational_path _ _ j γ,D.horizontal j γ⟩
  maps D E F f g j := ⟨f.natural_lift D E j,Triple.Hom.id_lift D j,f.comp_lift g D E F j⟩
  flags D j _ _ F G h := (D.mixed j F G h).2
  strata F := simultaneous F

end SharpPeriods.RelativeBetti.LongExact
