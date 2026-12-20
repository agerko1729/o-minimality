module

public import PeriodRelativeBettiLocalSystem.Scheme
public import PeriodRelativeBettiLocalSystem.Lattice
public import PeriodRelativeBettiLocal.Stratify

@[expose] public section

/-!
# Intrinsic local systems for all degrees of a rational relative derived image
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.LocalSystem

open scoped BigOperators

open Set CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open scoped Schemes Topology Geometric AlgebraicGeometry
attribute [local instance] HasDerivedCategory.standard

def Conclusion {X Y S : Schemes.Space} [LocallyOfFiniteType S.hom] (p : X ⟶ S) (i : Y ⟶ X) :=
  Local.Conclusion p i ∧ (∀ k, Nonempty (Rational.higher p i k ≅ localSystem (family p i) k) ∧
    ∀ s, Nonempty ((Rational.higher p i k).presheaf.stalk s ≃ₗ[ℚ] cohom ℚ ((family p i).pair s) k) ∧
      FiniteDimensional ℚ ((Rational.higher p i k).presheaf.stalk s)) ∧
    ∀ x, Nonempty (Chart (family p i) x)

theorem conclusion {X Y S : Schemes.Space} [LocallyOfFiniteType S.hom] [LocallyOfFiniteType X.hom]
    [CompactSpace X.left] (p : X ⟶ S) (i : Y ⟶ X) [IsClosedImmersion i.left]
    (h : Local.Invariant (family p i)) : Conclusion p i := by
  refine ⟨Local.conclusion p i h,fun k => ⟨⟨rational p i k h.stable⟩,fun s =>
    ⟨⟨fiber p i k h.stable s⟩,finite_stalk p i k h.stable s⟩⟩,fun x => ?_⟩
  obtain ⟨c,_⟩ := charts (family p i) h.stable (contracts_scheme S) x univ Filter.univ_mem
  exact ⟨c⟩

structure Claims : Prop where
  strata : ∀ (S : Schemes.Space) [LocallyOfFiniteType S.hom] [CompactSpace S.left]
    (n : ℕ) (X Y : Fin n → Schemes.Space) (p : ∀ i, X i ⟶ S) (f : ∀ i, Y i ⟶ X i)
    [∀ i, LocallyOfFiniteType (X i).hom] [∀ i, CompactSpace (X i).left]
    [∀ i, IsClosedImmersion (f i).left],
      ∃ D : Geometric.Partition S univ, ∀ T ∈ D.pieces,
        ∀ (Z : Schemes.Space) [LocallyOfFiniteType Z.hom] [CompactSpace Z.left] (u : Z ⟶ S),
          range u.left ⊆ T.support → ∀ i, Conclusion (Schemes.pr₂ (p i) u) (Schemes.pullMap (p i) u (f i))
  classes : ∀ {S X : Type} [TopologicalSpace S] [TopologicalSpace X] (F : Family S X)
    (k : ℕ) (hB : Local.Stable F) (hS : Contracts S) (U : Opens S) (x : S) (hx : x ∈ U)
    (v : cohom ℚ (F.tube U) k), (value F k hx (((neighborhoodIso F k hB hS).hom.hom.app (op U))
      ((toSheafify (Family.J S) (localCohomology k F)).app (op U) v))).val =
        Scalar.includeQ (F.pair x) k (HomologicalComplex.homologyMap ((cochainFunctor ℚ).map (F.insert hx).op) k v)
  coordinates : ∀ {S X : Type} [TopologicalSpace S] [TopologicalSpace X] (F : Family S X) {x : S}
    (c : Chart F x) (k : ℕ) (ht : (F.rule k).System) (_ : F.IntegralFinite k)
    (W : Opens S) (hw : W ≤ c.W),
    FiniteDimensional ℚ (c.coeff k) ∧
    (∀ (s : sections F k W) (y : W),
      Scalar.includeQ (F.tube c.U) k (trivialize F k (hw.trans c.incl) c.all ht s y) =
        trivializeC F k (hw.trans c.incl) c.all ht s.val y) ∧
    (∀ (s : flat F k W) (y : W), s.val y.val ∈ lattice (F.pair y.val) k ↔
      trivializeC F k (hw.trans c.incl) c.all ht s y ∈ c.integersAt k)

theorem verified : Claims where
  strata _ _ _ _ X Y p f _ _ _ := by
    obtain ⟨D,hD⟩ := Local.simultaneous Finset.univ X Y p f
    exact ⟨D,fun T hT _ _ _ u hu i => conclusion _ _ (hD T hT _ u hu i (Finset.mem_univ _)).1⟩
  classes := @representative
  coordinates := by
    intro S X _ _ F x c k ht hf W hw
    exact ⟨c.finite k hf,trivialize_compatible F k (hw.trans c.incl) c.all ht,c.integer_iff k ht hw⟩

end SharpPeriods.RelativeBetti.LocalSystem
