module

public import PeriodRelativeBettiLocal.Invariant
public import PeriodRelativeBettiLocal.Realization

@[expose] public section

/-!
# Algebraic stratification of integral and derived relative Betti systems
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Local

open scoped BigOperators

open Set CategoryTheory AlgebraicGeometry
open scoped Schemes Topology Geometric AlgebraicGeometry

attribute [local instance] HasDerivedCategory.standard

variable {S X Y : Schemes.Space} [LocallyOfFiniteType S.hom] [CompactSpace S.left]
  [LocallyOfFiniteType X.hom] [CompactSpace X.left]
  (p : X ⟶ S) (f : Y ⟶ X) [IsClosedImmersion f.left]

theorem stratify_pull : ∃ D : Geometric.Partition S univ, ∀ T ∈ D.pieces, ∀ (Z : Schemes.Space)
    [LocallyOfFiniteType Z.hom] (u : Z ⟶ S), range u.left ⊆ T.support →
      Invariant (family (Schemes.pr₂ p u) (Schemes.pullMap p u f)) := by
  obtain ⟨D,hD⟩ := Geometric.stratify_pull p f
  exact ⟨D,fun T hT _ _ u hu => invariant _ _ (hD T hT _ u hu)⟩

theorem stratify : ∃ D : Geometric.Partition S univ, ∀ T ∈ D.pieces,
    Stable (family (Schemes.pr₂ p T.enter) (Schemes.pullMap p T.enter f)) := by
  obtain ⟨D,hD⟩ := stratify_pull p f
  exact ⟨D,fun T hT => (hD T hT _ T.enter Subset.rfl).stable⟩

/-- The cohomology of the actual derived direct image of a pair
has the indicated finite-dimensional fiber local system and integral
lattice. The rule and its lattice use the scheme-theoretic fibers. -/
def Conclusion {S X Y : Schemes.Space} [LocallyOfFiniteType S.hom] (p : X ⟶ S) (f : Y ⟶ X) :=
  Invariant (family p f) ∧ ∀ k,
    Nonempty (Image.cohomology p f k ≅ ((family p f).rule k).sheaf) ∧ ((family p f).rule k).System ∧
    ∃ L : Hodge.LatticeSystem ((family p f).rule k).atPoint,
      ∀ x, L.carrier x = range (includeClass ((family p f).pair x) k)

omit [CompactSpace S.left] in
theorem conclusion (h : Invariant (family p f)) : Conclusion p f :=
  ⟨h,fun k => ⟨⟨localSystem p f k h.stable⟩,system _ _ h.stable (contracts_scheme S).joins,
    integralSystem p f k h.stable,fun _ => (image_lattice _ _).symm⟩⟩

/-- The partition works for all degrees, for simultaneous finite
families, and for every finite-type scheme mapping into a single
stratum. The direct image here is taken after base change. -/
theorem simultaneous {ι : Type*} (s : Finset ι)
    (V W : ι → Schemes.Space) (g : ∀ i, V i ⟶ S) (a : ∀ i, W i ⟶ V i)
    [∀ i, LocallyOfFiniteType (V i).hom] [∀ i, CompactSpace (V i).left]
    [∀ i, IsClosedImmersion (a i).left] :
    ∃ D : Geometric.Partition S univ, ∀ T ∈ D.pieces, ∀ (Z : Schemes.Space)
      [LocallyOfFiniteType Z.hom] [CompactSpace Z.left] (u : Z ⟶ S), range u.left ⊆ T.support →
        ∀ i ∈ s, Conclusion (Schemes.pr₂ (g i) u) (Schemes.pullMap (g i) u (a i)) := by
  obtain ⟨D,hD⟩ := Geometric.stratify_many s V W g a
  exact ⟨D,fun T hT _ _ _ u hu i hi =>
    conclusion _ _ (invariant _ _ (Geometric.Supports.restricted _ _ u (hD T hT i hi) hu))⟩

end SharpPeriods.RelativeBetti.Local
