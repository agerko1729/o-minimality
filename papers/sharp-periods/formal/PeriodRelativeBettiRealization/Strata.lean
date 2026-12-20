module

public import PeriodRelativeBettiRealization.Derived

@[expose] public section

/-!
# Canonical left differential modules for every degree on common pure-dimensional strata
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.PerversePeriods

open scoped BigOperators

open CategoryTheory AlgebraicGeometry GeometricPeriods AlgebraicBundle
open scoped Schemes AlgebraicGeometry
attribute [local instance] HasDerivedCategory.standard



open Set
open scoped Classical RelativeBetti.Geometric

variable {S X Y : Schemes.Space}

/-- The underlying regular Riemann–Hilbert realization exists.
Its unique comparison with any other realization preserves
every evaluation on the given relative cycles. -/
def Unique [Smooth S.hom] (P : Pair S) (d : ℤ) :=
  ∃ E : Realization P d, E.image = GeometricGlobal.image P d ∧
    ∀ D : Realization P d, (∃! e : D.M ≅ E.M, D.Corresponds E e) ∧
      ∀ e : D.M ≅ E.M, D.Corresponds E e ↔ D.Matches E e

theorem unique [Smooth S.hom] (P : Pair S) (d : ℤ) : Unique P d :=
  ⟨canonical P d,canonical_image P d,fun D => ⟨D.compare _,fun e => Realization.corresponds_iff e⟩⟩

section

variable (p : X ⟶ S) (i : Y ⟶ X)
  [Smooth S.hom] [LocallyOfFiniteType X.hom] [CompactSpace X.left] [IsClosedImmersion i.left]

def pair (h : RelativeBetti.Local.Stable (RelativeBetti.family p i)) (k : ℕ) : Pair S :=
  ⟨X,Y,p,i,k,h⟩

def Gives (n d : ℕ) : Prop :=
  RelativeBetti.Perverse.Identifies p i n d ∧
    ∃ h : RelativeBetti.Local.Stable (RelativeBetti.family p i), ∀ k, Unique (pair p i h k) d

theorem gives {n d : ℕ} (h : RelativeBetti.Perverse.Identifies p i n d) : Gives p i n d :=
  ⟨h,h.1.1.1.stable,fun _ => unique _ _⟩

end

variable [LocallyOfFiniteType S.hom] [CompactSpace S.left]
  {I : Type*} [Finite I] (V W : I → Schemes.Space) (p : ∀ j, V j ⟶ S) (i : ∀ j, W j ⟶ V j)
  [∀ j, LocallyOfFiniteType (V j).hom] [∀ j, CompactSpace (V j).left]
  [∀ j, IsClosedImmersion (i j).left]

def Conclusion := ∃ (n : ℕ) (C : ∀ j, Hypercover.Pair (i j) (n+2) (n+2))
    (P : RelativeBetti.Geometric.Partition S univ),
  (∀ j, RelativeBetti.Perverse.BoundedBy (p j) (i j) n) ∧
    ∀ T ∈ P.pieces, ∃ d, SmoothOfRelativeDimension d T.space.hom ∧ ∀ j,
      Hyperdescent.Pair.Travel.Works (p j) (i j) (C j) T.support ∧
      Gives (Schemes.pr₂ (p j) T.enter) (Schemes.pullMap (p j) T.enter (i j)) n d ∧
      ∀ (A : Schemes.Space) [Smooth A.hom] [CompactSpace A.left] (u : A ⟶ S),
        range u.left ⊆ T.support → ∀ m, Gives (Schemes.pr₂ (p j) u) (Schemes.pullMap (p j) u (i j)) n m

/-- This is a single partition of the original base, independent
of the family index and the cohomological degree. It works for
the restricted pairs and their further smooth base changes. -/
theorem simultaneous : Conclusion V W p i := by
  obtain ⟨n,hn⟩ := RelativeBetti.Degrees.finite_bound
    (fun j k => ∀ x, Subsingleton (Schemes.betti (p j) (i j) x k)) (fun j => by
      obtain ⟨a,ha⟩ := bounded (p j) (i j)
      exact ⟨a,fun k h x => ha x k h⟩)
  have hb (j) : RelativeBetti.Perverse.BoundedBy (p j) (i j) n := fun x k hk => hn j k hk x
  let C := fun j => (Hypercover.closed (i j) (n+2)).some
  let _ := Fintype.ofFinite I
  obtain ⟨P,hP⟩ := RelativeBetti.Perverse.partition ⊤ (RelativeBetti.Geometric.Selectable.many
    Finset.univ (fun j _ => Hyperdescent.Pair.selectable (C j) (p j)))
  refine ⟨n,C,P,hb,fun T hT => ?_⟩
  obtain ⟨⟨d,hd⟩,h⟩ := hP T hT
  refine ⟨d,hd,fun j => ?_⟩
  have hj := h j (Finset.mem_univ j)
  refine ⟨Hyperdescent.Pair.Travel.works _ _ _ hj,
    gives _ _ (RelativeBetti.Perverse.change _ _ (hb j) T.enter hj.base Subset.rfl d),?_⟩
  exact fun _ _ _ u hu m => gives _ _ (RelativeBetti.Perverse.change _ _ (hb j) u hj.base hu m)

end SharpPeriods.PerversePeriods
