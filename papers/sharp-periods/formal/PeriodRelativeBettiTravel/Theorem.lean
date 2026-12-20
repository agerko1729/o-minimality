module

public import PeriodRelativeBettiTravel.Layout
public import PeriodRelativeBettiTravel.Cartesian

@[expose] public section

/-!
# A smooth affine diagram computes transport on finitely many algebraic strata
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Hyperdescent.Pair

open scoped BigOperators

open CategoryTheory Set Schemes RelativeBetti AlgebraicGeometry
open scoped Schemes AffineRings

namespace Travel

variable {S X Y : Space} [LocallyOfFiniteType S.hom] [CompactSpace S.left]
  [LocallyOfFiniteType X.hom] [CompactSpace X.left]
  (p : X ⟶ S) (i : Y ⟶ X) [IsClosedImmersion i.left] {N : ℕ} (C : Hypercover.Pair i N N)

def Works (U : Set S.left) : Prop :=
  ∀ (W : Type) [TopologicalSpace W] (a : W → Point S) (ha : Continuous a)
    (L : Diagram.Bundle (shape N) W) (F : Frame C p a L)
    (k : ℕ) (hk : k+2 ≤ N) (x y : W) (γ : Path x y),
    (∀ t, origin (a (γ t)) ∈ U) → ∀ (v : (L.fiber x).H k) (w : (L.fiber y).H k),
      L.Travels γ k v w ↔ Schemes.Travels p i k (γ.map ha) (F.classes x hk v) (F.classes y hk w)

theorem works {U : Set S.left} (hU : Supports C p U) : Works p i C U :=
  fun _ _ _ ha _ F _ hk _ _ γ hγ v w => F.travels ha hk γ v w hU hγ

theorem all : ∃ P : Geometric.Partition S univ, ∀ T ∈ P.pieces, Supports C p T.support ∧ Works p i C T.support := by
  obtain ⟨P,hP⟩ := stratify C p
  exact ⟨P,fun T hT => ⟨hP T hT,works p i C (hP T hT)⟩⟩

def Claims : Prop :=
  ∀ {S X Y : Space} [LocallyOfFiniteType S.hom] [CompactSpace S.left]
    [LocallyOfFiniteType X.hom] [CompactSpace X.left]
    (p : X ⟶ S) (i : Y ⟶ X) [IsClosedImmersion i.left] (N : ℕ),
    ∃ (C : Hypercover.Pair i N N) (P : Geometric.Partition S univ),
      (∀ T ∈ P.pieces, Supports C p T.support ∧ Works p i C T.support) ∧
      ∀ (k : ℕ) (hk : k+2 ≤ N) (s : Point S) (v : ((bundle C p).fiber s).H k),
        (canonical C p).linear s hk (((bundle C p).fiber s).identify k v) = (canonical C p).classes s hk v

theorem verified : Claims := by
  intro S X Y _ _ _ _ p i _ N
  obtain ⟨C⟩ := Hypercover.closed i N
  obtain ⟨P,hP⟩ := all p i C
  exact ⟨C,P,hP,fun _ hk s v => (canonical C p).linear_apply s hk v⟩

end Travel

end SharpPeriods.Hyperdescent.Pair
