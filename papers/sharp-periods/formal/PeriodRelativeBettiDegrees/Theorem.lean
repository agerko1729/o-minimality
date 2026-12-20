module

public import PeriodRelativeBettiDegrees.Total

@[expose] public section

/-!
# A single finite comparison computes all nonzero degrees
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Degrees

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits Set AlgebraicGeometry Schemes
open scoped Schemes Geometric

structure Claims : Prop where
  simultaneous : ∀ {S X Y : Space} [LocallyOfFiniteType S.hom] [CompactSpace S.left]
    [LocallyOfFiniteType X.hom] [CompactSpace X.left] (p : X ⟶ S) (i : Y ⟶ X) [IsClosedImmersion i.left],
    ∃ (n : ℕ) (C : Hypercover.Pair i (n+2) (n+2)) (D : Geometric.Partition S univ),
      (∀ s k, n ≤ k → Subsingleton (Zfiber p i s k) ∧ Subsingleton (betti p i s k)) ∧
      (∀ T ∈ D.pieces, Hyperdescent.Pair.Supports C p T.support ∧
        Hyperdescent.Pair.Travel.Works p i C T.support ∧
        ∀ (V : Space) [LocallyOfFiniteType V.hom] [CompactSpace V.left] (u : V ⟶ S),
          range u.left ⊆ T.support → ∀ k ≥ n, IsZero (Image.cohomology (pr₂ p u) (pullMap p u i) k)) ∧
      (∀ (k : ℕ) (hk : k ≤ n) (s : Point S) (v : ((Hyperdescent.Pair.bundle C p).fiber s).H k),
        (Hyperdescent.Pair.canonical C p).linear s (Nat.add_le_add_right hk 2)
          (((Hyperdescent.Pair.bundle C p).fiber s).identify k v) =
        (Hyperdescent.Pair.canonical C p).classes s (Nat.add_le_add_right hk 2) v)
  allDiagrams : ∀ {K : Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K] {G : Diagram.Shape}
    (A : AlgebraicBundleDiagram.Rings K G) [∀ j, Algebra.FiniteType ℂ (A.R j)],
      ∃ b : ℕ, ∀ x n, b ≤ n → Subsingleton ((A.bundle.fiber x).H n)

theorem verified : Claims where
  simultaneous := by
    intro S X Y _ _ _ _ p i _
    obtain ⟨n,hn⟩ := fibers p i
    obtain ⟨C⟩ := Hypercover.closed i (n+2)
    obtain ⟨D,hD⟩ := Hyperdescent.Pair.Travel.all p i C
    refine ⟨n,C,D,fun s k hk => ⟨hn s k hk,complex _ _ (hn s k hk)⟩,?_,?_⟩
    · intro T hT
      obtain ⟨h,e⟩ := hD T hT
      exact ⟨h,e,fun _ _ _ u hu k hk => restricted p i u h.base hu (fun s => complex _ _ (hn s k hk))⟩
    exact fun _ hk s v => (Hyperdescent.Pair.canonical C p).linear_apply s (Nat.add_le_add_right hk 2) v
  allDiagrams := by intro K _ _ _ G A _;exact diagram A

end SharpPeriods.RelativeBetti.Degrees
