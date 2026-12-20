module

public import PeriodRelativeBettiDegrees.Components
public import PeriodRelativeBettiLocal
public import PeriodGeometricStrata.Points

@[expose] public section

/-!
# A single vanishing bound for all fibers of every algebraic pair
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Degrees

open scoped BigOperators

open CategoryTheory Set AlgebraicGeometry Schemes
open scoped Schemes

variable {S X Y : Space} [LocallyOfFiniteType S.hom] (p : X ⟶ S) (i : Y ⟶ X)

abbrev Zfiber (s : Point S) (k : ℕ) := HZ (actual p i s) k

theorem path {U : Set S.left} (h : Geometric.Supports p i U) {x y : Point S}
    (γ : Path x y) (hg : ∀ j, origin (γ j) ∈ U) (k : ℕ) : Nonempty (Zfiber p i x k ≃ₗ[ℤ] Zfiber p i y k) := by
  let _ := Local.interval
  let t := (h unitInterval ⟨γ,γ.continuous⟩ hg).some
  have e (j : unitInterval) {w : Point S} (hj : γ j = w) :
      Nonempty (Zfiber p i w k ≃ₗ[ℤ] HZ ((points p i).pull γ) k) := by
    subst w
    let f := (points p i).includeAt γ j rfl
    let _ : IsIso ((integral k).map f) := Descent.preserved (along p) γ j (range (along i)) t k
    exact ⟨(((integral k).mapIso (pointIso p i (γ j))).trans (asIso ((integral k).map f))).toLinearEquiv⟩
  exact ⟨(e 0 γ.source).some.trans (e 1 γ.target).some.symm⟩

variable [LocallyOfFiniteType X.hom] [CompactSpace X.left] [IsClosedImmersion i.left]

theorem piece (T : Geometric.Piece S) (hT : Geometric.Supports p i T.support) :
    ∃ n : ℕ, ∀ s : Point T.space, ∀ k ≥ n, Subsingleton (Zfiber p i (along T.enter s) k) := by
  let _ := components _ (IntegralChains.finite_scheme T.space 0)
  refine uniform (Point T.space) _ (fun s => point p i (along T.enter s)) ?_
  intro x y γ k h
  let _ := h
  exact (path p i hT (γ.map (continuous_along T.enter)) (fun j => ⟨origin (γ j),rfl⟩) k).some.surjective.subsingleton

theorem fibers [CompactSpace S.left] : ∃ n : ℕ, ∀ s k, n ≤ k → Subsingleton (Zfiber p i s k) := by
  obtain ⟨D,hD⟩ := Geometric.stratify p i
  let P := fun (T : D.pieces) k => ∀ s : Point T.val.space, Subsingleton (Zfiber p i (along T.val.enter s) k)
  obtain ⟨n,hn⟩ := finite_bound P (fun T => by
    obtain ⟨m,hm⟩ := piece p i T.val (hD _ T.2)
    exact ⟨m,fun k hk t => hm t k hk⟩)
  refine ⟨n,fun s k hk => ?_⟩
  obtain ⟨T,⟨z,rfl⟩,_⟩ := GeometricStrata.partitions D s
  exact hn T k hk z

end SharpPeriods.RelativeBetti.Degrees
