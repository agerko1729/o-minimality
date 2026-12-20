module

public import PeriodRelativeBettiDegrees.Uniform

@[expose] public section

/-!
# Uniform cohomological amplitude for all degrees of the derived image on each piece
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Degrees

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits Set AlgebraicGeometry Schemes
open scoped Schemes

theorem complex (P : TopPair.{0}) (k : ℕ) (h : Subsingleton (HZ P k)) : Subsingleton (H P k) := by
  let _ := h
  have he : (LinearMap.id : H P k →ₗ[ℂ] H P k) = 0 := RelativeBetti.ext P k _ fun x => by
    rw [Subsingleton.elim x 0,map_zero,map_zero,map_zero]
  exact ⟨fun x y => (LinearMap.congr_fun he x).trans (LinearMap.congr_fun he y).symm⟩

variable {S X Y : Space} [LocallyOfFiniteType S.hom] [CompactSpace S.left]
  [LocallyOfFiniteType X.hom] [CompactSpace X.left]
  (p : X ⟶ S) (i : Y ⟶ X) [IsClosedImmersion i.left]

theorem bound : ∃ n : ℕ, ∀ s k, n ≤ k → Subsingleton (betti p i s k) := by
  obtain ⟨n,hn⟩ := fibers p i
  exact ⟨n,fun s k hk => complex _ _ (hn s k hk)⟩

omit [CompactSpace S.left] in
theorem sheaf (h : Local.Stable (family p i)) (k : ℕ) (hk : ∀ s, Subsingleton (betti p i s k)) :
    IsZero (Image.cohomology p i k) := by
  let F := family p i
  have hV (s : Point S) : Subsingleton (F.V k s) := by
    let _ : Subsingleton (H (F.pair s) k) := hk s
    exact inferInstanceAs (Subsingleton (Module.Dual ℂ (H (F.pair s) k)))
  apply IsZero.of_iso _ (Local.localSystem p i k h)
  rw [IsZero.iff_id_eq_zero]
  refine CategoryTheory.Sheaf.hom_ext (NatTrans.ext (funext fun U => ModuleCat.hom_ext (LinearMap.ext fun x => ?_)))
  apply Subtype.ext
  exact funext fun s => @Subsingleton.elim _ (hV s) _ _

open scoped Geometric

omit [CompactSpace S.left] in
theorem restricted {T : Space} [LocallyOfFiniteType T.hom] [CompactSpace T.left] (u : T ⟶ S)
    {U : Set S.left} (hU : Geometric.Supports p i U) (hu : range u.left ⊆ U)
    {k : ℕ} (hk : ∀ s, Subsingleton (betti p i s k)) :
    IsZero (Image.cohomology (pr₂ p u) (pullMap p u i) k) := by
  apply sheaf _ _ (Local.stable _ _ (Geometric.Supports.restricted p i u hU hu))
  intro y
  let _ := hk (along u y)
  exact (rebase p i k u y).injective.subsingleton

end SharpPeriods.RelativeBetti.Degrees
