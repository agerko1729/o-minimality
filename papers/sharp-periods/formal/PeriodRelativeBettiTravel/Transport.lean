module

public import PeriodRelativeBettiTravel.Pull

@[expose] public section

/-!
# Endpoint transport through a relative hypercover
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Hyperdescent.Pair

open scoped BigOperators

open CategoryTheory Set Schemes RelativeBetti AlgebraicGeometry Cycles.Chains
open scoped Schemes

namespace Frame

variable {N : ℕ} {X Y S : Space} {i : Y ⟶ X} {C : Hypercover.Pair i N N} {p : X ⟶ S}
  {W : Type} [TopologicalSpace W] {a : W → Point S} {L : Diagram.Bundle (shape N) W}
  (F : Frame C p a L) (ha : Continuous a) [LocallyOfFiniteType X.hom] [CompactSpace X.left]
  [IsClosedImmersion i.left] [LocallyOfFiniteType S.hom] [CompactSpace S.left]
  {k : ℕ} (hk : k+2 ≤ N) {x y : W} (γ : Path x y)

theorem endpoint (j : unitInterval) {t : W} (hj : γ j = t) (v : (L.fiber t).H k) :
    (F.augmented γ).value k ((L.includeAt γ (F.joint γ) j hj).classes k v) =
      Cycles.Chains.image (F.overPart γ) k
        ((Cycles.Transport.singular k).map ((points p i).includeAt (γ.map ha) j (congrArg a hj))
          (identify p i (a t) k (F.classes t hk v))) := by
  rw [F.identified]
  exact (F.augmented γ).natural (F.resolves t hk) (L.includeAt γ (F.joint γ) j hj)
    ((points p i).includeAt (γ.map ha) j (congrArg a hj)) (fun _ _ => rfl) v

variable (v : (L.fiber x).H k) (w : (L.fiber y).H k)

theorem forward (h : L.Travels γ k v w) :
    Schemes.Travels p i k (γ.map ha) (F.classes x hk v) (F.classes y hk w) := by
  obtain ⟨_,h⟩ := h
  exact image_injective (F.overPart γ) k ((F.endpoint ha hk γ 0 γ.source v).symm.trans
    ((congrArg ((F.augmented γ).value k) h).trans (F.endpoint ha hk γ 1 γ.target w)))

theorem travels {U : Set S.left} (hU : Supports C p U) (hv : ∀ t, origin (a (γ t)) ∈ U) :
    L.Travels γ k v w ↔ Schemes.Travels p i k (γ.map ha) (F.classes x hk v) (F.classes y hk w) := by
  let _ := Local.interval
  let h := F.family γ (ha.comp γ.continuous) hU hv hk
  have he (j : unitInterval) {t : W} (hj : γ j = t) (z : (L.fiber t).H k) :
      (Cycles.Transport.singular k).map ((points p i).includeAt (γ.map ha) j (congrArg a hj))
        (identify p i (a t) k (F.classes t hk z)) =
        h.classes ((L.includeAt γ (F.joint γ) j hj).classes k z) := by
    rw [F.identified]
    exact Resolves.natural (F.resolves t hk) h (L.includeAt γ (F.joint γ) j hj)
      ((points p i).includeAt (γ.map ha) j (congrArg a hj)) (fun _ _ => rfl) z
  exact ⟨F.forward ha hk γ v w,fun e =>
    ⟨F.joint γ,h.classes.injective ((he 0 γ.source v).symm.trans (e.trans (he 1 γ.target w)))⟩⟩

end Frame

end SharpPeriods.Hyperdescent.Pair
