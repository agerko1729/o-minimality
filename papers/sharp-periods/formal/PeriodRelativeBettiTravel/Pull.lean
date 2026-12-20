module

public import PeriodRelativeBettiTravel.Push
public import PeriodRelativeBettiTravel.Entry

@[expose] public section

/-!
# The total comparison over any contractible metric parameter space in one stratum
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Hyperdescent.Pair

open scoped BigOperators

open CategoryTheory Set Schemes RelativeBetti AlgebraicGeometry
open scoped Schemes

namespace Frame

variable {N : ℕ} {X Y S : Space} {i : Y ⟶ X} {C : Hypercover.Pair i N N} {p : X ⟶ S}
  {W V : Type} {a : W → Point S} {L : Diagram.Bundle (shape N) W}
  (F : Frame C p a L) [MetricSpace V] [ContractibleSpace V] (g : V → W)
  (hg : Continuous (a ∘ g)) {U : Set S.left} (hU : Supports C p U) (hv : ∀ v, origin (a (g v)) ∈ U)
  (b : V) {t : W} (ht : g b = t)

include hg hU hv in
theorem inclusion (k : ℕ) : Function.Bijective ((L.includeAt g (F.joint g) b ht).classes k) := by
  refine preserves _ (L.land_embedding g b ht) ?_ (F.cancel g) k
  intro j
  exact F.node_preserves g j b ht _ (hU.node j V ⟨_,hg⟩ hv).some

variable [LocallyOfFiniteType X.hom] [CompactSpace X.left] [IsClosedImmersion i.left]
  [LocallyOfFiniteType S.hom] [CompactSpace S.left] {k : ℕ}

include hg hU hv in
theorem family (hk : k+2 ≤ N) : Resolves (L.pull g (F.joint g)) (F.overPart g) (F.alongMap g) k := by
  let x : V := Classical.choice (inferInstance : Nonempty V)
  let f := Descent.insertion (along p) (a ∘ g) x (range (along i))
  have he := Local.complex_iso k f (Descent.preserved _ _ x _ (hU.base V ⟨_,hg⟩ hv).some k)
  exact (F.augmented g).push (F.resolves (g x) hk) (L.includeAt g (F.joint g) x rfl) f
    (fun _ _ => rfl) (F.inclusion g hg hU hv x rfl k).2 ((ConcreteCategory.isIso_iff_bijective _).mp he)

end Frame

end SharpPeriods.Hyperdescent.Pair
