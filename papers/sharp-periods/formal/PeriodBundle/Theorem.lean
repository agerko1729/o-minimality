module

public import PeriodBundle.Regular

@[expose] public section

/-!
# Definability of transported pairings on flat algebraic strata
-/

namespace SharpPeriods.Bundle

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

open SharpLN SharpLN.LN SharpLN.Filtration Boxes AlgebraicChart Horizontal Volumes
open Stokes.Description
open Converse (Def)

/-- Quantification over ranks, strata, domains and transported
classes. Neither a finite cover nor bounded analytic coefficients
are hypotheses of the logarithmic compactification criterion. -/
structure Claims : Prop where
  compact : ∀ m (Y : Projective m), IsCompact Y.space
  quasi : ∀ j r (B : Flat j r) (P : Projection B) (G : LogGauge P), G.form.RationalExponents → P.pull.Quasi
  charts : ∀ j v (A : Atlas j v), A.Regular → Covered A.base A.stratum.HasCoordinates
  graph : ∀ j v k (A : Atlas j v) (U : Set (RealSpace (k+(j+j)))) (f : RealSpace k → Space v),
    A.Regular → Described (· ∈ U) → (∀ x p, related U x p → p ∈ A.base) →
    A.stratum.Single U f → Def Leaves (Bundle.graph U f)
  sections : ∀ j v k (A : Atlas j v) (U : Set (RealSpace (k+(j+j))))
    (u : RealSpace k → Space j → A.State) (f : RealSpace k → Space v),
    A.Regular → Described (· ∈ U) → (∀ x p, related U x p → p ∈ A.base) →
    A.FlatSection U u → (∀ x p, related U x p → A.value p (u x p) = f x) → Def Leaves (Bundle.graph U f)
  outputs : ∀ j v k d (S : Stratum j v) (U : Set (RealSpace (k+(j+j)))) (E : Set (RealSpace ((k+d)+(v+v))))
    (V : RealSpace k → RealSpace d → Prop), Covered S.base S.HasCoordinates → Described (· ∈ U) →
    (∀ x p, related U x p → p ∈ S.base) → Def Leaves E → S.Period U E V →
    Def Leaves (Continuation.outputs (domain U) V)

theorem verified : Claims where
  compact _ Y := Y.compact
  quasi _ _ _ _ G h := G.frame.quasi (G.rational h)
  charts _ _ _ h := h.covered
  graph _ _ _ _ _ _ h := h.graph
  sections _ _ _ _ _ _ _ h := h.flat_graph
  outputs _ _ _ _ _ _ _ _ hc hu hb he h := h.definable hu hb he hc

end
end SharpPeriods.Bundle
