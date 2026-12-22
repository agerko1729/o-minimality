module

public import Speissegger.COne.Ordered
public import Speissegger.SphereCycles.Relative

@[expose] public section

/-! # Exact oriented spherical passages within one-sided families -/

noncomputable section
open Set Filter Topology Dulac Hilbert16 DulacOmin Speissegger.Sphere

namespace Speissegger.COne.Spherical

set_option autoImplicit false

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {V : A × Space → Space} {D : Set (A × Space)} {P : Set A}
  {a : A} {γ : ℝ → Space} {M : SphereCycles.Gauge}

theorem local_cuts (hv : Subanalytic.Global (graphOn D V)) (hr : RegularDomain D V)
    (hp : Definable sourceAtoms P) (hM : M.Compatible)
    (hg : DefMap sourceAtoms (Icc 0 1) γ) (hc : ContinuousOn γ (Icc 0 1))
    (hs : MapsTo γ (Icc 0 1) globe)
    (hx : RegularEndpoint (P ×ˢ globe) D V (a,γ 0)) (hy : RegularEndpoint (P ×ˢ globe) D V (a,γ 1)) :
    SphereCycles.LocalWithin P M (D.indicator V) a γ :=
  SphereCycles.local_projected (projections hv hr) hM hp hg hc hs
    hx.continuous hy.continuous hx.regular hy.regular

end Speissegger.COne.Spherical
