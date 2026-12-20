module

public import PeriodBoundarySpan.Spanning

@[expose] public section

/-!
# Sufficient conditions on finite families of Betti maps for graded freeness
-/

namespace SharpPeriods.BoundarySpan

open Set Function Filter Topology Matrix AlgebraicGeometry GeometricPeriods

set_option autoImplicit false

noncomputable section

open scoped Classical AlgebraicGeometry Schemes
open RelativeBetti.Monodromy (forms cycles punctured)
open RelativeBetti.DiscMonodromy (Meromorphic Near)
open MixedComparison (V)
open HodgeWeights (Flag)
open Schemes (Point)
open BoundaryProjection (Map)
variable {S:Schemes.Space}[Smooth S.hom]{P Q:Pair S}

open BoundaryInvariance (Frame)
open BoundarySpaces (Realizes)
open BoundaryLattice (place)
open RelativeBetti.Monodromy (exponent positive)
variable {ι:Type}{A:ι→Pair S}(f:∀i,Map (A i) Q)
  {l:ι→ℕ}{k:ι→ℕ→ℤ}{m:ℕ}{a:ℕ→ℤ}
  (T:∀i,MixedFlags.System (A i) (l i) (k i))(Y:MixedFlags.System Q m a)
  {d:ι→ℤ}{s:ℤ}(D:∀i,PerversePeriods.Realization (A i) (d i))(E:PerversePeriods.Realization Q s)

def Claims:Prop:=∀(S:Schemes.Space)[Smooth S.hom](Q:Pair S)
  (ι:Type)[Fintype ι](A:ι→Pair S)(f:∀i,Map (A i) Q)
  (l:ι→ℕ)(k:ι→ℕ→ℤ)(m:ℕ)(a:ℕ→ℤ)
  (T:∀i,MixedFlags.System (A i) (l i) (k i))(Y:MixedFlags.System Q m a)
  (d:ι→ℤ)(s:ℤ)(D:∀i,PerversePeriods.Realization (A i) (d i))(E:PerversePeriods.Realization Q s),
  Spans f T Y → (∀i,MixedFlags.Accepted (T i) (D i)) → MixedFlags.Accepted Y E →
  ∀c (w:C(punctured c,Point S)),Meromorphic w → (∀i,BoundaryMixed.C1 (T i) (D i) w) → BoundaryMixed.C1 Y E w

theorem verified:Claims:=by
  intro S _ Q ι _ A f l k m a T Y d s D E h g b _ w
  exact disc f T Y D E h g b w

end
end SharpPeriods.BoundarySpan
