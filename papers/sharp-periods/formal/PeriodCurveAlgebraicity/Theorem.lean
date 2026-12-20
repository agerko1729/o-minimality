module

public import PeriodCurveAlgebraicity.Primes

@[expose] public section

/-!
# Algebraic dimension bound for a tame singular one-simplex
-/

noncomputable section

namespace SharpPeriods.CurveAlgebraicity

open Set Function Filter
open SharpLN.LN AlgebraicBundleSheet Cycles Cycles.Chains Volumes Boxes Charts
open scoped BigOperators Classical Topology
set_option autoImplicit false
open scoped AffineRings

def Claims : Prop := ∀{A:Type} [CommRing A] [Algebra ℂ A] (E:Emb A) (σ:Simp (Pt A) 1),
  σ∈tame (frame E).map 1 → ∀(I:Ideal A) [I.IsPrime],RingHom.ker (functions σ)≤I → Algebra.trdeg ℂ (A ⧸ I)≤1

theorem verified : Claims := fun E _ h I _ => path E h I


end SharpPeriods.CurveAlgebraicity
