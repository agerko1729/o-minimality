module

public import PeriodBoundaryCanonical.Theorem

@[expose] public section

/-!
# A canonical rational mixed structure from component normalizations
-/

namespace SharpPeriods.BoundaryCanonical

open Set Function Filter Topology CategoryTheory RelativeBetti

set_option autoImplicit false

noncomputable section

open scoped Classical Schemes AffineRings
open DeligneRationalCurves (Points move Valid)
open DeligneLineBetti (atPoint distinct)
open Schemes (specMap affine along)
open Cycles.Transport (pair ofMap)
open DeligneNormalizedLine (homeomorph)
open DeligneKummer (Poles Marks)
variable {R S:Type}[CommRing R][Algebra ℂ R][CommRing S][Algebra ℂ S]
  {V D L:Set (Points R)}{U:Set (Points S)}

open BoundaryDisjoint (Pieces)
variable {ι X:Type}[TopologicalSpace ι][DiscreteTopology ι][Fintype ι][TopologicalSpace X]
  [T1Space X](C:ι→Probe R)

structure Claims:Prop where
  normalized:∀(R:Type)[CommRing R][Algebra ℂ R][Algebra.FiniteType ℂ R]
    (ι X:Type)[TopologicalSpace ι][DiscreteTopology ι][Fintype ι][TopologicalSpace X][T1Space X]
    (C:ι→Probe R)(V D:Set (Points R))(q:Cover C D X)(h:V⊆D),
    Ready V ∧ ∀b,intrinsic V b=⨆i,((C i).sub b).map (q.project h i)
  polarized:∀(R:Type)[CommRing R][Algebra ℂ R](V:Set (Points R))(r:Ready V),
    DeligneTate.graded r.mixed ∧ ∀k:ℕ,Nonempty (PureDegeneration.Polarized
      (r.mixed.gr_full (2*(k:ℤ))) (2*k) (r.mixed.grF (2*(k:ℤ))))
  maps:∀(R S:Type)[CommRing R][Algebra ℂ R][CommRing S][Algebra ℂ S]
    (V:Set (Points R))(U:Set (Points S))(r:Ready V)(s:Ready U)
    (p:R→ₐ[ℂ]S)(e:Valid p U V),r.mixed.Maps s.mixed (pull 1 (move p e))

theorem verified:Claims:=by
  refine ⟨?_,fun _ _ _ _ r=>⟨r.graded,r.positive⟩,?_⟩
  · intro R _ _ _ ι X _ _ _ _ _ C V D q h
    exact ⟨q.ready h,q.projected h⟩
  intro R S _ _ _ _ V U r s p e
  exact r.maps s p e

end
end SharpPeriods.BoundaryCanonical
