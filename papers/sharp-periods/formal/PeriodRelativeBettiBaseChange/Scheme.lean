module

public import PeriodRelativeBettiBaseChange.Close
public import PeriodRelativeBettiBaseChange.Topological
public import PeriodRelativeBettiBaseChange.Proper

@[expose] public section

/-!
# Proper base change for rational relative cohomology on arbitrary complex scheme bases
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.BaseChange

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite LongExact
open Schemes Set Topology
open scoped Schemes
attribute [local instance] HasDerivedCategory.standard

variable {S T : Space} [LocallyOfFiniteType S.hom] [LocallyOfFiniteType T.hom] [CompactSpace T.left]
  (A : Position S) (u : T ⟶ S)

theorem analytic [T2Space (Point A.X)] [T2Space (Point T)] (hp : IsProperMap (along A.p)) :
    IsIso (higher A u) := by
  have : T2Space (Point (target A u).X) := pull_t2 A.p u
  exact good A u (fun _ => closed A _ hp.isClosedMap) (fun _ => closed _ _ (proper_pull A.p u hp).isClosedMap)

theorem scheme_good [IsProper A.p.left] (x : Point S) : Good A x := by
  let C := Chart.above (Schemes.origin x)
  let _ : LocallyOfFiniteType (affine C.ring).hom := by rw [← C.enter.w];infer_instance
  let B := target A C.enter
  have : IsProper B.p.left := inferInstanceAs (IsProper (pullback.snd A.p.left C.enter.left))
  have : T2Space (Point (affine C.ring)) := affine_t2 _
  have : T2Space (Point B.X) := separated B.p
  have hx : x ∈ range C.map := by rw [Chart.image];exact Chart.above_mem _
  obtain ⟨v,hv⟩ := hx
  rw [← hv]
  exact (open_good_iff A C.enter (along_embedding C.enter) (specMap v)).mpr
    (closed B _ (Ultra.proper B.p).isClosedMap)

theorem scheme_change [IsProper A.p.left] (x : Point T) : IsIso (change A u x) := by
  have : IsProper (target A u).p.left := inferInstanceAs (IsProper (pullback.snd A.p.left u.left))
  exact change_iso A u x (scheme_good A _) (scheme_good _ _)

theorem scheme [IsProper A.p.left] : IsIso (higher A u) := higher_iso A u (scheme_change A u)

omit [LocallyOfFiniteType S.hom] in
theorem universal [IsProper A.p.left] (x : Point T) : Good (target A u) x := by
  have : IsProper (target A u).p.left := inferInstanceAs (IsProper (pullback.snd A.p.left u.left))
  exact scheme_good _ _

end SharpPeriods.RelativeBetti.BaseChange
