module

public import PeriodCurveClosures
public import PeriodPurePeriods.Paths
public import PeriodPureGerms.Subdivision

@[expose] public section

/-!
# Replacing a 1-chain without moving its boundary
-/

noncomputable section

namespace SharpPeriods.CurveDetection

open Set Function CategoryTheory AlgebraicGeometry Schemes
open TopologicalSpace (Closeds)
open DeligneClosedSupports (source inclusion support)
open DeligneCurveDimension (Small)
open DeligneDimensionOne (degree)
open scoped Schemes Classical Topology
set_option autoImplicit false
open CurveClosures (Narrow)
open Cycles.Chains

open scoped AffineRings

variable {Y:Type} [TopologicalSpace Y] {m:ℕ}
theorem replacement (F:Triangulating.Frame Y m) (s:Cochains.Describes F univ) (c:Chain Y 1) :
    ∃b∈supports (tame F.map 1),∃t,c=b+boundary Y 1 t := by
  have w := s.captures.same
  obtain ⟨d,h,e⟩ := w.fills 0 (boundary Y 0 c) (fun _ _ => ⟨fun _ => mem_univ _,PurePeriods.tame_point F _⟩)
    c (fun _ _ _ => mem_univ _) rfl
  have z : fullBoundary Y 1 (c-d)=0 := by change boundary Y 0 (c-d)=0;rw [map_sub,e,sub_self]
  obtain ⟨b,r,t,_,a⟩ := w.onto 1 (c-d) (fun _ _ _ => mem_univ _) z
  exact ⟨d+b,(supports _).add_mem (fun _ u => (h u).2) (fun _ u => (r u).2),t,by rw [add_assoc,←a];abel⟩

theorem covered {I:Type} (B:RelativeBetti.Image.Covering I (∅:Set Y)) (P:Submodule ℂ (Chain Y 1))
    (b:(boundary Y 1).range≤P) (s:∀i σ,σ∈within (B.opens i) 1 → atom σ∈P) : P=⊤ := by
  apply top_unique
  intro v _
  obtain ⟨k,a⟩ := (B.small_chain v).exists
  have c : repeated Y 1 k v∈P := apply_supported LinearMap.id (fun σ u => by
    obtain ⟨i,w⟩ := PureGerms.inside (X:=TopCat.of Y) B u
    exact s i σ w) a
  clear a
  induction k with
  | zero => rwa [repeated_zero] at c
  | succ k h =>
    apply h
    let x := repeated Y 1 k v
    have e : x=boundary Y 1 (bridge Y 1 x)+repeated Y 1 (k+1) v := by
      rw [repeated_succ,bridge_boundary,PureGerms.null_bridge (X:=TopCat.of Y),sub_zero,sub_add_cancel]
    change x∈P
    rw [e];exact P.add_mem (b (LinearMap.mem_range_self _ _)) c


end SharpPeriods.CurveDetection
