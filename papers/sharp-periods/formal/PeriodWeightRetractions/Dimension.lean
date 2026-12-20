module

public import PeriodWeightRetractions.Projection
public import PeriodBoundarySpaces

@[expose] public section

/-!
# A constant filtered projection prevents all rank jumps at the center
-/

noncomputable section

namespace SharpPeriods.WeightRetractions

open Function Filter Set DeligneGeometry
open scoped Classical Topology
set_option autoImplicit false
variable {V U : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]

open Module (finrank)
open BoundarySpaces (Realizes Sub Family StableDimension)
open CurveTest.DiscGerm (K)
open BoundaryLattice (place)
open scoped CurveTest CurveTest.DiscGerm
variable [FiniteDimensional ℂ V] {f : Module.End ℂ V} {A : Submodule ℂ V} (t : Retracts f A)
include t
theorem bound (B : Submodule ℂ V) :
    finrank ℂ ↥(B⊓A)+finrank ℂ ↥(B⊓f.ker)≤finrank ℂ B := by
  have h : (B⊓A)⊓(B⊓f.ker)=⊥ := by
    apply le_bot_iff.mp
    exact fun x hx => (t.fixes _ hx.1.2).symm.trans hx.2.2
  rw [←Submodule.finrank_sup_add_finrank_inf_eq,h,finrank_bot,add_zero]
  exact Submodule.finrank_mono (sup_le inf_le_left inf_le_left)

theorem split (B : Submodule ℂ V) (v : MapsTo f B B) :
    finrank ℂ ↥(B⊓A)+finrank ℂ ↥(B⊓f.ker)=finrank ℂ B := by
  refine le_antisymm (bound t B) ?_
  have h : B≤(B⊓A)⊔(B⊓f.ker) := by
    intro x hx
    apply Submodule.mem_sup.mpr
    refine ⟨f x,⟨v hx,t.hits x⟩,x-f x,⟨B.sub_mem hx (v hx),?_⟩,by abel⟩
    change f (x-f x)=0
    rw [map_sub,t.fixes _ (t.hits x),sub_self]
  rw [←Submodule.finrank_sup_add_finrank_inf_eq]
  exact (Submodule.finrank_mono h).trans (Nat.le_add_right _ _)

omit t
variable {r : ℕ} {L : Sub K r} {F : Family r} (s : Realizes L F)
include s
theorem increase (C : Sub ℂ r) :
    ∀ᶠz in 𝓝[≠] (0:ℂ),finrank ℂ ↥(F z⊓C)≤finrank ℂ ↥(place.limit L⊓C) := by
  filter_upwards [(s.inf (Realizes.constant C)).rank] with z u
  rw [u,←place.rank]
  have t : place.limit (L⊓BoundarySpaces.constantSpace C) ≤ place.limit L⊓place.limit (BoundarySpaces.constantSpace C) :=
    le_inf (Submodule.map_mono (Submodule.comap_mono inf_le_left)) (Submodule.map_mono (Submodule.comap_mono inf_le_right))
  rw [BoundarySpaces.constant_limit] at t
  exact Submodule.finrank_mono t

theorem constant_rank {C : Sub ℂ r} {D : Module.End ℂ (Hodge.Vec r)} (h : Retracts D C)
    (v : ∀ᶠz in 𝓝[≠] (0:ℂ),MapsTo D (F z) (F z)) : StableDimension F (fun _ => C) (place.limit L) C := by
  filter_upwards [s.rank,increase s C,increase s D.ker,v] with z e a b c
  have d := bound h (place.limit L)
  have k := split h (F z) c
  rw [place.rank,←e,←k] at d
  exact le_antisymm a (Nat.le_of_add_le_add_right ((Nat.add_le_add_left b _).trans d))


end SharpPeriods.WeightRetractions
