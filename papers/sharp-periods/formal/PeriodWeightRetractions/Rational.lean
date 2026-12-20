module

public import PeriodSaitoExact

@[expose] public section

/-!
# Countability of rational projectors on a full Betti lattice
-/

noncomputable section

namespace SharpPeriods.WeightRetractions

open Function Filter Set DeligneGeometry
open scoped Classical Topology
set_option autoImplicit false
variable {V U : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]

open DeligneEquations (coord atom integer coordinates on_frac expand RatValue lattice)
open RationalHodge (fractions)
open SaitoExact (RationalMap)
variable {n : ℕ} {L : Set V}
theorem member (D : Hodge.Vec n ≃ₗ[ℂ] V) (x : V) :
    x∈fractions (lattice D) ↔ ∀i,RatValue (coord D i x) := by
  refine ⟨fun t i => on_frac (coordinates D i) t,fun h => ?_⟩
  obtain ⟨g,eg⟩ := DeligneEquations.normalized
  have a : DeligneEquations.project D g x=x := by
    apply D.symm.injective
    rw [DeligneEquations.project,D.symm_apply_apply]
    exact funext fun i => DeligneEquations.fixes eg (h i)
  rw [←a]
  exact DeligneEquations.integral_project D g x

theorem sub (s : Hodge.Full L) {x y : V} (u : x∈fractions L) (v : y∈fractions L) : x-y∈fractions L := by
  obtain ⟨n,D,rfl⟩ := s
  refine (member D _).mpr fun i => ?_
  obtain ⟨a,h⟩ := (member D x).mp u i
  obtain ⟨b,k⟩ := (member D y).mp v i
  exact ⟨a-b,by rw [Rat.cast_sub,h,k,map_sub]⟩

theorem count (s : Hodge.Full L) : (fractions L).Countable := by
  obtain ⟨n,D,rfl⟩ := s
  apply (countable_range (fun z : Fin n → ℚ => D (fun i => (z i:ℂ)))).mono
  intro x h
  choose y j using (member D x).mp h
  exact ⟨y,(congrArg D (funext j)).trans (D.apply_symm_apply _)⟩

theorem operators (s : Hodge.Full L) : {f : Module.End ℂ V | RationalMap f L L}.Countable := by
  have := (count s).to_subtype
  obtain ⟨n,D,h⟩ := s
  let A := {f : Module.End ℂ V | RationalMap f L L}
  let C : A → Fin n → fractions L := fun f i => ⟨f.val (atom D i),f.prop (h.symm ▸ integer D i)⟩
  have v : Injective C := by
    intro f g e
    apply Subtype.ext
    have t (i) : f.val (atom D i)=g.val (atom D i) := congrArg Subtype.val (congrFun e i)
    ext x
    obtain ⟨z,rfl⟩ := D.surjective x
    rw [←expand]
    simp only [map_sum,map_smul,t]
  exact v.countable


end SharpPeriods.WeightRetractions
