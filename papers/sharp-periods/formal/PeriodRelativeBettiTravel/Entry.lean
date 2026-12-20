module

public import PeriodRelativeBettiTravel.Family
public import PeriodRelativeBettiTravel.Shift

@[expose] public section

/-!
# Inclusion of the nodes in a family over a contractible parameter space
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Hyperdescent.Pair

open scoped BigOperators

open Topology CategoryTheory Set Schemes RelativeBetti
open scoped Schemes

variable {N : ℕ} {X Y S : Space} {i : Y ⟶ X} (C : Hypercover.Pair i N N) (p : X ⟶ S)

structure Supports (U : Set S.left) : Prop where
  base : Geometric.Supports p i U
  node : ∀ j, Geometric.Supports (Base.parameter C p j) (𝟙 _) U

namespace Frame

variable {C p} {W V : Type} {a : W → Point S} {L : Diagram.Bundle (shape N) W}
  (F : Frame C p a L) [TopologicalSpace V] (g : V → W) (j : (shape N).Node)

def parameterHomeo : L.space g j ≃ₜ Strata.Pull (along (Base.parameter C p j)) (a ∘ g) := by
  let u := Prod.map (id : V → V) (F.chart j)
  have he : IsEmbedding u := IsEmbedding.id.prodMap (F.embedding j)
  let Z := {z : V × Point ((ladder C.map).term j) | along (Base.parameter C p j) z.2 = a (g z.1)}
  have hr : Z ⊆ range u := by
    rintro ⟨b,x⟩ h
    obtain ⟨y,rfl⟩ := F.covers j (g b) h
    exact ⟨(b,y),rfl⟩
  have hz : {z : V × L.X j | z.2 ∈ L.locus j (g z.1)} = u ⁻¹' Z :=
    Set.ext fun z => F.locus j (g z.1) z.2
  exact (Homeomorph.setCongr hz).trans (he.homeomorphOfSubsetRange hr)

theorem parameter_apply (z : L.space g j) :
    (F.parameterHomeo g j z).val = (z.1.1,F.chart j z.1.2) := rfl

variable [ContractibleSpace V] (b : V) {t : W} (ht : g b = t)

include F in
theorem node_preserves (A : Set (Point ((ladder C.map).term j)))
    (H : Geometric.Covered (along (Base.parameter C p j)) (a ∘ g) A) :
    Descent.Preserves (L.land g b ht j) := by
  subst t
  let e := (F.lift (g b) j).trans (Descent.fiber (along (Base.parameter C p j)) (a ∘ g) b)
  let d := F.parameterHomeo g j
  have hh := (Descent.homotopy d.symm.toHomotopyEquiv).comp
    ((Descent.total b H).comp (Descent.homotopy e.toHomotopyEquiv))
  have he : L.land g b rfl j = d.symm.toHomotopyEquiv.toFun.comp
      ((Cycles.Chains.incl _).comp e.toHomotopyEquiv.toFun) := by
    refine ContinuousMap.ext fun x => ?_
    change _ = d.symm (e x).val
    rw [← d.symm_apply_apply (L.land g b rfl j x)]
    rfl
  rwa [he]

end Frame

end SharpPeriods.Hyperdescent.Pair
