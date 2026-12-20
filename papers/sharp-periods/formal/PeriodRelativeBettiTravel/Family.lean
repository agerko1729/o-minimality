module

public import PeriodRelativeBettiTravel.Augmented
public import PeriodRelativeBettiLocal

@[expose] public section

/-!
# Pulling back the augmented diagram by a continuous family
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Hyperdescent.Pair

open scoped BigOperators

open CategoryTheory Set Schemes RelativeBetti
open scoped Schemes

variable {N : ℕ} {X Y S : Space} {i : Y ⟶ X} (C : Hypercover.Pair i N N)

theorem augmented_map :
    C.map.app 0 (Nat.zero_le N) ≫ C.ambient.base.inv = C.marked.base.inv ≫ i := by
  apply (cancel_epi C.marked.base.hom).mp
  rw [← Category.assoc,C.base,Category.assoc,Iso.hom_inv_id,Category.comp_id,Iso.hom_inv_id_assoc]

theorem factors (c : Column) (h : c.index < N) (he : c = .b 0) :
    ∃ f : (ladder C.map).atCol c ⟶ Y, dest C.map C.ambient.base.inv c h = f ≫ i := by
  subst c
  refine ⟨C.marked.D.aug (n := 1) h ≫ C.marked.base.inv,?_⟩
  change C.marked.D.aug (n := 1) h ≫ C.map.app 0 _ ≫ C.ambient.base.inv = _
  rw [augmented_map]
  exact (Category.assoc _ _ _).symm

namespace Frame

variable {C} {p : X ⟶ S} {W V : Type} {a : W → Point S} {L : Diagram.Bundle (shape N) W}
  (F : Frame C p a L)

theorem marked (j : (shape N).Node) (hj : slot N j = .b 0) (x : L.X j) : F.project j x ∈ range (along i) := by
  obtain ⟨q,hq⟩ := factors C _ (slot_le N j) hj
  refine ⟨F.chart j x ≫ q,?_⟩
  exact (Category.assoc _ _ _).trans (congrArg (F.chart j x ≫ ·) hq.symm)

def whole (t : W) : (L.fiber t).Morphism (full C.map) where
  map j := ⟨fun x => F.chart j x.val,(F.embedding j).continuous.comp continuous_subtype_val⟩
  comm j l e := ContinuousMap.ext (F.law j l e t)

include F in
theorem coarsens (t : W) : (full C.map).Coarsens (L.fiber t) :=
  (F.whole t).coarsens fun j _ _ h => Subtype.ext ((F.embedding j).injective h)

variable [TopologicalSpace V] (g : V → W)

include F in
theorem joint : L.Joint g := by
  intro j l e
  have h : Continuous (fun x : L.space g l => (L.arrow g j l e x).val.2) := by
    apply (F.embedding j).isInducing.continuous_iff.mpr
    exact ((continuous_along ((ladder C.map).arrow j l e)).comp
      ((F.embedding l).continuous.comp continuous_subtype_val.snd)).congr fun x => (F.law j l e _ ⟨x.val.2,x.2⟩).symm
  exact (continuous_subtype_val.fst.prodMk h).subtype_mk _

theorem cancel : (L.pull g (F.joint g)).Cancel :=
  (ladder C.map).scheme_cancel.transfer fun j l u v h =>
    (L.run_eq _ u v).mpr fun t => F.coarsens (g t) j l u v h

abbrev overSpace (_F : Frame C p a L) := TopCat.of (Strata.Pull (along p) (a ∘ g))
abbrev overPart : Set (F.overSpace g) := Geometric.locus (along p) (a ∘ g) (range (along i))

def alongMap (j) : C((L.pull g (F.joint g)).X j,F.overSpace g) :=
  ⟨fun z => ⟨(z.1.1,F.project j z.1.2),F.onFiber j _ ⟨z.1.2,z.2⟩⟩,
    (continuous_subtype_val.fst.prodMk ((F.project j).continuous.comp continuous_subtype_val.snd)).subtype_mk _⟩

theorem augmented : Augmented (L.pull g (F.joint g)) (F.overPart g) (F.alongMap g) where
  arrows j l e := ContinuousMap.ext fun z => Subtype.ext (Prod.ext rfl (F.comm j l e _ ⟨z.1.2,z.2⟩))
  marked j h z := F.marked j h z.1.2

end Frame

end SharpPeriods.Hyperdescent.Pair
