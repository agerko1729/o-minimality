module

public import PeriodRelativeBettiDescent.Relative
public import PeriodRelativeBettiDescent.Cover
public import PeriodRelativeBettiGeometric.Atlas

@[expose] public section

/-!
# Integral descent on products respecting every overlap
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Descent

open scoped BigOperators

open Set Topology Geometric

variable {X B M : Type} [TopologicalSpace X] [TopologicalSpace B] [TopologicalSpace M]
  {u : X → B} {D : Set X} (b : B)

def level (u : X → B) (b : B) := {x | u x = b}

def Fixed (q : B × M → X) (D : Set X) := ∀ v w x, q (v,x) ∈ D ↔ q (w,x) ∈ D

variable [ContractibleSpace B]

/-- One product chart allows a contraction of its base, preserving
any subspace independent of the base in those coordinates. -/
theorem chart (q : B × M → X) (h : IsEmbedding q) (he : ∀ z, u (q z) = z.1)
    (hd : Fixed q D) : Acyclic (D ∩ range q) (level u b) := by
  let W := D ∩ range q
  let E := level u b
  choose f hf using fun z : W => z.2.2
  have hc : Continuous f := h.isInducing.continuous_iff.mpr (continuous_subtype_val.congr fun z => (hf z).symm)
  let r (v : B) (z : W) := q (v,(f z).2)
  have hr (v) (z : W) : r v z ∈ W := ⟨(hd (f z).1 _ _).mp (by rw [Prod.mk.eta,hf];exact z.2.1),⟨_,rfl⟩⟩
  have hp (z : W) : u z.val = (f z).1 := (congrArg u (hf z)).symm.trans (he _)
  let p : C(↥W,↥(W ∩ E)) := ⟨fun z => ⟨r b z,hr _ _,he _⟩,
    (h.continuous.comp (continuous_const.prodMk hc.snd)).subtype_mk _⟩
  have left : p.comp (into W E) = ContinuousMap.id _ := by
    apply ContinuousMap.ext
    intro x
    apply Subtype.ext
    let z := into W E x
    have hb : (f z).1 = b := (hp z).symm.trans x.2.2
    exact (congrArg (fun v => r v z) hb).symm.trans (hf z)
  obtain ⟨H⟩ := Strata.expand b
  have right : ((into W E).comp p).Homotopic (ContinuousMap.id _) := by
    refine ⟨⟨⟨fun z => ⟨r (H (z.1,(f z.2).1)) z.2,hr _ _⟩,?_⟩,?_,?_⟩⟩
    · have hv : Continuous (fun z : unitInterval × W => f z.2) := hc.comp continuous_snd
      exact (h.continuous.comp ((H.continuous.comp (continuous_fst.prodMk hv.fst)).prodMk hv.snd)).subtype_mk _
    · exact fun z => Subtype.ext (congrArg (fun v => r v z) (H.apply_zero _))
    · exact fun z => Subtype.ext ((congrArg (fun v => r v z) (H.apply_one _)).trans (hf z))
  exact (acyclic_iff W E).mpr (homotopy ⟨into W E,p,left ▸ ContinuousMap.Homotopic.refl _,right⟩)

variable {A : Set X} (F : Atlas u A)

theorem descend (hd : ∀ i, Fixed (F.map i) D) : Acyclic D (level u b) := by
  refine finite_cover (fun i => range (F.map i)) (fun L => ∀ i, Fixed (F.map i) L)
    (fun i => (F.embedding i).isOpen_range) F.covers ?_ ?_ hd
  · exact fun L h i j v w x => and_congr (h j v w x) (F.overlaps j i v w x)
  · exact fun L h i => chart b (F.map i) (F.embedding i).isEmbedding (F.proj i) (h i)

include F

theorem total : Preserves (Cycles.Chains.incl (level u b)) :=
  absolute _ (descend b F (fun _ _ _ _ => Iff.rfl))

theorem relative : Preserves (into A (level u b)) :=
  (acyclic_iff _ _).mp (descend b F F.relative)

end SharpPeriods.RelativeBetti.Descent
