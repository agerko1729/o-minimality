module

public import Mathlib.Topology.Homotopy.Lifting

@[expose] public section

/-!
# Local systems described by frames on an open cover

Transition maps are locally constant on each vector. The topology
on the total space is the one in which every local section is open.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Etale

open scoped BigOperators

open Set Filter

open scoped Topology

variable {X V A : Type} [TopologicalSpace X] [TopologicalSpace A]

structure Atlas (X V : Type) [TopologicalSpace X] where
  U : X → Set X
  isOpen : ∀ i, IsOpen (U i)
  center : ∀ i, i ∈ U i
  frame : X → X → V ≃ V
  uniq : ∀ i j x, x ∈ U i → x ∈ U j → ∀ c d,
    frame i x c = frame j x d → ∀ᶠ y in 𝓝 x, frame i y c = frame j y d

namespace Atlas
variable (S : Atlas X V)

/-- The fiber is discrete for path lifting, even when it is a complex vector space. -/
@[ext] structure Total (S : Atlas X V) where
  point : X
  value : V

def sect (i : X) (c : V) (x : X) : S.Total := ⟨x,S.frame i x c⟩

instance : TopologicalSpace S.Total where
  IsOpen W := ∀ i c, IsOpen (S.U i ∩ S.sect i c ⁻¹' W)
  isOpen_univ i c := by simpa using S.isOpen i
  isOpen_inter U W hU hW i c := by
    rw [preimage_inter,inter_inter_distrib_left]
    exact (hU i c).inter (hW i c)
  isOpen_sUnion T hT i c := by
    apply isOpen_iff_mem_nhds.mpr
    rintro x ⟨hx,W,hW,hw⟩
    exact mem_of_superset ((hT W hW i c).mem_nhds ⟨hx,hw⟩)
      (fun _ hz => ⟨hz.1,W,hW,hz.2⟩)

def proj (z : S.Total) := z.point

theorem continuous_proj : Continuous S.proj :=
  continuous_def.mpr fun _ hW i _ => (S.isOpen i).inter hW

def sheet (i : X) (c : V) : Set S.Total :=
  {z | z.point ∈ S.U i ∧ z.value = S.frame i z.point c}

theorem open_sheet (i : X) (c : V) : IsOpen (S.sheet i c) := by
  intro j d
  refine isOpen_iff_mem_nhds.mpr fun x ⟨hj,hi,he⟩ => ?_
  filter_upwards [(S.isOpen j).mem_nhds hj,(S.isOpen i).mem_nhds hi,
    S.uniq j i x hj hi d c he] with y hy hy' he'
  exact ⟨hy,hy',he'⟩

theorem continuous_sect (i : X) (c : V) {x : X} (hx : x ∈ S.U i) :
    ContinuousAt (S.sect i c) x := by
  apply continuousAt_def.mpr
  intro W hW
  obtain ⟨T,hTW,hT,ht⟩ := mem_nhds_iff.mp hW
  exact mem_of_superset ((hT i c).mem_nhds ⟨hx,ht⟩) (fun _ hy => hTW hy.2)

def Along (p : A → X) (w : A → V) :=
  ∀ t, ∃ i c, p t ∈ S.U i ∧ ∀ᶠ y in 𝓝 t, w y = S.frame i (p y) c

theorem along_iff {p : A → X} (hp : Continuous p) {w : A → V} :
    S.Along p w ↔ Continuous (fun t => (⟨p t,w t⟩ : S.Total)) := by
  constructor
  · intro h
    refine continuous_iff_continuousAt.mpr fun t => ?_
    obtain ⟨i,c,hi,he⟩ := h t
    exact ((S.continuous_sect i c hi).comp hp.continuousAt).congr_of_eventuallyEq
      (he.mono fun _ h => Total.ext rfl h)
  intro h t
  let i := p t
  let c := (S.frame i i).symm (w t)
  have hm : (⟨p t,w t⟩ : S.Total) ∈ S.sheet i c :=
    ⟨S.center i,((S.frame i i).apply_symm_apply _).symm⟩
  refine ⟨i,c,S.center i,?_⟩
  filter_upwards [h.continuousAt ((S.open_sheet i c).mem_nhds hm)] with z hz
  exact hz.2

end Atlas

end SharpPeriods.Etale
