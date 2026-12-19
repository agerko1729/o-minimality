module

public import PeriodCech.Charts

@[expose] public section

/-!
# Testing an intersection in a distinguished chart
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Cech

open Set Cycles Cycles.Chains
open scoped Classical

open SharpLN.LN Transport Boxes

namespace Family.Charts

variable {m a : ℕ} {X : Type} [TopologicalSpace X] {B : Bundle (RealSpace a) X}
  {U : Set (RealSpace a)} {F : Family B U m} (G : F.Charts)

def meeting (c : Fin m) (v : Vertex m) : Set (RealSpace (a+G.dim c)) :=
  (G.frame c).incidence (fun t => {x | x ∈ F.used (single c) t ∧ x.val ∈ F.vertex t v})

/-- Record the two coordinate vectors of the same point, only
over the common part of the two charts. -/
def transition (c d : Fin m) : Set (RealSpace ((a+G.dim c)+G.dim d)) :=
  {z | ∃ x ∈ F.used (single c) (initial (initial z)),
       ∃ y ∈ F.used (single d) (initial (initial z)),
       x.val = y.val ∧ (G.frame c).map x = suffix (initial z) ∧ (G.frame d).map y = suffix z}

theorem overlap (c d : Fin m) :
    G.meeting c d.succ = {z | ∃ y : RealSpace (G.dim d), Fin.append z y ∈ G.transition c d} := by
  ext z
  simp only [meeting,Triangulating.Frame.incidence,transition,mem_ofPred_eq,mem_image,
    initial_append,suffix_append,vertex,Fin.cons_succ]
  constructor
  · rintro ⟨x,⟨hx,hv⟩,he⟩
    have hy : x.val ∈ F.locus (single d) (initial z) := by
      rw [locus_single]
      exact ⟨hx.2.1,hv⟩
    let y : F.ambient (single d) := ⟨x.val,initial z,hx.1,hy⟩
    exact ⟨_,x,hx,y,⟨hx.1,hy⟩,rfl,he,rfl⟩
  rintro ⟨_,x,hx,y,hy,h,he,_⟩
  exact ⟨x,⟨hx,h.symm ▸ ((F.locus_single d _).subset hy.2).2⟩,he⟩

def node (i : Index m) : Set (RealSpace (a+G.dim (G.atNode i))) :=
  (G.coords.frame i).incidence (F.used i)

theorem node_eq (i : Index m) :
    G.node i = {z | ∀ v : setAt i, z ∈ G.meeting (G.atNode i) v.val} := by
  ext z
  constructor
  · rintro ⟨x,hx,he⟩ v
    exact ⟨G.includeChart i x,⟨⟨hx.1,G.subset_locus i _ hx.2⟩,hx.2.2 _ v.2⟩,he⟩
  intro h
  obtain ⟨x,⟨hx,_⟩,he⟩ := h ⟨_,G.contains i⟩
  have hv : x.val ∈ F.locus i (initial z) := by
    refine ⟨hx.2.1,fun v hm => ?_⟩
    obtain ⟨y,⟨_,hy⟩,hh⟩ := h ⟨v,hm⟩
    have hxy := (G.frame _).embedding.injective (hh.trans he.symm)
    exact hxy ▸ hy
  exact ⟨⟨x.val,initial z,hx.1,hv⟩,⟨hx.1,hv⟩,he⟩

end Family.Charts
end SharpPeriods.Cech
