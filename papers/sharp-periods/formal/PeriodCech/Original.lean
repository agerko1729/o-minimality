module

public import PeriodCech.Open
public import PeriodCech.Charts

@[expose] public section

/-!
# Recover the original Euclidean charts on the glued space
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Cech

open Set Cycles Cycles.Chains
open scoped Classical

open SharpLN.LN Transport Boxes Topology

namespace Gluing

variable {a m : ℕ} (G : Gluing a m)

variable (U : Set (RealSpace a)) (c : Fin m)

abbrev Original := (G.family U).ambient (single c)

theorem original (z : G.Original U c) : ∃ x, G.point c x = z.val := by
  obtain ⟨t,_,ht⟩ := z.2
  rw [Family.locus_single] at ht
  exact ht.2

def read (z : G.Original U c) : G.domain c := (G.original U c z).choose

@[simp] theorem point_read (z : G.Original U c) : G.point c (G.read U c z) = z.val :=
  (G.original U c z).choose_spec

theorem read_embedding : IsEmbedding (G.read U c) := by
  apply (G.embedding c).isEmbedding.of_comp_iff.mp
  rw [show G.point c ∘ G.read U c = Subtype.val from funext (G.point_read U c)]
  exact IsEmbedding.subtypeVal

theorem used_iff (t : RealSpace a) (z : G.Original U c) :
    z ∈ (G.family U).used (single c) t ↔ t ∈ U ∧ G.param c (G.read U c z) = t := by
  unfold Family.used
  rw [Family.locus_single]
  have h : G.param c (G.read U c z) = G.projection z.val :=
    congrArg G.projection (G.point_read U c z)
  rw [h]
  exact and_congr_right (fun _ => and_iff_left (G.original U c z))

def write (x : G.domain c) (hx : G.param c x ∈ U) : G.Original U c :=
  ⟨G.point c x,G.param c x,hx,by rw [Family.locus_single]; exact ⟨rfl,mem_range_self _⟩⟩

@[simp] theorem read_write (x : G.domain c) (hx : G.param c x ∈ U) :
    G.read U c (G.write U c x hx) = x :=
  G.point_inj c (G.point_read U c _)

def frame : Triangulating.Frame (G.Original U c) (G.dim c) where
  map := ⟨Subtype.val ∘ G.read U c,continuous_subtype_val.comp (G.read_embedding U c).continuous⟩
  embedding := IsEmbedding.subtypeVal.comp (G.read_embedding U c)

def charts : (G.family U).Charts where
  dim := G.dim
  frame := G.frame U
  contains i := (chart_exists i).choose_spec

end Gluing
end SharpPeriods.Cech
