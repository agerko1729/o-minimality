module

public import PeriodCech.Identifications

@[expose] public section

/-!
# Euclidean parameter, transition and boundary graphs
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Cech

open Set Cycles Cycles.Chains
open scoped Classical

open SharpLN.LN Transport Boxes Topology

namespace Gluing

variable {a m : ℕ} (G : Gluing a m)

variable (U : Set (RealSpace a))

def paramGraph (c : Fin m) : Set (RealSpace (a+G.dim c)) :=
  {z | ∃ x, G.param c x = initial z ∧ x.val = suffix z}

def partSet (c : Fin m) := Subtype.val '' G.relative c

def changeGraph (c d : Fin m) : Set (RealSpace (G.dim c+G.dim d)) :=
  {z | ∃ x y, G.same c d x y ∧ x.val = initial z ∧ y.val = suffix z}

def omitSlots {n p : ℕ} (z : RealSpace ((a+n)+p)) := Fin.append (suffix (initial z)) (suffix z)

theorem relative_inter (c : Fin m) :
    G.relativeSet U c = (initial ⁻¹' U ∩ G.paramGraph c) ∩ suffix ⁻¹' G.partSet c := by
  ext z
  constructor
  · rintro ⟨ht,x,hx,hp,h⟩
    exact ⟨⟨ht,x,hp,h⟩,x,hx,h⟩
  rintro ⟨⟨ht,x,hp,hx⟩,y,hy,h⟩
  exact ⟨ht,x,(Subtype.ext (h.trans hx.symm)) ▸ hy,hp,hx⟩

theorem overlap_inter (c d : Fin m) :
    G.overlapSet U c d = initial ⁻¹' (initial ⁻¹' U ∩ G.paramGraph c) ∩ omitSlots ⁻¹' G.changeGraph c d := by
  ext z
  simp only [overlapSet,mem_ofPred_eq,mem_inter_iff,mem_preimage,omitSlots,changeGraph,
    initial_append,suffix_append]
  constructor
  · rintro ⟨ht,x,y,h,hp,hx,hy⟩
    exact ⟨⟨ht,x,hp,hx⟩,x,y,h,hx,hy⟩
  rintro ⟨⟨ht,x,hp,hx⟩,v,y,h,hv,hy⟩
  have he : x = v := Subtype.ext (hx.trans hv.symm)
  exact ⟨ht,v,y,h,he ▸ hp,hv,hy⟩

end Gluing
end SharpPeriods.Cech
