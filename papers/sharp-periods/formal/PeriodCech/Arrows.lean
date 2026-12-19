module

public import PeriodCech.Meeting

@[expose] public section

/-!
# Graphs of all ordered intersection inclusions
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

def source {n p : ℕ} (z : RealSpace (a+(n+p))) := Fin.append (initial z) (initial (suffix z))

def regroup {n p : ℕ} (z : RealSpace (a+(n+p))) := Fin.append (source z) (suffix (suffix z))

theorem arrow (i j : Index m) (e : (shape m).Edge i j) :
    G.coords.arrows i j e =
      source ⁻¹' G.node j ∩ regroup ⁻¹' G.transition (G.atNode j) (G.atNode i) := by
  ext z
  change RealSpace (a+(G.dim (G.atNode j)+G.dim (G.atNode i))) at z
  change _ ↔ source z ∈ G.node j ∧ regroup z ∈ G.transition (G.atNode j) (G.atNode i)
  have hn : source z ∈ G.node j ↔ ∃ x ∈ F.used j (initial z),
      (G.frame _).map (G.includeChart j x) = initial (suffix z) := by
    change (∃ x ∈ F.used j (initial (source z)),
      (G.frame _).map (G.includeChart j x) = suffix (source z)) ↔ _
    rw [source,initial_append,suffix_append]
  rw [hn]
  simp only [regroup,source,transition,mem_ofPred_eq,initial_append,suffix_append]
  let t := initial z
  constructor
  · rintro ⟨x,hx,hy⟩
    let y := F.forget e t x
    exact ⟨⟨x.val,x.property,hx⟩,G.includeChart j x.val,⟨x.2.1,G.subset_locus j t x.2.2⟩,
      G.includeChart i y.val,⟨y.2.1,G.subset_locus i t y.2.2⟩,rfl,hx,hy⟩
  rintro ⟨⟨x,hx,h⟩,u,_,v,_,huv,hu,hv⟩
  have he : G.includeChart j x = u := (G.frame _).embedding.injective (h.trans hu.symm)
  have hh : G.includeChart i (F.forget e t ⟨x,hx⟩).val = v :=
    Subtype.ext ((congrArg Subtype.val he).trans huv)
  exact ⟨⟨x,hx⟩,h,(congrArg (G.frame _).map hh).trans hv⟩

end Family.Charts
end SharpPeriods.Cech
