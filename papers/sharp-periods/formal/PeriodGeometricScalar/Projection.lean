module

public import PeriodGeometricScalar.Tuple

@[expose] public section

/-!
# Semialgebraic parameter substitution for individual pieces of a period graph
-/

noncomputable section

open Set Filter Function CategoryTheory AlgebraicGeometry
open scoped Classical Topology AlgebraicGeometry

namespace SharpPeriods.GeometricScalar

open GeometricPeriods AlgebraicBundle Volumes Stokes.Description
open SharpLN.LN SharpLN.Filtration Converse
open scoped Schemes
open Boxes
variable {L : Assignment} {v n : ℕ}

variable {k a m : ℕ} (T : Set (RealSpace (k+a))) (S : Set (RealSpace a))
  (f : RealSpace k → RealSpace m) (g : RealSpace a → RealSpace m)

theorem project (ht : Described (· ∈ T)) (hg : Def L (Cycles.mapGraph S g))
    (hf : ∀ z ∈ T, suffix z ∈ S ∧ g (suffix z) = f (initial z)) :
    Def L (Cycles.mapGraph (initial '' T) f) := by
  let p (z : RealSpace (k+m+a)) := Fin.append (initial (initial z) : RealSpace k) (suffix z : RealSpace a)
  let q (z : RealSpace (k+m+a)) := Fin.append (suffix z : RealSpace a) (suffix (initial z) : RealSpace m)
  have hp : Copy p := ((Copy.left k m).comp (Copy.left (k+m) a)).append (Copy.right ..)
  have hq : Copy q := (Copy.right (k+m) a).append ((Copy.right k m).comp (Copy.left (k+m) a))
  let B := p ⁻¹' T ∩ q ⁻¹' Cycles.mapGraph S g
  have he : Def L B := ((Def.signs L ht.choose_spec).copy hp).inter (hg.copy hq)
  have eq : Cycles.mapGraph (initial '' T) f = {x | ∃ y, Fin.append x y ∈ B} := by
    ext z
    simp only [B,p,q,Cycles.mapGraph,mem_preimage,mem_inter_iff,initial_append,suffix_append,mem_ofPred_eq]
    constructor
    · rintro ⟨⟨w,hw,e⟩,h⟩
      obtain ⟨hs,hh⟩ := hf w hw
      exact ⟨suffix w,by rwa [← e,append_split],hs,h.trans ((congrArg f e.symm).trans hh.symm)⟩
    · rintro ⟨y,hy,_,h⟩
      have he := (hf _ hy).2
      rw [suffix_append,initial_append] at he
      exact ⟨⟨_,hy,initial_append ..⟩,h.trans he⟩
  rw [eq]
  exact he.exists_append

theorem image_union {α : Type} (I : Finset α) (Y : α → Set (RealSpace (k+a)))
    (h : T = ⋃ i ∈ I, Y i) (hY : ∀ i ∈ I, Def L (Cycles.mapGraph (initial '' Y i) f)) :
    Def L (Cycles.mapGraph (initial '' T) f) := by
  simp only [h,image_iUnion]
  exact graph_union hY

end SharpPeriods.GeometricScalar
