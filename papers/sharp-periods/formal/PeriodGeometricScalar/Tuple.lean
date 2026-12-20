module

public import PeriodGeometricScalar.Graphs

@[expose] public section

/-!
# Definability of period matrices from individual complex entries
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

def pair (i : Fin v) (z : RealSpace (v+v)) :=
  Fin.append (fun _ : Fin 1 => z (Fin.castAdd v i)) (fun _ : Fin 1 => z (Fin.natAdd v i))

theorem copy_pair (i : Fin v) : Copy (pair i) :=
  (show Copy (fun z : RealSpace (v+v) => fun _ : Fin 1 => z (Fin.castAdd v i)) from
    ⟨_,fun _ _ => rfl⟩).append ⟨_,fun _ _ => rfl⟩

theorem pair_split (w : Space v) (i : Fin v) : pair i (Grid.split w) = scalar (w i) := by
  simp only [pair,Grid.split,Fin.append_left,Fin.append_right,scalar]

theorem eq_of_pair {z w : RealSpace (v+v)} (h : ∀ i, pair i z = pair i w) : z = w := by
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simpa only [pair,Fin.append_left] using congrFun (h i) (Fin.castAdd 1 (0 : Fin 1))
  · simpa only [pair,Fin.append_right] using congrFun (h i) (Fin.natAdd 1 (0 : Fin 1))

theorem tuple {T : Set (RealSpace n)} (hT : Def L T) (t : RealSpace n → Space v)
    (h : ∀ i, Def L (Cycles.mapGraph T (fun z => scalar (t z i)))) :
    Def L (Cycles.mapGraph T (Grid.split ∘ t)) := by
  let c : RealSpace (n+(v+v)) → RealSpace n := initial
  let f (i : Fin v) (z : RealSpace (n+(v+v))) := Fin.append (c z) (pair i (suffix z))
  let E (i : Fin v) := f i ⁻¹' Cycles.mapGraph T (fun z => scalar (t z i))
  have he (i) : Def L (E i) := (h i).copy ((Copy.left n _).append ((copy_pair i).comp (Copy.right n _)))
  have hh : Def L (⋂ i : Fin v, E i) := by
    have hv := finite_union (I := Finset.univ) (fun i _ => (he i).compl)
    simpa using hv.compl
  have eq : Cycles.mapGraph T (Grid.split ∘ t) = c ⁻¹' T ∩ ⋂ i, E i := by
    ext z
    simp only [mem_inter_iff,mem_iInter,mem_preimage,E,f,Cycles.mapGraph,mem_ofPred_eq,initial_append,
      suffix_append,Function.comp_apply,c]
    constructor
    · rintro ⟨a,b⟩
      exact ⟨a,fun i => ⟨a,by rw [b,pair_split]⟩⟩
    · rintro ⟨a,b⟩
      exact ⟨a,eq_of_pair fun i => (b i).2.trans (pair_split _ i).symm⟩
  rw [eq]
  exact (hT.copy (Copy.left ..)).inter hh

end SharpPeriods.GeometricScalar
