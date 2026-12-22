module

public import Speissegger.Subanalytic.Term.Finite
public import Speissegger.Subanalytic.Term.Graphs

/-!
# Encoding globally subanalytic families, including unbounded ones

Projective encoding of the graph absorbs unbounded intermediate
values. The parameter set need not carry a topology.
-/

@[expose] public section
noncomputable section

open Set Filter Function Topology
namespace Speissegger.Subanalytic

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]


open Hilbert16.Projection

variable [FiniteDimensional ℝ E] {F : Type} [NormedAddCommGroup F]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F] {I : Type}

theorem Compatible.encoded {S : Set E} (h : Compatible S) : Encoded (fun _ : I => S) :=
  h.eliminate.encoded

theorem Respects.encoded {V : E → F} (h : Respects V) :
    Known (fun _ : I => univ) (fun _ => V) := by
  let e := (Module.finBasis ℝ F).equivFun.toContinuousLinearEquiv
  have he : Known (fun _ : I => univ) (fun _ z => e (V z)) :=
    Known.pi .univ fun i => (h.coordinate ((ContinuousLinearMap.proj i).comp e.toContinuousLinearMap)).known
  exact (he.clm e.symm.toContinuousLinearMap).congr (fun _ _ _ => e.symm_apply_apply _)

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]

theorem Respects.known {V : A × E → F} (h : Respects V) (a : I → A) :
    Known (fun _ : I => univ) (fun i z => V (a i,z)) := by
  have ht : Known (fun _ : I => univ) (fun i (z : E) => (a i,z)) :=
    (Known.parameter .univ a).pair (Known.ident .univ)
  exact ht.compose h.encoded (fun _ _ _ => mem_univ _)

end Speissegger.Subanalytic
