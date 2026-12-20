module

public import PeriodGraphProduct.Base

@[expose] public section

/-!
# Relative homology of the moving pair over any contractible parameter space
-/

noncomputable section

namespace SharpPeriods.GraphProduct

open Set Function Filter CategoryTheory Topology
open RelativeBetti
open Strata (Pull)
open Geometric (locus pos)
open Descent (level insertion)
open scoped Classical Topology
set_option autoImplicit false
variable {S X B Y : Type} [TopologicalSpace S] [TopologicalSpace X] [TopologicalSpace B] [TopologicalSpace Y]
  {n : ℕ}


namespace Product
variable {u : X → S} {A : Set X} (D : Product (Y:=Y) u A n) (g : C(B,S))
variable [T2Space Y] [ContractibleSpace B] (b : B)
open Descent (Preserves into side homotopy)

include D in
theorem equivalence (k : ℕ) : IsIso ((integral k).map (insertion u g b A)) := by
  let V := locus u g A
  let E := level (pos u g) b
  have j : Descent.Acyclic univ E := by
    rw [←(D.all g).surjective.range_eq]
    exact acyclic b _ (D.all g).isEmbedding (fun _ => rfl)
  have w : Descent.Acyclic V E := by
    change Descent.Acyclic (locus u g A) E
    rw [←D.relative g]
    exact acyclic b _ (D.chart g) (fun _ => rfl)
  let e := Descent.fiber u g b
  have h : ∀ z,z.val∈A ↔ (e z).val∈V := fun _ => Iff.rfl
  let f := insertion u g b A
  have t : f.hom.right.hom=(Cycles.Chains.incl E).comp e.toHomotopyEquiv.toFun := rfl
  have m : f.hom.left.hom=(into V E).comp (side e h).toHomotopyEquiv.toFun := rfl
  apply Descent.pair f
  · rw [m];exact ((Descent.acyclic_iff V E).mp w).comp (homotopy (side e h).toHomotopyEquiv)
  rw [t];exact (Descent.absolute _ j).comp (homotopy e.toHomotopyEquiv)
end Product

end SharpPeriods.GraphProduct
