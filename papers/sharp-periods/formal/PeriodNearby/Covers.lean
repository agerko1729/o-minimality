module

public import PeriodDescent.Readout
public import PeriodContinuation.Criteria

@[expose] public section

/-!
# Transported evaluations for any of the regular singularity criteria
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Nearby

open scoped BigOperators

open SharpPeriods.Lattice

section Read

open Set Filter Descent

open SharpLN SharpLN.LN Boxes AlgebraicChart Horizontal Exponential Matrix Continuation Volumes
open Converse (Def Scalar)
open Stokes.Description
open SharpPeriods.Bundle (Semi)

variable {v k n r l b d : ℕ} {B : Ordinary n r} {U : Set (RealSpace k)} {p : RealSpace k → Space n}
  {V : RealSpace k → RealSpace v → Prop} {T : Set (RealSpace ((k+v)+(r+r)))}

def Covers (B : Ordinary n r) (P : CPoly n) : Prop :=
  ∃ b₀, ∀ b ≥ b₀, Nonempty (PrincipalCover B P b)

theorem covers {P : CPoly n} {C : Ordinary.Numerators n r} (hp : P ≠ 0)
    (h : B.OnPrincipal P C) (hc : Continuation.Regular P C) : Covers B P := by
  rcases hc with ⟨Y,hY⟩ | ⟨T,hT⟩ | N
  · exact Principal.cover hp h Y hY
  · exact T.tame_cover C hp h hT
  · exact Principal.cover_of_nil hp h N.some

theorem principal_outputs {P : CPoly n} (cov : Covers B P) (I : Input k n d b)
    (hI : MapsTo (baseMap I.map) I.source {x | MvPolynomial.eval x P ≠ 0}) (ht : Def Leaves T)
    (hv : Transported B I.source (baseMap I.map) (Value T V)) : Def Leaves (outputs I.source V) := by
  obtain ⟨b₀,hb⟩ := cov
  let c := max b₀ b
  obtain ⟨S⟩ := hb c (le_max_left ..)
  let I' : Input k n d c := ⟨I.source,I.map,I.regular,
    fun i => ⟨(I.degrees i).1.trans (le_max_right ..),(I.degrees i).2.trans (le_max_right ..)⟩,I.signs⟩
  let Y := S.family I' hI
  obtain ⟨J,_,hJ⟩ := Y.scale_exists 0
  obtain ⟨A,_⟩ := Y.select_bound hJ
  have hy : Complete Y := fun _ hx => mem_iUnion.mpr (S.cover _ (hI hx))
  have he : I.source = ⋃ i, id '' (A.atlas.patch i).source := by
    simp only [image_id]
    exact subset_antisymm (Complete.covers Y A hy) (iUnion_subset fun i => (A.atlas.patch i).source_sub)
  exact Continuation.cover _ (fun _ => id) (fun _ => Copy.refl _) he (fun i => local_outputs (A.atlas.patch i) ht hv)

end Read

section Inputs

open Set Filter Descent SharpLN SharpLN.LN Boxes AlgebraicChart Horizontal Exponential Matrix Continuation Volumes MvPolynomial
open Converse (Def)
open Stokes.Description

variable {k n m r v : ℕ}

theorem cart_outputs {B : Ordinary n r} {P : CPoly n} (cov : Covers B P)
    {W : Set (RealSpace (k+(m+m)))} (hW : Described (· ∈ W)) (Q : Fin n → CPoly m)
    (hm : MapsTo (evaluate Q ∘ Grid.join) W {x | eval x P ≠ 0})
    {T : Set (RealSpace (((k+(m+m))+v)+(r+r)))} (ht : Def Leaves T)
    {V : RealSpace k → RealSpace v → Prop}
    (hv : Transported B W (evaluate Q ∘ Grid.join) (Value T (fun x => V (initial x)))) :
    Def Leaves (outputs (initial '' W) V) := by
  obtain ⟨_,_,I,he,he'⟩ := input_cart hW Q
  have hg := principal_outputs cov I (by rwa [he,he']) ht (V := fun x => V (initial x)) (by rwa [he,he'])
  rw [he] at hg
  exact outputs_image initial W (Copy.left ..) hg

end Inputs

end SharpPeriods.Nearby
