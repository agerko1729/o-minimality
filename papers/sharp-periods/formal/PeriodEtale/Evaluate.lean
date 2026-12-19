module

public import PeriodEtale.Principal
public import PeriodContinuation.Cover

@[expose] public section

/-!
# Evaluating a rational row and projecting away the chart coordinates
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Etale

open scoped BigOperators

open Set Filter SharpLN.LN Boxes AlgebraicChart Descent Volumes Cycles Stokes.Description Matrix

open Converse (Def)
variable {n a k r v : ℕ}
  {S W : Set (RealSpace (Descent.size k n a))}
  {Q : Fin v → Fin r → Fraction (n+a)} {f : RealSpace k → Space v}
  {w : RealSpace (Descent.size k n a) → Space r}

theorem evaluate (hs : Described (· ∈ S)) (hi : S ⊆ W)
    (hw : Def Leaves (Cycles.mapGraph W (Grid.split ∘ w)))
    (he : ∀ y ∈ S, values Q (Grid.join y) *ᵥ w y = f (initial y)) :
    Def Leaves (Descent.graph S f) := by
  let m := Descent.size k n a
  let x : RealSpace ((m+(v+v))+(r+r)) → RealSpace m := initial ∘ initial
  have hx : Copy x := (Copy.left m (v+v)).comp (Copy.left (m+(v+v)) (r+r))
  let u := fun z => Fin.append (x z) (suffix z : RealSpace (r+r))
  have hu : Copy u := hx.append (Copy.right _ _)
  let R := x ⁻¹' S ∩ u ⁻¹' Cycles.mapGraph W (Grid.split ∘ w) ∩ Descent.pairing Q
  have hR : Def Leaves R :=
    ((Def.copy (Def.signs Leaves hs.choose_spec) hx).inter (Def.copy hw hu)).inter
      (Def.signs Leaves (pairing_test Q).choose_spec)
  let V := fun t y => y = Grid.split (f t)
  have hh : Def Leaves (Continuation.outputs S (fun t => V (initial t))) := by
    have h : Continuation.outputs S (fun t => V (initial t)) = {z | ∃ y, Fin.append z y ∈ R} := by
      ext z
      have hp : Fin.append z (Grid.split (w (initial z))) ∈ Descent.pairing Q ↔
          suffix z = Grid.split (values Q (Grid.join (initial z)) *ᵥ w (initial z)) := by
        simp only [Descent.pairing,mem_ofPred_eq,initial_append,Grid.join_split]
      simp only [Continuation.outputs,mem_ofPred_eq,R,mem_inter_iff,mem_preimage,u,x,
        Function.comp_apply,initial_append,suffix_append,mem_mapGraph,V]
      constructor
      · rintro ⟨hz,he'⟩
        refine ⟨Grid.split (w (initial z)),⟨hz,hi hz,rfl⟩,?_⟩
        exact hp.mpr (by rw [he _ hz]; exact he')
      · rintro ⟨_,⟨hz,_,rfl⟩,he'⟩
        exact ⟨hz,by simpa only [he _ hz] using hp.mp he'⟩
    rw [h]
    exact Def.exists_append hR
  exact Continuation.outputs_image _ S (Copy.left k ((n+a)+(n+a))) hh

theorem graphs_union {ι : Type} [Finite ι] {U : ι → Set (RealSpace (Descent.size k n a))}
    (he : W = ⋃ i, U i) (hg : ∀ i, Def Leaves (Descent.graph (U i) f)) :
    Def Leaves (Descent.graph W f) := by
  rw [show Descent.graph W f = ⋃ i, Descent.graph (U i) f by
    ext z
    simp only [Descent.graph,mapGraph,he,image_iUnion,mem_ofPred_eq,mem_iUnion,exists_and_right]]
  exact definable_iUnion_of_finite hg

end SharpPeriods.Etale
