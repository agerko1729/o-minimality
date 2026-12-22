module

public import Speissegger.Scalar.Basic
public import DulacOmin.FamiliesPartition
public import DulacOmin.EdgeStrata

@[expose] public section

/-!
# From generic coverage to one family of written rules

Adapted from Alex Gerko's `Hilbert16/Interior/ScenePartition.lean`
at b415e7ba0ec3fc30b65fb2a4bc1564c7a0f9f2b2, distributed under 0BSD.
Ordinary parameters are now just a tuple of local labels.
-/

noncomputable section
open Set Filter Dulac Hilbert16 Hilbert16.Interior Hilbert16.Interior.Scene
open Hilbert16.Projection

namespace Speissegger.Recovery

set_option autoImplicit false

structure Partition (S : Scalar.System) (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P] where
  count : ℕ
  set : Fin count × S.Index → Set Plane
  presented : Presented set
  within : ∀ i a, set (i,a) ⊆ square a
  disjoint : ∀ a i j, i ≠ j → Disjoint (interior (set (i,a))) (interior (set (j,a)))
  cover : ∀ a x, x ∈ square a → ∃ i, x ∈ set (i,a)
  size : ℕ
  value : S.Index → P
  chart : Fin size → Terminal P
  fits : ∀ a i x y, Surface.Runs (S.V a) (interior (set (i,a))) x y →
    ∃ U, interior (set (i,a)) ⊆ U ∧ Fits chart (value a) (S.V a) U x y

theorem written_partition (S : Scalar.System) {M : Set Bridge.Atom}
    (h : ∀ U : Generic S.Index, Scalar.coveredOn S M U) :
    ∃ P : FiniteSpace, ∃ A : Partition S P.X, ∀ i, Bridge.WrittenEntry M (A.chart i).entry := by
  classical
  obtain ⟨n,t,ht,hc⟩ := Scene.finite h
  let A (i : Fin n) : Scalar.Family S M (t i) :=
    Classical.choice ((ht i).2.elim (Scalar.thin_family S) id)
  let P := pack (∀ i : Fin n, (A i).param.X)
  let g (i) : P.X →L[ℝ] (A i).param.X := ContinuousLinearMap.proj i
  let f (a : S.Index) : P.X := fun i => (A i).value a
  have hf (i) (a : S.Index) : g i (f a) = (A i).value a := rfl
  choose m T hW hT using fun i => (A i).lifts P (g i)
  let e := Fintype.equivFin (Σ i, Fin (m i))
  let C := fun j => T (e.symm j).1 (e.symm j).2
  let G := fun z : Fin n × S.Index => region (Selection.first t (some z.1)) z.2
  have hs (i a) : interior (G (i,a)) ⊆ interior (region (t i) a) :=
    interior_mono fun _ hz => ⟨hz.1,hz.2.1⟩
  have hp := Selection.presented t encoded (fun i => (ht i).1)
    (isCompact_closedBall (0 : Plane) 1) (fun _ => Metric.ball_subset_closedBall)
  refine ⟨P,⟨n,G,hp.reparam (fun z : Fin n × S.Index => (some z.1,z.2)),
    fun _ _ _ hx => hx.1,?_,?_,_,f,C,?_⟩,fun j => hW (e.symm j).1 (e.symm j).2⟩
  · intro a i j hij
    refine disjoint_left.mpr fun z hi hj => ?_
    have he := (Selection.unique t a z).unique (interior_subset hi).2 (interior_subset hj).2
    exact hij (Option.some.inj he)
  · intro a x hx
    obtain ⟨i,hi,_⟩ := Selection.unique t a x
    cases i with
    | none => obtain ⟨j,hj⟩ := hc a x hx; exact (hi j hj).elim
    | some i => exact ⟨i,hx,hi⟩
  intro a i x y hr
  have hr' := DulacOmin.Monotone.runs_mono (hs i a) hr
  obtain ⟨U,hU,j,hj⟩ := hT i a _ (hf i a) x y hr'
  refine ⟨U,(hs i a).trans hU,e ⟨i,j⟩,?_⟩
  have he : C (e ⟨i,j⟩) = T i j := by unfold C; rw [e.symm_apply_apply]
  rw [he]
  exact hj

end Speissegger.Recovery
