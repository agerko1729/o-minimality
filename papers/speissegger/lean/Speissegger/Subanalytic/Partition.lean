module

public import Speissegger.COne.Basic

@[expose] public section

/-!
# Finite subdivision allowing vertical or stationary regions

On a patch with vanishing horizontal velocity no increasing
horizontal trajectory exists. Hence it needs no terminal.
The selection of disjoint interiors follows `Recovery.written_partition`.
-/

noncomputable section
open Set Filter Dulac Hilbert16 Hilbert16.Interior Hilbert16.Interior.Scene
open Hilbert16.Projection

namespace Speissegger.COne

set_option autoImplicit false

structure LocalRule (S : Scalar.System) (M : Set Bridge.Atom) (t : Test S.Index) where
  param : FiniteSpace
  value : S.Index → param.X
  analytic : ∀ a, AnalyticOnNhd ℝ (S.V a) (activeRegion (S.V a) (region t a))
  lifts : ∀ (P : FiniteSpace) (g : P.X →L[ℝ] param.X),
    ∃ n, ∃ T : Fin n → Terminal P.X, (∀ i, Bridge.WrittenEntry M (T i).entry) ∧ ∀ a p, g p = value a →
      ∀ x y, Surface.Runs (S.V a) (activeRegion (S.V a) (region t a)) x y →
        ∃ U, activeRegion (S.V a) (region t a) ⊆ U ∧ Fits T p (S.V a) U x y

variable {S : Scalar.System} {M : Set Bridge.Atom} {t : Test S.Index}

theorem LocalRule.of_family (h : Nonempty (Scalar.Family S M t)) : Nonempty (LocalRule S M t) := by
  obtain ⟨H⟩ := h
  refine ⟨⟨H.param,H.value,fun a x hx => H.analytic a x hx.1,fun P g => ?_⟩⟩
  obtain ⟨n,T,hT,he⟩ := H.lifts P g
  refine ⟨n,T,hT,fun a p hp x y hr => ?_⟩
  obtain ⟨U,hU,hh⟩ := he a p hp x y (DulacOmin.Monotone.runs_mono inter_subset_left hr)
  exact ⟨U,inter_subset_left.trans hU,hh⟩

theorem LocalRule.vertical (h : ∀ a x, x ∈ region t a → (S.V a x).1 = 0) :
    Nonempty (LocalRule S M t) := by
  have he (a x) (hx : x ∈ activeRegion (S.V a) (region t a)) : False :=
    hx.2 (h a x (interior_subset hx.1))
  exact ⟨⟨pack ℝ,fun _ => 0, fun a x hx => (he a x hx).elim,fun P _ =>
    ⟨0,Fin.elim0,fun i => Fin.elim0 i,fun a _ _ x y hr => (he a x hr.start).elim⟩⟩⟩

def LocalCover (S : Scalar.System) (M : Set Bridge.Atom) (U : Generic S.Index) :=
  ∃ t, Decision square t ∧ Supports U t ∧ Nonempty (LocalRule S M t)

theorem local_partition (S : Scalar.System) {M : Set Bridge.Atom}
    (h : ∀ U : Generic S.Index, LocalCover S M U) :
    ∃ P : FiniteSpace, ∃ A : Partition S.V P.X, ∀ i, Bridge.WrittenEntry M (A.chart i).entry := by
  classical
  obtain ⟨n,t,ht,hc⟩ := Scene.finite h
  let A (i : Fin n) : LocalRule S M (t i) :=
    Classical.choice ((ht i).2.elim (fun hg => LocalRule.of_family (Scalar.thin_family S hg)) id)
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
  have ha (i a) : activeRegion (S.V a) (G (i,a)) ⊆ activeRegion (S.V a) (region (t i) a) :=
    fun _ hz => ⟨hs i a hz.1,hz.2⟩
  have hp := Selection.presented t encoded (fun i => (ht i).1)
    (isCompact_closedBall (0 : Plane) 1) (fun _ => Metric.ball_subset_closedBall)
  refine ⟨P,⟨n,G,hp.reparam (fun z : Fin n × S.Index => (some z.1,z.2)),
    fun _ _ _ hx => hx.1,?_,?_,fun a i x hx => (A i).analytic a x (ha i a hx),_,f,C,?_⟩,fun j => hW (e.symm j).1 (e.symm j).2⟩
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
  have hr' := DulacOmin.Monotone.runs_mono (ha i a) hr
  obtain ⟨U,hU,j,hj⟩ := hT i a _ (hf i a) x y hr'
  refine ⟨U,(ha i a).trans hU,e ⟨i,j⟩,?_⟩
  have he : C (e ⟨i,j⟩) = T i j := by unfold C; rw [e.symm_apply_apply]
  rw [he]
  exact hj

end Speissegger.COne
