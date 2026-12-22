module

public import Speissegger.Cycles.Returns
public import DulacOmin.ReturnCycles

@[expose] public section

/-!
# Isolation of whole orbits in an open phase domain

The thickening test adapts DulacOmin.Returns.cycle_iff and
isolation_definable (copyright 2026 Alex Gerko, 0BSD).
All competing orbits in the test stay in the open phase domain.
-/

noncomputable section
open Set Dulac Hilbert16 Hilbert16.Assembly Hilbert16.Interior.Bridge DulacOmin DulacOmin.Returns
namespace Speissegger.Cycles
open Frechet

set_option autoImplicit false

variable {A : Type} {V : A × Plane → Plane} {B : Set A} {O C : Set Plane}
  {X : Plane → Plane} {x y : Plane} {a : A}

def Unique (X : Plane → Plane) (O : Set Plane) :=
  ∀ C, IsPeriodicOrbit X C → C ⊆ O → ∀ D, IsPeriodicOrbit X D → D ⊆ O →
    (C ∩ D).Nonempty → C = D

theorem unique_global (h : LocallyLipschitz X) : Unique X O :=
  fun _ hc _ _ hd _ => hc.eq_of_meet hd h

theorem unique_model {Y : Plane → Plane} {R : ℝ} (hR : 1 < R)
    (he : ∀ z, Y z = Recovery.divided R z (X (Recovery.direct R z)))
    (hv : LocallyLipschitz Y) : Unique X (Metric.ball 0 1) := by
  intro C hc hC D hd hD hm
  obtain ⟨x,hx,hy⟩ := hm
  have h := (pull_orbit hR he hc hC).eq_of_meet (pull_orbit hR he hd hD) hv
    ⟨_,mem_image_of_mem _ hx,mem_image_of_mem _ hy⟩
  rw [← image_inverse hR hC,← image_inverse hR hD,h]

theorem pair_iff_mem (ha : a ∈ B) (hX : Unique (field V a) O) (hC : IsPeriodicOrbit (field V a) C)
    (hs : C ⊆ O) (hx : x ∈ C) : (a,x,y) ∈ pairs V B O ↔ y ∈ C := by
  constructor
  · rintro ⟨_,D,hD,hsub,hx',hy⟩
    exact hX _ hD hsub _ hC hs ⟨x,hx',hx⟩ ▸ hy
  exact fun hy => ⟨ha,C,hC,hs,hx,hy⟩

def isolated (R : Set (A × Ends)) (a : A) (x : Plane) (ε : ℝ) :=
  ∀ p, (a,p,p) ∈ R → (∀ z, (a,p,z) ∈ R → ∃ w, (a,x,w) ∈ R ∧ dist z w < ε) → (a,x,p) ∈ R

def limits (V : A × Plane → Plane) (B : Set A) (O : Set Plane) : Set (A × Ends) :=
  {w | w.1 ∈ B ∧ ∃ C, IsLimitCycle (field V w.1) C ∧ C ⊆ O ∧ w.2.1 ∈ C ∧ w.2.2 ∈ C}

theorem limit_iff (ho : IsOpen O) (hu : ∀ a ∈ B, Unique (field V a) O) :
    (a,x,y) ∈ limits V B O ↔ (a,x,y) ∈ pairs V B O ∧ ∃ ε > (0:ℝ), isolated (pairs V B O) a x ε := by
  constructor
  · rintro ⟨ha,C,⟨hC,U,hU,hsub,huniq⟩,hs,hx,hy⟩
    obtain ⟨ε,hε,ht⟩ := hC.isCompact.exists_thickening_subset_open hU hsub
    refine ⟨⟨ha,C,hC,hs,hx,hy⟩,ε,hε,?_⟩
    rintro p ⟨_,D,hD,hsub,hp,_⟩ hz
    have hs' : D ⊆ U := by
      intro z h
      obtain ⟨w,hw,hd⟩ := hz z ⟨ha,D,hD,hsub,hp,h⟩
      exact ht (Metric.mem_thickening_iff.mpr ⟨w,(pair_iff_mem ha (hu a ha) hC hs hx).mp hw,hd⟩)
    exact ⟨ha,C,hC,hs,hx,huniq D hD hs' ▸ hp⟩
  rintro ⟨⟨ha,C,hC,hs,hx,hy⟩,ε,hε,hi⟩
  refine ⟨ha,C,⟨hC,O ∩ Metric.thickening ε C,ho.inter Metric.isOpen_thickening,
    subset_inter hs (Metric.self_subset_thickening hε C),?_⟩,hs,hx,hy⟩
  intro D hD hsub
  obtain ⟨p,hp⟩ := hD.isConnected.nonempty
  have hs' := hsub.trans inter_subset_left
  have h := hi p ⟨ha,D,hD,hs',hp,hp⟩ fun z hz => by
    obtain ⟨w,hw,hd⟩ := Metric.mem_thickening_iff.mp (hsub ((pair_iff_mem ha (hu a ha) hD hs' hp).mp hz)).2
    exact ⟨w,⟨ha,C,hC,hs,hx,hw⟩,hd⟩
  exact hu a ha _ hD hs' _ hC hs ⟨p,hp,(pair_iff_mem ha (hu a ha) hC hs hx).mp h⟩

variable [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]

theorem named_isolation {R : Set (A × Ends)} (hR : Definable sourceAtoms R) :
    Definable sourceAtoms {u : A × Plane | ∃ ε > (0:ℝ), isolated R u.1 u.2 ε} := by
  let B := (A × Plane) × ℝ
  let z := DefMap.var (T := sourceAtoms) (X := (B × Plane) × Plane)
  let w := DefMap.var (T := sourceAtoms) (X := ((B × Plane) × Plane) × Plane)
  let p := DefMap.var (T := sourceAtoms) (X := B × Plane)
  let e := DefMap.var (T := sourceAtoms) (X := B)
  have hxw := (w.fst.fst.fst.fst.fst.pair (w.fst.fst.fst.fst.snd.pair w.snd)).test hR
  have hzw := dist_definable w.fst.snd w.snd w.fst.fst.fst.snd
  have hpz := (z.fst.fst.fst.fst.pair (z.fst.snd.pair z.snd)).test hR
  have hpp := (p.fst.fst.fst.pair (p.snd.pair p.snd)).test hR
  have hxp := (p.fst.fst.fst.pair (p.fst.fst.snd.pair p.snd)).test hR
  have hnear := (hpz.imp (hxw.inter hzw).ex).every
  exact ((e.snd.test Definable.positive).inter (hpp.imp (hnear.imp hxp)).every).ex

theorem named_limits (ho : IsOpen O) (hu : ∀ a ∈ B, Unique (field V a) O)
    (hp : Definable sourceAtoms (pairs V B O)) : Definable sourceAtoms (limits V B O) := by
  let p := DefMap.var (T := sourceAtoms) (X := A × Ends)
  convert hp.inter ((p.fst.pair p.snd.fst).test (named_isolation hp)) using 1
  exact Set.ext fun ⟨_,_,_⟩ => limit_iff ho hu

end Speissegger.Cycles
