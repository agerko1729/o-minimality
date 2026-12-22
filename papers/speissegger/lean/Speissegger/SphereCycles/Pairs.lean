module

public import Speissegger.SphereCycles.System

@[expose] public section

/-! # Uniform definability of spherical orbits and their isolated members -/

noncomputable section
open Set Dulac Hilbert16 Hilbert16.Interior.Bridge DulacOmin
namespace Speissegger.SphereCycles
open Sphere

set_option autoImplicit false

variable {A : Type} {V : A × Space → Space} {B : Set A}

def pairs (V : A × Space → Space) (B : Set A) :=
  {w : A × Pair | w.1 ∈ B ∧ ∃ C, Orbit (field V w.1) C ∧ w.2.1 ∈ C ∧ w.2.2 ∈ C}

def limits (V : A × Space → Space) (B : Set A) :=
  {w : A × Pair | w.1 ∈ B ∧ ∃ C, Limit (field V w.1) C ∧ w.2.1 ∈ C ∧ w.2.2 ∈ C}

def raisePair (w : (A × Space) × (Plane × Plane)) : A × Pair :=
  (w.1.1,paint w.1.2 w.2.1,paint w.1.2 w.2.2)

variable [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]

theorem raisePair_named : DefMap sourceAtoms univ (raisePair (A := A)) := by
  let p := DefMap.var (T := sourceAtoms) (X := (A × Space) × (Plane × Plane))
  exact p.fst.fst.pair ((paint_definable p.fst.snd p.snd.fst).pair (paint_definable p.fst.snd p.snd.snd))

namespace System

variable (h : System V B)
include h

theorem detection : Cycles.Detection (projected B V) (B ×ˢ globe) univ :=
  h.charts.detection (surface_definable h.base) .full isOpen_univ

theorem scalar : Cycles.ScalarDetection (projected B V) (B ×ˢ globe) univ :=
  Cycles.scalar_detection h.detection (h.charts.access (surface_definable h.base) .full) isOpen_univ
    (fun a _ => Cycles.represents_global (h.charts.regular a))
    (fun a _ => Cycles.unique_global (h.charts.regular a).locallyLipschitz)

theorem pairs_eq : pairs V B = raisePair '' Cycles.pairs (projected B V) (B ×ˢ globe) univ := by
  refine Subset.antisymm ?_ ?_
  · rintro ⟨a,x,y⟩ ⟨ha,C,hC,hx,hy⟩
    obtain ⟨n,hn,hp⟩ := hC.thin.miss
    have hd : IsPeriodicOrbit (Frechet.field (projected B V) (a,n)) (read n '' C) := by
      rw [eq ha hn]; exact hC.read hn hp
    refine ⟨((a,n),read n x,read n y),
      ⟨⟨ha,hn⟩,_,hd,subset_univ _,mem_image_of_mem _ hx,mem_image_of_mem _ hy⟩,?_⟩
    simp only [raisePair,paint_read hn (hC.visible hp hx),paint_read hn (hC.visible hp hy)]
  rintro _ ⟨⟨⟨a,n⟩,x,y⟩,⟨⟨ha,hn⟩,C,hC,_,hx,hy⟩,rfl⟩
  have hd : IsPeriodicOrbit (chartField n (field V a)) C := by rw [← eq ha hn]; exact hC
  exact ⟨ha,_,paint_orbit (h.tangent a ha) hn hd,mem_image_of_mem _ hx,mem_image_of_mem _ hy⟩

theorem limits_eq : limits V B = raisePair '' Cycles.limits (projected B V) (B ×ˢ globe) univ := by
  refine Subset.antisymm ?_ ?_
  · rintro ⟨a,x,y⟩ ⟨ha,C,hC,hx,hy⟩
    obtain ⟨n,hn,hp⟩ := hC.1.thin.miss
    have hd : IsLimitCycle (Frechet.field (projected B V) (a,n)) (read n '' C) := by
      rw [eq ha hn]; exact hC.read (h.tangent a ha) hn hp
    refine ⟨((a,n),read n x,read n y),
      ⟨⟨ha,hn⟩,_,hd,subset_univ _,mem_image_of_mem _ hx,mem_image_of_mem _ hy⟩,?_⟩
    simp only [raisePair,paint_read hn (hC.1.visible hp hx),paint_read hn (hC.1.visible hp hy)]
  rintro _ ⟨⟨⟨a,n⟩,x,y⟩,⟨⟨ha,hn⟩,C,hC,_,hx,hy⟩,rfl⟩
  have hd : IsLimitCycle (chartField n (field V a)) C := by rw [← eq ha hn]; exact hC
  exact ⟨ha,_,paint_limit (h.tangent a ha) hn hd,mem_image_of_mem _ hx,mem_image_of_mem _ hy⟩

theorem periodic : Definable sourceAtoms (pairs V B) := by
  rw [h.pairs_eq]
  exact (raisePair_named.restrict h.detection.periodic (subset_univ _)).image

theorem isolated : Definable sourceAtoms (limits V B) := by
  rw [h.limits_eq]
  exact (raisePair_named.restrict h.detection.isolated (subset_univ _)).image

theorem fixed_frames {S : Set (A × Space)} (hs : Definable sourceAtoms S) :
    ∃ F : Finset Space, (↑F : Set Space) ⊆ globe ∧
      ∀ a ∈ B, Thin (sliceAt S a) → ∀ C, Orbit (field V a) C → ∃ n ∈ F, pole n ∉ C ∪ sliceAt S a := by
  let U := {w : (A × Space) × Space | (w.1.1,w.1.2,w.2) ∈ pairs V B ∨ (w.1.1,w.2) ∈ S}
  let q := DefMap.var (T := sourceAtoms) (X := (A × Space) × Space)
  have hd : Definable sourceAtoms U :=
    ((q.fst.fst.pair (q.fst.snd.pair q.snd)).test h.periodic).union ((q.fst.fst.pair q.snd).test hs)
  obtain ⟨F,hF,hf⟩ := finite_frames source_tests hd
  refine ⟨F,hF,fun a ha ht C hC => ?_⟩
  obtain ⟨x,hx⟩ := hC.1.isConnected.nonempty
  have he : sliceAt U (a,x) = C ∪ sliceAt S a := by
    apply Set.ext
    intro z
    refine or_congr ?_ Iff.rfl
    constructor
    · rintro ⟨_,D,hD,hx',hz⟩
      exact hD.unique hC ⟨x,hx',hx⟩ (h.regular ha) ▸ hz
    exact fun hz => ⟨ha,C,hC,hx,hz⟩
  have hh := hf (a,x)
  rw [he] at hh
  exact hh (hC.thin.union hC.1.isCompact.isClosed ht)

theorem frames : ∃ F : Finset Space, (↑F : Set Space) ⊆ globe ∧
    ∀ a ∈ B, ∀ C, Orbit (field V a) C → ∃ n ∈ F, pole n ∉ C := by
  obtain ⟨F,hF,hf⟩ := h.fixed_frames (S := ∅) .empty
  refine ⟨F,hF,fun a ha C hC => ?_⟩
  have ht : Thin (sliceAt (∅ : Set (A × Space)) a) := by simp [Thin,sliceAt]
  obtain ⟨n,hn,hp⟩ := hf a ha ht C hC
  exact ⟨n,hn,fun hh => hp (.inl hh)⟩

end System
end Speissegger.SphereCycles
