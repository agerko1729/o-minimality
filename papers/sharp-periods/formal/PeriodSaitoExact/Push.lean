module

public import PeriodSaitoExact.Rational

@[expose] public section

/-!
# The induced mixed structure on a rational quotient with its own lattice
-/

noncomputable section

namespace SharpPeriods.SaitoExact

open Set Function Module DeligneGeometry
open KashiwaraGlue (Flag Relative Bounded)
open KashiwaraNumbers (dim)
open MonodromyDegree (Inherits)
open FiltrationDegree (rank weight reverse degree Ends mono equality bounded)
open MixedSubobjects (ofMixed)
open RationalHodge (Rational fractions)
open scoped Classical
set_option autoImplicit false
variable {V E : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup E] [Module ℂ E]
variable {L : Set V} {K : Set E} (f : V →ₗ[ℂ] E)


open Deligne (Flags Conjugation)
variable (s : Hodge.Full K) (Y : Mixed L) (p : RationalMap f L K) (e : Surjective f)
  (q : (ofMixed Y).Sub f.ker)

def outside : Flags E := (Conjugation.lattice s).flags (push f Y.F) (fun _ _ t => Submodule.map_mono (Y.down t))

include p in
theorem outside_flag (u : Bool) (i : ℤ) : (outside f s Y).flag u i=(Y.flags.flag u i).map f := by
  cases u
  · rfl
  exact p.bar_push Y.full s _

theorem saturate (A : Submodule ℂ V) : (A.map f).comap f=f.ker⊔(⊤⊓A) := by
  rw [Submodule.comap_map_eq,top_inf_eq,sup_comm]

include p e q in
theorem outside_opposed (i : ℤ) : Opposed (outside f s Y) (push f Y.W) i := by
  constructor
  · rintro u j _ ⟨x,hx,rfl⟩
    rw [outside_flag f s Y p,outside_flag f s Y p]
    have h := (Y.opposed i).spans u j hx
    obtain ⟨_,v,c,hc,rfl⟩ := Submodule.mem_sup.mp h
    obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp v
    rw [map_add,map_add]
    exact Submodule.add_mem_sup (Submodule.add_mem_sup ⟨⟨a,ha.1,rfl⟩,⟨a,ha.2,rfl⟩⟩
      ⟨⟨b,hb.1,rfl⟩,⟨b,hb.2,rfl⟩⟩) ⟨c,hc,rfl⟩
  intro u j x hx y hy t
  obtain ⟨a,rfl⟩ := e x
  obtain ⟨b,rfl⟩ := e y
  rw [outside_flag f s Y p] at hx hy
  have h := (MixedSubobjects.quotient q (ofMixed Y).top le_top i).2
  have v (z : V) (A : Submodule ℂ V) : f z∈A.map f ↔ z∈f.ker⊔(⊤⊓A) := by rw [←saturate f];rfl
  rw [←map_add] at t
  exact (v _ _).mpr (h.disjoint u j a ⟨(v _ _).mp hx.1,(v _ _).mp hx.2⟩ b
    ⟨(v _ _).mp hy.1,(v _ _).mp hy.2⟩ ((v _ _).mp t))

def factor : Mixed K where
  full := s
  W := push f Y.W
  F := push f Y.F
  up _ _ a := Submodule.map_mono (Y.up a)
  down _ _ a := Submodule.map_mono (Y.down a)
  bounds := by
    have j := MonodromyDegree.bounded_map f e (ofMixed Y).bounded
    exact ⟨j.first,j.last⟩
  ends := by
    obtain ⟨⟨a,h⟩,b,j⟩ := Y.ends
    exact ⟨⟨a,by simp [push,h,LinearMap.range_eq_top.mpr e]⟩,b,by simp [push,j]⟩
  rational i := p.push (Y.rational i)
  opposed := outside_opposed f s Y p e q


end SharpPeriods.SaitoExact
