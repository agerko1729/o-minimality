module

public import PeriodSaitoExact.Rational

@[expose] public section

/-!
# The induced mixed structure on a second rational lattice embedded in the first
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
open KashiwaraLimit (restrict)
variable (s : Hodge.Full L) (Y : Mixed K) (p : RationalMap f L K) (e : Injective f)
  (q : (ofMixed Y).Sub f.range)

def inside : Flags V := (Conjugation.lattice s).flags (pull f Y.F) (fun _ _ t => Submodule.comap_mono (Y.down t))

include p in
theorem inside_flag (u : Bool) (i : ℤ) : (inside f s Y).flag u i=(Y.flags.flag u i).comap f := by
  cases u
  · rfl
  exact p.bar_pull s Y.full _

include p e q in
theorem inside_opposed (i : ℤ) : Opposed (inside f s Y) (pull f Y.W) i := by
  constructor
  · intro u j x hx
    have m := (q i).spans u j (show f x∈f.range⊓Y.W i from ⟨⟨_,rfl⟩,hx⟩)
    obtain ⟨_,v,_,⟨⟨c,rfl⟩,hc⟩,d⟩ := Submodule.mem_sup.mp m
    obtain ⟨_,⟨h,⟨a,rfl⟩,ha⟩,_,⟨k,⟨b,rfl⟩,hb⟩,rfl⟩ := Submodule.mem_sup.mp v
    rw [←map_add,←map_add] at d
    rw [←e d,inside_flag f s Y p,inside_flag f s Y p]
    exact Submodule.add_mem_sup (Submodule.add_mem_sup ⟨h,ha⟩ ⟨k,hb⟩) hc
  intro u j x hx y hy g
  rw [inside_flag f s Y p] at hx hy
  exact (Y.opposed i).disjoint u j (f x) hx (f y) hy (by rw [←map_add];exact g)

def substructure : Mixed L where
  full := s
  W := pull f Y.W
  F := pull f Y.F
  up _ _ a := Submodule.comap_mono (Y.up a)
  down _ _ a := Submodule.comap_mono (Y.down a)
  bounds := by
    have j := MonodromyDegree.bounded_comap f e (ofMixed Y).bounded
    exact ⟨j.first,j.last⟩
  ends := by
    obtain ⟨⟨a,h⟩,b,j⟩ := Y.ends
    exact ⟨⟨a,by simp [pull,h]⟩,b,by simp [pull,j,LinearMap.ker_eq_bot.mpr e]⟩
  rational i := p.pull s Y.full (Y.rational i)
  opposed := inside_opposed f s Y p e q


end SharpPeriods.SaitoExact
