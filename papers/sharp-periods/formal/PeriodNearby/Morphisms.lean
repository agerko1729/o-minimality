module

public import PeriodNearby.Lattice

@[expose] public section

/-!
# Stable subobjects and quotient differential modules
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Nearby

open scoped BigOperators

open SharpPeriods.Lattice Submodule Function

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  {N : Type*} [AddCommGroup N] [Module R N]

structure Morphism (E : EulerOp R M) (D : EulerOp R N) (f : M →ₗ[R] N) : Prop where
  t : E.t = D.t
  scalar : E.constants = D.constants
  op : ∀ x, f (E.op x) = D.op (f x)

namespace Morphism
variable {E : EulerOp R M} {D : EulerOp R N} {f : M →ₗ[R] N} (h : Morphism E D f)
include h

theorem step (a : ℚ) (x : M) : f (E.step a x) = D.step a (f x) := by
  rw [EulerOp.apply_step,EulerOp.apply_step,map_sub,h.op,map_smul,h.scalar]

theorem run (q : List ℚ) (x : M) : f (E.run q x) = D.run q (f x) := by
  induction q generalizing x with
  | nil => rfl
  | cons a q ih => rw [EulerOp.run,EulerOp.run,AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,ih,h.step]

theorem image {P : Submodule R M} {q : List ℚ} (hp : E.Tame P q) : D.Tame (P.map f) q := by
  constructor
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨_,hp.stable hx,h.op x⟩
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨y,hy,he⟩ := hp.factors hx
    change E.t • y = E.run q x at he
    refine ⟨f y,⟨y,hy,rfl⟩,?_⟩
    change D.t • f y = D.run q (f x)
    rw [← h.t,← map_smul,he,h.run]

theorem quotient (hf : Surjective f) (he : Regular E) : Regular D := by
  obtain ⟨P,q,hP,hfull,ht⟩ := he
  refine ⟨P.map f,q,hP.map f,?_,h.image ht⟩
  rintro y
  obtain ⟨x,rfl⟩ := hf y
  obtain ⟨k,hk⟩ := hfull x
  exact ⟨k,_,hk,by rw [map_smul,h.t]⟩

theorem inverse {P : Submodule R N} {q : List ℚ} (hp : D.Tame P q)
    (hm : Surjective (fun x : M => E.t • x)) (hn : Injective (fun y : N => D.t • y)) :
    E.Tame (P.comap f) q := by
  constructor
  · intro x hx
    change f (E.op x) ∈ P
    rw [h.op]
    exact hp.stable hx
  · intro x hx
    obtain ⟨w,hw⟩ := hm (E.run q x)
    obtain ⟨y,hy,he⟩ := hp.factors hx
    have hh : f w = y := hn (by
      change D.t • f w = D.t • y
      change E.t • w = E.run q x at hw
      rw [← h.t,← map_smul,hw,h.run,h.t]
      exact he.symm)
    exact ⟨w,show f w ∈ P from hh.symm ▸ hy,hw⟩

theorem subobject [IsNoetherianRing R] (hf : Injective f)
    (hm : Surjective (fun x : M => E.t • x)) (hn : Injective (fun y : N => D.t • y))
    (hd : Regular D) : Regular E := by
  obtain ⟨P,q,hP,hfull,ht⟩ := hd
  refine ⟨P.comap f,q,fg_of_fg_map_injective _ hf (hP.of_le (map_comap_le _ _)),?_,h.inverse ht hm hn⟩
  intro x
  obtain ⟨k,hk⟩ := hfull (f x)
  exact ⟨k,by change f (E.t ^ k • x) ∈ P; rwa [map_smul,h.t]⟩

end Morphism

end SharpPeriods.Nearby
