module

public import PeriodMonodromyHom.Grade

@[expose] public section

/-!
# The first nonconstant difference cannot act nontrivially on a polarized grade
-/

noncomputable section

namespace SharpPeriods.MonodromyHom

open Set Function Module
open scoped Classical
set_option autoImplicit false
variable {V U E : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup E] [Module ℂ E]

open SchmidCoordinates (Frame)
open Hodge (Vec)
variable {A B : Submodule ℂ V} {C D : Submodule ℂ U} {a b : ℕ}
  (Z : Frame A B a) (Y : Frame C D b) (f : V →ₗ[ℂ] U)
variable {g : V ≃ₗ[ℂ] V} {h : U ≃ₗ[ℂ] U} {q : Vec a ≃ₗ[ℂ] Vec a} {t : Vec b ≃ₗ[ℂ] Vec b}
  (m : Induces Z g q) (n : Induces Y h t)
local notation "P" => Pairing (A:=A) (B:=B) (C:=C) (D:=D)
include m n

theorem aligned (s : P f) (r : Fixed g h f) : Fixed q t (grade Z Y f) := by
  intro x
  have v := Z.mem x
  nth_rw 1 [←Z.right x]
  rw [←m.2 _ v,matches_grade Z Y f s (m.1 v),r,n.2 _ (s.2 v)]
  rfl

theorem equal (s : P f) (r : P (diff g h f)) : grade Z Y (diff g h f)=diff q t (grade Z Y f) := by
  apply LinearMap.ext
  intro x
  obtain ⟨z,rfl⟩ := q.surjective x
  have v := Z.mem z
  rw [evaluate]
  have j : q z=Z.q (g (Z.s z)) := by rw [m.2 _ v,Z.right]
  rw [j,matches_grade Z Y f s (m.1 v),matches_grade Z Y _ r (m.1 v),evaluate,map_sub,n.2 _ (s.2 v)]
  rfl

theorem obstruction (s : P f) (r : P (diff g h f)) (e : Fixed g h (diff g h f))
    (l : ∀ A, A=(grade Z Y (diff g h f)).ker → MapsTo q A A → Split q A)
    (u : ∀ A, A=(grade Z Y (diff g h f)).range → MapsTo t A A → Split t A) : MapsTo (diff g h f) B C := by
  let b := grade Z Y (diff g h f)
  have y := aligned Z Y _ m n r e
  have a : Split q b.ker := l _ rfl fun x w => by
    change b (q x)=0
    rw [show b (q x)=t (b x) from y x,show b x=0 from w,map_zero]
  have d : Split t b.range := u _ rfl fun x ⟨w,h'⟩ => ⟨q w,(y _).trans (congrArg t h')⟩
  have k : b=diff q t (grade Z Y f) := equal Z Y f m n s r
  have z : Inverse q t b := inverse y a d
  rw [k] at z
  have i : b=0 := k.trans (vanishes _ _ _ z)
  intro x h'
  apply (Y.ker _ (r.2 h')).mp
  exact (matches_grade Z Y _ r h').symm.trans (LinearMap.congr_fun i _)


end SharpPeriods.MonodromyHom
