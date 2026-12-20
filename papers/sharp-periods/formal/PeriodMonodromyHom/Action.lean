module

public import PeriodMonodromyHom.Obstruction

@[expose] public section

/-!
# A unipotent action fixing polarized subquotients fixes all horizontal Hodge morphisms
-/

noncomputable section

namespace SharpPeriods.MonodromyHom

open Set Function Module
open scoped Classical
set_option autoImplicit false
variable {V U E : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup E] [Module ℂ E]

open DeligneGeometry (Mixed)
open MixedSubobjects (ofMixed)
open SchmidCoordinates (Frame)
open Hodge (Vec)
variable {L : Set V} {K : Set U} (M : Mixed L) (N : Mixed K)
  (g : V ≃ₗ[ℂ] V) (h : U ≃ₗ[ℂ] U)
def Grade (k : ℤ) := M.W k=M.W (k-1) ∨ ∃ (r : ℕ) (B : Frame (M.W (k-1)) (M.W k) r)
    (q : Vec r ≃ₗ[ℂ] Vec r),Induces B g q ∧
    ∀A,(ofMixed M).Sub A → MapsTo q (B.layer A) (B.layer A) → Split q (B.layer A)

variable {M N g h} {f : V →ₗ[ℂ] U}
theorem lowers (a : M.Maps N f) (b : M.Maps N (diff g h f)) (c : Fixed g h (diff g h f)) (k : ℤ)
    (m : Grade M g k) (n : Grade N h k) : MapsTo (diff g h f) (M.W k) (N.W (k-1)) := by
  rcases m with e|⟨_,Z,_,q,s⟩
  · rw [e];exact b.weight _
  rcases n with e|⟨_,Y,_,t,u⟩
  · rw [←e];exact b.weight _
  have w : Pairing (A:=M.W (k-1)) (B:=M.W k) (C:=N.W (k-1)) (D:=N.W k) (diff g h f) :=
    ⟨b.weight _,b.weight _⟩
  apply obstruction Z Y f q t ⟨a.weight _,a.weight _⟩ w c
  · rintro _ rfl
    rw [kernel Z Y _ w (b.strict _).2]
    exact s _ (MixedSubobjects.mixed b).kernel
  rintro _ rfl
  rw [image Z Y _ w (b.strict _).2]
  exact u _ (MixedSubobjects.mixed b).range

theorem zero (a : M.Maps N f) (u : ∀k,MapsTo f (M.W k) (N.W (k-1))) : f=0 := by
  obtain ⟨i,e⟩ := M.bounds.1
  obtain ⟨j,v⟩ := M.bounds.2
  have r (n : ℕ) : M.W (i+n)≤f.ker := by
    induction n with
    | zero => simp only [Nat.cast_zero,add_zero,e,bot_le]
    | succ n t =>
      intro x w
      have l := u _ w
      rw [show i+(n+1:ℕ)-1=i+n by omega] at l
      have s : f x∈N.W (i+n)⊓f.range := ⟨l,x,rfl⟩
      rw [←(a.strict _).2] at s
      obtain ⟨y,h,g⟩ := s
      exact g.symm.trans (t h)
  have t : M.W j≤f.ker := (M.up (show j ≤ i+(j-i).toNat by omega)).trans (r _)
  rw [v] at t
  exact LinearMap.ker_eq_top.mp (top_unique t)


end SharpPeriods.MonodromyHom
