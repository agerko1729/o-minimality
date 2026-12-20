module

public import PeriodMixedSubobjects.Strict

@[expose] public section

/-!
# Exactness for substructures of a mixed complex Hodge system
-/

noncomputable section

namespace SharpPeriods.MixedSubobjects

open Set Function Module
open Deligne (Flags)
open DeligneGeometry (Opposed)
open KashiwaraGlue (Bounded Flag)
open scoped Classical
set_option autoImplicit false

variable {V E : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup E] [Module ℂ E]



open DeligneGeometry (Mixed)
def ofMixed {L : Set V} (Z : Mixed L) : System V :=
  ⟨Z.flags,Z.W,⟨Z.up,Z.bounds.1,Z.bounds.2⟩,Z.opposed⟩

theorem finite {L : Set V} (Z : Mixed L) : (ofMixed Z).X.Finite := Deligne.Conjugation.finite (hf := Z.down) Z.ends

theorem mixed {L : Set V} {K : Set E} {Z : Mixed L} {Z' : Mixed K} {f : V →ₗ[ℂ] E} (a : Z.Maps Z' f) :
    Maps (ofMixed Z) (ofMixed Z') f 0 := by
  refine ⟨fun k => ?_,fun s p => ?_⟩
  · rw [mul_zero,sub_zero];exact a.weight k
  rw [sub_zero];exact a.flags s p

open KashiwaraLimit (Lifts flags grade)

theorem quotient {H : System V} {A B : Submodule ℂ V} (a : H.Sub A) (b : H.Sub B) (e : A≤B) (k : ℤ) :
    Lifts H.X H.M A B k ∧ Opposed (flags H.X A B) (grade H.M A B) k :=
  ⟨KashiwaraLimit.restrict_lifts H.bounded.mono e a b H.bounded.last k,
    KashiwaraLimit.graded H.bounded.mono e a b H.bounded.last k⟩

structure Claims : Prop where
  projection : ∀ {V : Type} [AddCommGroup V] [Module ℂ V] (H : System V) (A : Submodule ℂ V),
    H.Sub A ↔ H.Stable A
  interval : ∀ {V : Type} [AddCommGroup V] [Module ℂ V] (H : System V) (A B : Submodule ℂ V),
    H.Sub A → H.Sub B → H.Sub (A⊓B) ∧ H.Sub (A⊔B) ∧
      (A≤B → ∀ k,Lifts H.X H.M A B k ∧ Opposed (flags H.X A B) (grade H.M A B) k)
  maps : ∀ {V E : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup E] [Module ℂ E]
    (H : System V) (J : System E) (f : V →ₗ[ℂ] E) (t : ℤ),Maps H J f t → H.X.Finite →
      ∀ A B,H.Sub A → J.Sub B → J.Sub (A.map f) ∧ H.Sub (B.comap f) ∧ ∀ k s p,
        (H.F s p⊓(H.M k⊓A)).map f=J.F s (p-t)⊓(J.M (k-2*t)⊓A.map f)
  retraction : ∀ {V : Type} [AddCommGroup V] [Module ℂ V] (H : System V),H.X.Finite →
    ∀ k,∃ a,H.Good k a ∧ ∀ v,a v∈H.M k

theorem verified : Claims :=
  ⟨System.sub_iff,fun _ _ _ a b => ⟨a.inf b,a.sup b,quotient a b⟩,
    fun _ _ _ _ h t _ _ a b => ⟨h.map a,h.comap b,h.joint t a⟩,System.retraction⟩


end SharpPeriods.MixedSubobjects
