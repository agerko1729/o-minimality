module

public import PeriodSaitoNearby.Transport

@[expose] public section

/-!
# Agreement and strictness over the original rational field
-/

noncomputable section

namespace SharpPeriods.SaitoNearby

open Set Function Module
open KashiwaraGlue (Flag openStar openShriek)
open AdmissibleScalars (Expansion Respects extend)
open KashiwaraWeights (steps Chain)
open RelativeMonodromy (Relative)
open scoped Classical
set_option autoImplicit false

variable {K V L E : Type} [Field K] [Field L] [AddCommGroup V] [Module K V] [AddCommGroup E] [Module L E]
  {l : ℕ} {c : Fin l → ℤ} {W : Fin (l+1) → Submodule K V} {U : Fin (l+1) → Submodule L E}
  {A : End K V} {B : End L E} {M : Flag K V} {P : Flag L E} {f : V →+ E}


def Matches (f : V →+ E) (X : Submodule K V) (Y : Submodule L E) :=
  Y=AdmissibleScalars.extend (L:=L) f X ∧ ∀ x,f x∈Y ↔ x∈X

structure Agreement (A : End K V) (B : End L E) (W M : Flag K V) (U P : Flag L E) (f : V →+ E) : Prop where
  direct : ∀ k,Matches f (openStar A W M k) (openStar B U P k)
  zero : ∀ k,Matches f (openShriek A W M k) (openShriek B U P k)
  image : ∀ k,Matches f (openStar A W M k⊓A.range) (openStar B U P k⊓B.range)
  strict : ∀ k,(openShriek A W M k).map A=openStar A W M k⊓A.range

theorem sends_range (t : Respects A B W U f) : MapsTo f A.range B.range := by
  rintro x ⟨y,rfl⟩
  exact ⟨f y,t.operator y⟩

variable (w : Chain W c) (u : Chain U c) (m : Relative A W c M) (p : Relative B U c P)
  (f' : Expansion A B W U f)
include w u m p f'
theorem agrees (a : ∀ k,(openShriek B (steps U c) P k).map B=openStar B (steps U c) P k⊓B.range) :
    Agreement A B (steps W c) M (steps U c) P f := by
  have s := sends_open w u m p f'.forward
  have t (g : E →+ V) (h : Respects B A U W g) := sends_open u w p m h
  have im (k : ℤ) : Matches f (openStar A (steps W c) M k⊓A.range) (openStar B (steps U c) P k⊓B.range) :=
    f'.subspaces (openStar A (steps W c) M k⊓A.range) (openStar B (steps U c) P k⊓B.range) (fun _ b => ⟨(s k).1 b.1,sends_range f'.forward b.2⟩)
      (fun g h _ b => ⟨(t g h k).1 b.1,sends_range h b.2⟩)
  refine ⟨fun k => f'.subspaces _ _ (s k).1 (fun g h => (t g h k).1),
    fun k => f'.subspaces _ _ (s k).2 (fun g h => (t g h k).2),im,fun k => ?_⟩
  apply le_antisymm
  · rintro x ⟨v,b,rfl⟩
    apply ((im k).2 _).mp
    rw [← a]
    exact ⟨f v,(s k).2 b,f'.forward.operator _⟩
  intro y b
  obtain ⟨g,h,r⟩ := f'.retract
  obtain ⟨x,hx,e⟩ := (a k).ge (((im k).2 y).mpr b)
  exact ⟨g x,(t g h k).2 hx,by rw [h.operator,e,r]⟩


end SharpPeriods.SaitoNearby
