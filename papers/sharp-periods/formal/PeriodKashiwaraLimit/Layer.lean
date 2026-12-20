module

public import PeriodKashiwaraLimit.Preimage
public import PeriodKashiwaraLimit.Surjection

@[expose] public section

/-!
# Lifting through one step of the original weight filtration
-/

noncomputable section

namespace SharpPeriods.KashiwaraLimit

open Set Function DeligneGeometry
open Deligne (Flags)
open scoped Classical
set_option autoImplicit false

variable {V : Type} [AddCommGroup V] [Module ℂ V]


variable {X : Flags V} {M : ℤ → Submodule ℂ V} {N : Module.End ℂ V}
variable {L U : Submodule ℂ V} {c : ℤ}

structure Layer (X : Flags V) (M : ℤ → Submodule ℂ V) (N : Module.End ℂ V) (L U : Submodule ℂ V) (c : ℤ) : Prop where
  nested : L≤U
  mono : Monotone M
  first : ∃ a,M a=⊥
  last : ∃ a,M a=⊤
  move : Shift N M 2
  transverse : Horizontal X N
  small : MapsTo N L L
  large : MapsTo N U U
  lower : ∀ k,Opposed X (restrict M L) k
  upper : ∀ k,Opposed (flags X L U) (grade M L U) k
  inj : ∀ (r : ℕ) (k : ℤ),c+r≤k+1 → Reflects N (restrict M L) r k
  surj : Reaches N (grade M L U) c

/-- On the quotient U/L the two operations of inducing filtrations and
taking their intersection commute. -/
def Lifts (X : Flags V) (M : ℤ → Submodule ℂ V) (L U : Submodule ℂ V) (k : ℤ) :=
  ∀ s p,∀ x∈(flags X L U).flag s p ⊓ grade M L U k,
    ∃ y∈X.flag s p ⊓ restrict M U k,x-y∈L

theorem stable {L : Submodule ℂ V} (e : MapsTo N L L) (r : ℕ) : MapsTo (N^r) L L :=
  Shift.pow (M:=fun _ => L) (a:=0) (fun _ => e) r 0

namespace Layer
variable (h : Layer X M N L U c)

theorem after {k : ℤ} (e : M k=⊤) : Lifts X M L U k := by
  intro s p x hx
  obtain ⟨v,hv,y,hy,rfl⟩ := Submodule.mem_sup.mp hx.1
  exact ⟨y,⟨hy.2,hy.1,by rw [e];trivial⟩,by simpa using hv⟩

include h
theorem below (r : ℕ) {k : ℤ} (e : k+r≤c) (i : Lifts X M L U (k+2*r)) : Lifts X M L U k := by
  have a : Monotone (grade M L U) := fun _ _ t => sup_le_sup_left (inf_le_inf_left _ (h.mono t)) _
  obtain ⟨b,hb⟩ := h.first
  have small : grade M L U b≤L := by simp [grade,restrict,hb]
  intro s p x hx
  obtain ⟨y,hy,g⟩ := onto h.upper a (h.move.grade h.large h.small) (h.transverse.flags h.large h.small) r s p
    h.surj ⟨b,small⟩ k e hx
  obtain ⟨v,hv,t⟩ := i s (p+r) _ hy
  have m := (h.move.restrict h.large).pow r _ hv.2
  have u := h.transverse.pow s r _ hv.1
  rw [add_sub_cancel_right] at m u
  refine ⟨(N^r) v,⟨u,m⟩,?_⟩
  have f := stable h.small r t
  rw [map_sub] at f
  simpa only [sub_add_sub_cancel] using L.add_mem g f
end Layer


end SharpPeriods.KashiwaraLimit
