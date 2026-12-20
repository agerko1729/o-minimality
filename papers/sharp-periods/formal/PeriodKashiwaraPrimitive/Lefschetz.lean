module

public import PeriodKashiwaraPrimitive.Primitive

@[expose] public section

/-!
# Primitive Lefschetz decomposition on each of the two weight grades
-/

noncomputable section

namespace SharpPeriods.KashiwaraPrimitive

open Function Set Module
open MixedSubobjects (System Maps ofMixed)
open DeligneGeometry (Mixed)
open scoped Classical ComplexOrder
set_option autoImplicit false
variable {V : Type} [AddCommGroup V] [Module ℂ V] (H : System V) (A B : Submodule ℂ V)
  (c : ℤ) (N : End ℂ V) (j : ℕ)


def image := (layer H B (c+j+2)).map N

structure Lefschetz : Prop where
  injective : ∀ (q : ℕ) x,x∈layer H B (c+q) → (N^q) x∈A⊔H.M (c-q-1) → x∈A⊔H.M (c+q-1)
  surjective : ∀ (q : ℕ) x,x∈layer H B (c-q) → ∃ y∈layer H B (c+q),(N^q) y-x∈A⊔H.M (c-q-1)

namespace Data
variable {H A B N c} (t : Data H A B N)
include t
theorem transport {m : ℤ} (q : ℕ) : MapsTo (N^q) (layer H B m) (layer H B (m-2*q)) :=
  fun _ v => ⟨KashiwaraGlue.stable_power t.stable' _ v.1,(t.power _).weight _ v.2⟩

theorem descend {m : ℤ} (q : ℕ) : MapsTo (N^q) (below H A B m) (below H A B (m-2*q)) := by
  rintro x ⟨u,v⟩
  refine ⟨t.transport _ u,?_⟩
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp v
  rw [map_add,show m-2*(q:ℤ)-1=m-1-2*q by omega]
  exact Submodule.add_mem_sup (KashiwaraGlue.stable_power t.stable _ ha) ((t.power _).weight _ hb)

theorem inside : image H B c N j ≤ layer H B (c+j) := by
  rintro _ ⟨v,a,rfl⟩
  simpa using t.transport 1 a

variable (u : Lefschetz H A B c N)
include u
theorem decomposition : primitive H A B c N j ⊔ image H B c N j = layer H B (c+j) := by
  refine le_antisymm (sup_le inf_le_left (t.inside _)) ?_
  intro x a
  have m := t.transport (j+1) a
  rw [show c+j-2*↑(j+1)=c-↑(j+2) by omega] at m
  obtain ⟨y,b,w⟩ := u.surjective (j+2) _ m
  rw [show c+↑(j+2)=c+j+2 by omega] at b
  have f : N y∈image H B c N j := ⟨y,b,rfl⟩
  refine Submodule.mem_sup.mpr ⟨x-N y,⟨(layer H B (c+j)).sub_mem a (t.inside _ f),?_⟩,N y,f,sub_add_cancel _ _⟩
  change (N^(j+1)) (x-N y)∈A⊔H.M (c-j-3)
  rw [map_sub,← End.mul_apply,← pow_succ,show c-j-3=c-↑(j+2)-1 by omega,← neg_sub ((N^(j+1+1)) y) ((N^(j+1)) x)]
  exact Submodule.neg_mem _ w

theorem separate : primitive H A B c N j⊓image H B c N j≤below H A B (c+j) := by
  rintro _ ⟨e,y,b,rfl⟩
  have w : (N^(j+1)) (N y)∈A⊔H.M (c-j-3) := e.2
  rw [← End.mul_apply,← pow_succ,show c-j-3=c-↑(j+2)-1 by omega] at w
  rw [show c+j+2=c+↑(j+2) by omega] at b
  have f : y∈below H A B (c+↑(j+2)) := ⟨b,u.injective (j+2) _ b w⟩
  have g := t.descend 1 f
  rw [show c+↑(j+2)-2*↑(1:ℕ)=c+j by omega,pow_one] at g
  exact g

theorem filtered (s : Bool) (p : ℤ) :
    H.F s p⊓layer H B (c+j)=H.F s p⊓primitive H A B c N j ⊔ (H.F s (p+1)⊓layer H B (c+j+2)).map N := by
  have w : H.Sub (layer H B (c+j+2)) := t.high.inf (H.weight_sub _)
  rw [← t.decomposition j u,image,(t.primitive_sub c j).distrib s p (t.log.map w),
    t.log.strict s (p+1) w,add_sub_cancel_right]
end Data


end SharpPeriods.KashiwaraPrimitive
