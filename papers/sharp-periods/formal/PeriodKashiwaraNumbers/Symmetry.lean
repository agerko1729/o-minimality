module

public import PeriodKashiwaraNumbers.Lefschetz

@[expose] public section

/-!
# Symmetry of Hodge numbers about the original weight
-/

noncomputable section

namespace SharpPeriods.KashiwaraNumbers

open Set Function DeligneGeometry
open Deligne (Flags)
open scoped Classical
set_option autoImplicit false

variable {V : Type} [AddCommGroup V] [Module ℂ V]
open KashiwaraLimit (Shift Horizontal grade restrict flags)
open Module (finrank)
variable [FiniteDimensional ℂ V]

variable {X : Flags V} {M : ℤ → Submodule ℂ V} {N : Module.End ℂ V}
variable (a : Monotone M)
variable {t : ℤ} (w : Shift N M 2) (f : Horizontal X N)
  (b : ∀ k,Opposed X M k)

def Symmetric (X : Flags V) (L U : Submodule ℂ V) (t : ℤ) :=
  ∀ s p,jump L U (X.flag s p)+jump L U (X.flag (!s) (t+1-p))=dim U-dim L

variable (g : Lefschetz N M t)
include a w f b g
theorem opposite (r : ℕ) (s : Bool) (p : ℤ) :
    value X M s (t+r) p + value X M (!s) (t-r) (t+1-p)=dim (M (t+r))-dim (M (t+r-1)) ∧
    value X M s (t-r) p + value X M (!s) (t+r) (t+1-p)=dim (M (t-r))-dim (M (t-r-1)) := by
  constructor
  · rw [← reflection a w f b g,show t+1-p+(r:ℤ)=t+r+1-p by omega]
    exact opposed a _ (b _) s p
  rw [show t+1-p=(t-r+1-p)+(r:ℤ) by omega,reflection a w f b g]
  exact opposed a _ (b _) s p

theorem interval (r : ℕ) : Symmetric X (M (t-r-1)) (M (t+r)) t := by
  intro s p
  induction r with
  | zero => simpa only [Nat.cast_zero,sub_zero,add_zero,value] using opposed a t (b t) s p
  | succ r ih =>
    obtain ⟨v,u⟩ := opposite a w f b g (r+1) s p
    simp only [value,jump,Nat.cast_succ] at ih v u ⊢
    rw [show t+((r:ℤ)+1)-1=t+r by omega] at v u
    rw [sub_add_eq_sub_sub] at v u ⊢
    omega

theorem symmetry {L U : Submodule ℂ V} (first : ∃ i,∀ j ≤ i,M j=L) (last : ∃ i,∀ j,i≤j → M j=U) :
    Symmetric X L U t := by
  obtain ⟨i,hi⟩ := first
  obtain ⟨j,hj⟩ := last
  let r := (max (j-t) (t-i)).toNat
  have x : t-(r:ℤ)-1 ≤ i := by dsimp [r];omega
  have y : j≤t+(r:ℤ) := by dsimp [r];omega
  rw [← hi _ x,← hj _ y]
  exact interval a w f b g r


end SharpPeriods.KashiwaraNumbers
