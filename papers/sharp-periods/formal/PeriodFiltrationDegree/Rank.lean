module

public import PeriodKashiwaraNumbers.Dimension

@[expose] public section

/-!
# Degree of a bounded sequence of filtration ranks
-/

noncomputable section

namespace SharpPeriods.FiltrationDegree

open Set Function
open scoped BigOperators Classical
set_option autoImplicit false
variable {f g h : ℤ → ℤ} {d e : ℤ}


def Ends (f : ℤ → ℤ) (d : ℤ) := (∃ a,∀ k≤a,f k=0) ∧ ∃ b,∀ k,b≤k → f k=d
def delta (f : ℤ → ℤ) (k : ℤ) := f k-f (k-1)
def degree (f : ℤ → ℤ) := ∑ᶠ k,k*delta f k

theorem Ends.sub (v : Ends f d) (w : Ends g e) : Ends (fun k => f k-g k) (d-e) := by
  obtain ⟨⟨a,p⟩,b,q⟩ := v
  obtain ⟨⟨u,j⟩,t,l⟩ := w
  exact ⟨⟨min a u,fun k hk => by dsimp;rw [p _ (by omega),j _ (by omega),sub_zero]⟩,
    max b t,fun k hk => by dsimp;rw [q _ (by omega),l _ (by omega)]⟩

theorem Ends.finite (v : Ends f 0) : HasFiniteSupport f := by
  obtain ⟨⟨a,p⟩,b,q⟩ := v
  apply (finite_Icc a b).subset
  intro k hk
  exact ⟨le_of_not_ge (fun u => hk (p k u)),le_of_not_ge (fun u => hk (q k u))⟩

theorem Ends.diff (v : Ends f d) : Ends (delta f) 0 := by
  obtain ⟨⟨a,p⟩,b,q⟩ := v
  exact ⟨⟨a,fun k hk => by rw [delta,p _ hk,p _ (by omega),sub_self]⟩,
    b+1,fun k hk => by rw [delta,q _ (by omega),q _ (by omega),sub_self]⟩

theorem Ends.dominate (v : Ends f 0) (w : ∀ k,f k=0 → g k=0) : Ends g 0 := by
  obtain ⟨⟨a,p⟩,b,q⟩ := v
  exact ⟨⟨a,fun k hk => w k (p k hk)⟩,b,fun k hk => w k (q k hk)⟩

theorem Ends.mul (v : Ends f 0) (q : ℤ → ℤ) : Ends (fun k => q k*f k) 0 :=
  v.dominate (fun k t => by rw [t,mul_zero])

theorem Ends.previous (v : Ends f d) : Ends (fun k => f (k-1)) d := by
  obtain ⟨⟨a,p⟩,b,q⟩ := v
  exact ⟨⟨a,fun k hk => p _ (by omega)⟩,b+1,fun k hk => q _ (by omega)⟩

theorem Ends.strict (v : Ends f 0) (p : ∀ k,0≤f k) (x : finsum f≤0) (k : ℤ) : f k=0 :=
  le_antisymm ((single_le_finsum k v.finite p).trans x) (p k)


end SharpPeriods.FiltrationDegree
