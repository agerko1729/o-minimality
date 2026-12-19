module

public import PeriodCoherent.Shift

@[expose] public section

/-!
# Finiteness reduces to free twists using only finitely many syzygies
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Coherent

open scoped BigOperators

open Finset Koszul Submodule

variable {ι A : Type*} [Fintype ι] [LinearOrder ι] [CommRing A] [IsNoetherianRing A]
  (c : ℤ) (free : ∀ j (d : Fin j → ℤ), (twist ι A d).bounded c 0)

include free in
theorem finite_steps (m n : ℕ) (hn : Fintype.card ι < n+m)
    (j : ℕ) (W : Pieces ι A (Free ι A j)) (h : W.Generated) : W.bounded c n := by
  induction m generalizing n j with
  | zero => exact W.vacuous c (by omega)
  | succ m ih =>
    obtain ⟨r,d,f,hf⟩ := h
    exact W.shift c d f hf (free r d) (ih (n+1) (by omega) r _ (syzygies d f))

include free in
theorem of_free {M : Type*} [AddCommGroup M] [Module A M] [Module (Poly ι A) M]
    [IsScalarTower A (Poly ι A) M] (W : Pieces ι A M) (h : W.Generated) : W.bounded c 0 := by
  obtain ⟨j,d,f,hf⟩ := h
  exact W.shift c d f hf (free j d) (finite_steps c free (Fintype.card ι) 1 (by omega) _ _ (syzygies d f))

end SharpPeriods.Coherent
