module

public import PeriodRelativeBettiComplex.Object

@[expose] public section

/-!
# The alternating prism identity
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Hyperdescent

open scoped BigOperators

variable {A B C D : Complex}

/-- The terms off the two central diagonals cancel with the
boundary of the argument. The diagonal terms telescope. -/
theorem prism_sum (n : ℕ) (u : Fin (n+2) → Map B C) (v : Fin (n+1) → Map A B)
    (w : Fin n → Map D C) (z : Fin (n+1) → Map A D)
    (hl : ∀ i j : Fin n, i ≤ j → ∀ x, u i.castSucc.castSucc (v j.succ x) = w j (z i.castSucc x))
    (hr : ∀ i j : Fin n, i ≤ j → ∀ x, u j.succ.succ (v i.castSucc x) = w i (z j.succ x))
    (hm : ∀ i : Fin n, ∀ x, u i.succ.castSucc (v i.succ x) = u i.succ.castSucc (v i.castSucc x))
    (x : A.V) : alternating u (alternating v x) + alternating w (alternating z x) =
      u 0 (v 0 x) - u (Fin.last (n+1)) (v (Fin.last n) x) := by
  induction n with
  | zero =>
    rw [alternate_one v,alternate_zero w,add_zero,alternate_next u,alternate_one]
    rfl
  | succ n ih =>
    let a := fun j : Fin (n+2) => u j.succ
    let b := fun j : Fin (n+1) => v j.succ
    let c := fun j : Fin n => w j.succ
    let d := fun j : Fin (n+1) => z j.succ
    let e := fun j : Fin (n+1) => u j.succ.succ
    have hx := ih a b c d (fun i j h => hl i.succ j.succ (by simpa using h))
      (fun i j h => hr i.succ j.succ (by simpa using h)) (fun i => hm i.succ)
    have ha : alternating w (z 0 x) = u 0 (alternating b x) :=
      alternate_natural _ _ (fun i y => (hl 0 i (Fin.zero_le _) y).symm) x
    have hb : alternating e (v 0 x) = w 0 (alternating d x) :=
      alternate_natural _ _ (fun i => hr 0 i (Fin.zero_le _)) x
    have hc : a 0 (b 0 x) = a 0 (v 0 x) := hm 0 x
    have hd := alternate_next a (v 0 x)
    change alternating a (v 0 x) = a 0 (v 0 x) - alternating e (v 0 x) at hd
    rw [alternate_next v,alternate_next z,Map.sub,Map.sub,ha,alternate_next u,alternate_next u,
      alternate_next w]
    change u 0 (v 0 x) - alternating a (v 0 x) -
      (u 0 (alternating b x) - alternating a (alternating b x)) +
      (u 0 (alternating b x) - (w 0 (alternating d x) - alternating c (alternating d x))) =
      u 0 (v 0 x) - a (Fin.last (n+1)) (b (Fin.last n) x)
    rw [hd,hb,← hc]
    calc
      _ = u 0 (v 0 x) - a 0 (b 0 x) + (alternating a (alternating b x) + alternating c (alternating d x)) := by abel
      _ = _ := by rw [hx];abel

end SharpPeriods.Hyperdescent
