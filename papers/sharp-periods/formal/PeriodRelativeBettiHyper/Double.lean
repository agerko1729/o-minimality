module

public import PeriodRelativeBettiHyper.Shell
public import PeriodRelativeBettiHyper.Color

@[expose] public section

/-!
# The Čech diagram of a coskeleton transition
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Hyperdescent

open scoped BigOperators

open CategoryTheory Schemes Hypercover
open scoped Schemes

namespace Coskeleton

variable {N k n m : ℕ} (D : Truncated N) (hk : k+1 ≤ N)

abbrev Box (t n : ℕ) := Tuple (graph D hk n) t

def boxAct (t : ℕ) (u : Arrow m n) : C(Box D hk t n,Box D hk t m) where
  toFun z := ⟨(act D (prev hk) u z.1.1,fun i => act D hk u (z.1.2 i)),
    fun i => congrArg (act D (prev hk) u) (z.2 i)⟩
  continuous_toFun := by fun_prop

abbrev boxes (t : ℕ) : Simple where
  space n := TopCat.of (Box D hk t n)
  act := boxAct D hk t
  identity _ _ := rfl
  compose _ _ _ := rfl

def select {a b : ℕ} (u : Fin a → Fin b) : (boxes D hk b).obj.Hom (boxes D hk a).obj :=
  ⟨fun _ => Tuple.act _ u,fun _ _ _ => rfl⟩

abbrev square : Double where
  row t := (boxes D hk t).obj
  face _ j := select D hk j.succAbove
  law _ i j h _ z := Tuple.law _ i j h z

theorem columns (h : D.Bounded) (hc : D.Covers) (n) : ((square D hk).col n).Exact := across D hk n h hc

def endPoint (n : ℕ) : Box D hk 1 n ≃ₜ D.Match hk n where
  toFun z := z.1.2 0
  invFun x := ⟨(restrict D hk (Nat.le_succ k) x,fun _ => x),fun _ => rfl⟩
  left_inv z := Subtype.ext (Prod.ext (z.2 0).symm (funext fun j => congrArg z.1.2 (Subsingleton.elim _ j)))
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem rowZero : ((square D hk).row 0).Exact ↔ (object D (prev hk)).Exact :=
  Object.move (fun n => Tuple.empty (graph D hk n)) (fun _ _ _ => rfl)

theorem rowOne : ((square D hk).row 1).Exact ↔ (object D hk).Exact :=
  Object.move (endPoint D hk) (fun _ _ _ => rfl)

variable (a : ℕ)

def diagonal : ((square D hk).row 1).Hom ((square D hk).row (a+1)) := select D hk (fun _ => 0)

def first : ((square D hk).row (a+1)).Hom ((square D hk).row 1) := select D hk (fun _ => 0)

theorem first_diagonal (n) (x : Box D hk 1 n) :
    (first D hk a).app n ((diagonal D hk a).app n x) = x :=
  Subtype.ext (Prod.ext rfl (funext fun j => congrArg x.1.2 (Subsingleton.elim _ j)))

def collapse := (diagonal D hk a).comp (first D hk a)

end Coskeleton

end SharpPeriods.Hyperdescent
