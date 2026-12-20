module

public import PeriodMarkedLattice.Block
public import PeriodMarkedLattice.Strict
public import PeriodMarkedDisc

@[expose] public section

/-!
# Canonical extension of mixed logarithmic systems arising from units
-/

noncomputable section

namespace SharpPeriods.MarkedLattice

open Set Function Filter BoundaryLattice BoundaryPull CurveTest CurveTest.DiscGerm
open SharpPeriods.Lattice (Row)
open scoped Topology Classical CurveTest CurveTest.DiscGerm
set_option autoImplicit false

variable {r l m n : ℕ}


open MarkedDisc (Parts Data)
variable (u : Fin n → Fin m → Kˣ)

def eulerMatrix : Sq K (m+n) :=
  block (fun i j => euler.op (u i j:K)/(u i j:K))

def hol {f : Data n m} (p : Parts f) : Sq O (m+n) :=
  block (fun i j => (p i j).coefficient)

theorem origin {f : Data n m} (p : Parts f) :
    (hol p).map HolomorphicGerm.origin=block p.order := by
  rw [hol,block_map]
  exact congrArg block (funext fun i => funext fun j => (p i j).residue)

variable {f : Data n m} (p : Parts f) (e : ∀ i j,Rep (u i j:K) (f i j))

include e in
theorem matrix : (hol p).map inc=eulerMatrix u := by
  rw [hol,block_map]
  exact congrArg block (funext fun i => funext fun j => ((p i j).agrees (e i j) (u i j).ne_zero).symm)

structure Result (A : Sq K (m+n)) : Prop where
  canonical : ∀ Q,Nil A Q ↔ Q=standard (m+n)
  strict : Strict (standard (m+n)) (H K m n) (W K m n)
  covered : Covered A (H K m n) (W K m n)
  analytic : ∀ q : Change,Check q A (H K m n) (W K m n)

include p e in
theorem result : Result (eulerMatrix u) := by
  have h := criterion (hodge m n) (weights m n) (flags K m n) (hol p)
    (show IsNilpotent ((hol p).map HolomorphicGerm.origin) by rw [origin];exact block_nil _)
  rw [matrix u p e] at h
  exact ⟨fun _ => ⟨fun h' => h'.same h.1,fun k => k ▸ h.1⟩,h.2.1,h.2.2.1,h.2.2.2⟩

theorem units : Result (eulerMatrix u) := by
  let f : Data n m := fun i j => fn (u i j:K)
  have a (i j) : Rep (u i j:K) (f i j) := fn_rep _
  let q : Parts f := fun i j => Classical.choice (MarkedDisc.factor (a i j).meromorphic
    ((a i j).ne (u i j).ne_zero))
  exact result u q a


end SharpPeriods.MarkedLattice
