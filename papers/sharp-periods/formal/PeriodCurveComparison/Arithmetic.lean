module

public import PeriodCurveComparison.Equations
public import PeriodMixed.Origin

@[expose] public section

/-!
# A rational matrix and its generic differential module
-/

noncomputable section

open Set Filter Function
open scoped Classical Topology Matrix

namespace SharpPeriods.CurveComparison

open Horizontal.Principal Descent SharpPeriods.Lattice
variable {s : Finset ℂ} {r : ℕ}

abbrev L := FunctionField 1

def lift : Polynomial ℂ →+* L := Polynomial.eval₂RingHom coefficients (Nil.pos 0)

def Represents (s : Finset ℂ) (f : ℂ → ℂ) (a : L) : Prop :=
  ∃ p q : Polynomial ℂ, (∀ z ∉ s, q.eval z ≠ 0 ∧ f z = p.eval z / q.eval z) ∧ a = lift p / lift q

def Represented (s : Finset ℂ) (A : ℂ → Mat r) (Y : Matrix (Fin r) (Fin r) L) : Prop :=
  ∀ i j, Represents s (fun z => A z i j) (Y i j)

/-- The standard row action at the generic point. Flatness is
automatic because the base has one coordinate. -/
def connection (Y : Matrix (Fin r) (Fin r) L) : Connection (ordinary (n := 1)) (Fin r → L) where
  op i := ordinary.row (fun _ => Y) i
  product i := ordinary.field_smul (fun _ => Y) i
  commute i j v := by rw [Subsingleton.elim i j]

theorem matrix (Y : Matrix (Fin r) (Fin r) L) :
    (connection Y).matrix (LinearEquiv.refl L _) = fun _ => Y :=
  funext fun i => funext fun j => ordinary.acts_standard (fun _ => Y) i j

def Nilpotent (s : Finset ℂ) (A : ℂ → Mat r) : Prop :=
  ∃ Y, Represented s A Y ∧ Mixed.Global (connection Y)

theorem Represents.regular {f : ℂ → ℂ} {a : L} (h : Represents s f a) : Regular s f :=
  let ⟨p,q,h,_⟩ := h; ⟨p,q,h⟩

theorem Regular.represents {f : ℂ → ℂ} (h : Regular s f) : ∃ a, Represents s f a :=
  let ⟨p,q,h⟩ := h; ⟨_,p,q,h,rfl⟩

theorem Nilpotent.regular {A : ℂ → Mat r} (h : Nilpotent s A) (i j : Fin r) :
    Regular s (fun z => A z i j) :=
  (h.choose_spec.1 i j).regular

end SharpPeriods.CurveComparison
