module

public import PeriodRelativeBettiComplex.Rows
public import PeriodDiagram.Total

@[expose] public section

/-!
# The finite relative diagram of a map between simplicial objects
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Hyperdescent.Pair

open scoped BigOperators

open CategoryTheory

/-- Ambient and relative columns use positions starting at zero.
Position n uses the scheme with n+1 vertices. -/
inductive Column
  | a : ℕ → Column
  | b : ℕ → Column
  deriving DecidableEq

namespace Column

def index : Column → ℕ
  | a i => i
  | b i => i

def level : Column → ℕ
  | a i => i
  | b i => i+1

def count : Column → Column → ℕ
  | a i,a j => if j = i+1 then i+2 else 0
  | b i,b j => if j = i+1 then i+2 else 0
  | a i,b j => if j = i then 1 else 0
  | b _,a _ => 0

abbrev Edge (i j : Column) := Fin (count i j)

def weight : ∀ i j, Edge i j → ℂ
  | a _,a _,t => sign t.val
  | b _,b _,t => -sign t.val
  | a _,b _,_ => 1
  | b _,a _,_ => 0

theorem order (i j : Column) (e : Edge i j) : level j = level i+1 := by
  have h := e.isLt
  cases i <;> cases j <;> simp only [count,level] at * <;> (try split_ifs at h) <;> omega

end Column

variable (N : ℕ)

def slot : Fin (N+N) → Column := Fin.addCases (fun i => Column.a i.val) (fun i => Column.b i.val)

@[simp] theorem slot_a (i : Fin N) : slot N (i.castAdd N) = .a i.val := Fin.addCases_left _
@[simp] theorem slot_b (i : Fin N) : slot N (Fin.natAdd N i) = .b i.val := Fin.addCases_right _

theorem slot_le (i : Fin (N+N)) : (slot N i).index < N := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp only [slot_a,slot_b,Column.index,Fin.is_lt]

abbrev shape : Diagram.Shape where
  count := N+N
  level i := (slot N i).level
  edges i j := (slot N i).count (slot N j)
  weight i j := (slot N i).weight (slot N j)
  order i j := (slot N i).order (slot N j)

def node : ∀ c : Column, c.index < N → (shape N).Node
  | .a i,h => Fin.castAdd N ⟨i,h⟩
  | .b i,h => Fin.natAdd N ⟨i,h⟩

@[simp] theorem slot_node (c : Column) (h) : slot N (node N c h) = c := by
  cases c <;> simp only [node,slot_a,slot_b]

@[simp] theorem node_slot (i : Fin (N+N)) : node N (slot N i) (slot_le N i) = i := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · exact congrArg (fun v : {c : Column // c.index < N} => node N v.1 v.2)
      (Subtype.ext (slot_a N j) : (⟨_,slot_le N _⟩ : {c : Column // c.index < N}) = ⟨.a j.val,j.isLt⟩)
  exact congrArg (fun v : {c : Column // c.index < N} => node N v.1 v.2)
    (Subtype.ext (slot_b N j) : (⟨_,slot_le N _⟩ : {c : Column // c.index < N}) = ⟨.b j.val,j.isLt⟩)

theorem slot_inj : Function.Injective (slot N) := by
  intro i j h
  simpa only [node_slot] using congrArg (fun v : {c // c.index < N} => node N v.1 v.2)
    (Subtype.ext h : (⟨slot N i,slot_le N i⟩ : {c : Column // c.index < N}) = ⟨slot N j,slot_le N j⟩)

end SharpPeriods.Hyperdescent.Pair
