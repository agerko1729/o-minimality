module

public import PeriodRelativeBettiResolve.Model
public import PeriodRelativeBettiCone.Scheme
public import PeriodHypercover.Augment

@[expose] public section

/-!
# The augmentations of all terms factor through the original scheme
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Hyperdescent.Pair

open scoped BigOperators

open CategoryTheory Schemes Hypercover
open scoped Schemes

variable {N : ℕ} {D E : Truncated N} (f : Hom E D) {X Y : Space} (p : D.X 0 ⟶ X)

def dest : ∀ i : Column, i.index < N → ((ladder f).atCol i ⟶ X)
  | .a i,h => D.toBase p (n := i+1) h
  | .b i,h => E.toBase (f.app 0 (Nat.zero_le N) ≫ p) (n := i+1) h

abbrev into (j : (shape N).Node) : (ladder f).term j ⟶ X := dest f p (slot N j) (slot_le N j)

theorem dest_comp (g : X ⟶ Y) (c : Column) (h : c.index < N) :
    dest f (p ≫ g) c h = dest f p c h ≫ g := by
  cases c with
  | a i => exact (Category.assoc (D.aug (n := i+1) h) p g).symm
  | b i =>
    have hi : i+1 ≤ N := h
    change E.aug hi ≫ f.app 0 _ ≫ p ≫ g = (E.aug hi ≫ f.app 0 _ ≫ p) ≫ g
    rw [Category.assoc,Category.assoc]

theorem dest_edge (i j : Column) (hi : i.index < N) (hj : j.index < N) (a : Column.Edge i j) :
    (ladder f).atEdge i j hj a ≫ dest f p i hi = dest f p j hj := by
  have e := Column.order i j a
  cases i <;> cases j
  case a.a i j =>
    change j = i+1 at e
    subst j
    exact D.map_toBase p hi hj _
  case b.b i j =>
    have h : j = i+1 := Nat.succ.inj e
    subst j
    exact E.map_toBase _ hi hj _
  case a.b i j =>
    have h : j = i := Nat.succ.inj e
    subst j
    have hn : i+1 ≤ N := hi
    change f.app (i+1) hn ≫ D.aug hn ≫ p = E.aug hn ≫ f.app 0 _ ≫ p
    rw [← Category.assoc,← f.aug,Category.assoc]
  case b.a => exact a.elim0

theorem into_arrow (i j : (shape N).Node) (a : (shape N).Edge i j) :
    (ladder f).arrow i j a ≫ into f p i = into f p j := dest_edge f p _ _ _ _ a

abbrev full := (ladder f).scheme

def projections : ∀ j, C((full f).X j,pointSpace X) := fun j => Coskeleton.functor (into f p j)

abbrev cover := fragment N (Coskeleton.map f)

def entry : ∀ i : Column, i.index < N → (pointSpace ((ladder f).atCol i) ≃ₜ (cover f).atCol i)
  | .a i,h => Coskeleton.original D le_rfl (n := i+1) h
  | .b i,h => Coskeleton.original E le_rfl (n := i+1) h

theorem entry_edge (i j : Column) (hi : i.index < N) (hj : j.index < N) (a : Column.Edge i j)
    (x : pointSpace ((ladder f).atCol j)) :
    entry f i hi (along ((ladder f).atEdge i j hj a) x) = ((cover f).atEdge i j hj a).hom (entry f j hj x) := by
  have e := Column.order i j a
  cases i <;> cases j
  case a.a i j =>
    change j = i+1 at e
    subst j
    exact (Coskeleton.original_act D le_rfl hi hj _ x).symm
  case b.b i j =>
    have h : j = i+1 := Nat.succ.inj e
    subst j
    exact (Coskeleton.original_act E le_rfl hi hj _ x).symm
  case a.b i j =>
    have h : j = i := Nat.succ.inj e
    subst j
    exact (Coskeleton.read_map f hi x).symm
  case b.a => exact a.elim0

def model : Model (full f) (system N (Coskeleton.map f)) :=
  ⟨fun j => entry f _ (slot_le N j),fun i j a => entry_edge f _ _ (slot_le N i) (slot_le N j) a⟩

end SharpPeriods.Hyperdescent.Pair
