module

public import PeriodCartan.Connection
public import PeriodGauss.Filtered

@[expose] public section

/-!
# Integral coefficient arrays and their triangular action
-/

namespace SharpPeriods.Cartan

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Integral lattices in a diagram of forms
-/

section Stable

open SharpPeriods.Lattice

variable {I J R S : Type*} [CommRing R] [CommRing S]

def inside (I : Type*) (U : Subring R) : AddSubgroup (Form I R) where
  carrier := {w | ∀ t, w t ∈ U}
  zero_mem' _ := U.zero_mem
  add_mem' ha hb t := U.add_mem (ha t) (hb t)
  neg_mem' ha t := U.neg_mem (ha t)

variable {U : Subring R} {V : Subring S} {x : Form I R} (hx : x ∈ inside I U)

include hx in
theorem inside_ins (i : I) : ins i x ∈ inside I U := fun t => hx (i::t)

include hx in
theorem inside_embed {H : Type*} : embed x ∈ inside (H⊕I) U := by
  intro t
  induction t generalizing x with
  | nil => exact hx []
  | cons j v ih =>
    cases j with
    | inl _ => exact U.zero_mem
    | inr i => exact ih (inside_ins hx i)

include hx in
theorem inside_switch : switch x ∈ inside I U :=
  fun t => U.mul_mem (U.pow_mem (U.neg_mem U.one_mem) _) (hx t)

include hx in
theorem inside_exterior {D : Frame I R} (h : ∀ i, MapsTo (D i).op U U) : exterior D x ∈ inside I U := by
  intro t
  induction t generalizing x with
  | nil => exact U.zero_mem
  | cons i v ih => exact U.sub_mem (h i (hx v)) (ih (inside_ins hx i))

include hx in
theorem inside_pull [Fintype I] {P : Map I J R S} (h : MapsTo P.ring U V)
    (hm : ∀ j i, P.matrix j i ∈ V) : P.pull x ∈ inside J V := by
  intro t
  induction t generalizing x with
  | nil => exact h (hx [])
  | cons j v ih => exact V.sum_mem fun i _ => V.mul_mem (hm j i) (ih (inside_ins hx i))

namespace Data

variable {K H C : Type*} {L A : C → Type*} [Field K] [∀ j, CommRing (A j)] [∀ j, Algebra K (A j)]

structure Lattice (K : Type*) [Field K] (A : C → Type*) [∀ j, CommRing (A j)] [∀ j, Algebra K (A j)] where
  scalar : Subring K
  entry : ∀ j, Subring (A j)
  contains : ∀ j, MapsTo (algebraMap K (A j)) scalar (entry j)

variable (U : Lattice K A)

def Lattice.space (L : C → Type*) : Submodule U.scalar (Cochains L A) where
  carrier := {x | ∀ j, x j ∈ inside (L j) (U.entry j)}
  zero_mem' j := (inside _ _).zero_mem
  add_mem' hx hy j := (inside _ _).add_mem (hx j) (hy j)
  smul_mem' a x hx j := by
    change ((a:K) • x) j ∈ _
    rw [scalars]
    exact fun t => (U.entry j).mul_mem (U.contains j a.2) (hx j t)

variable [Fintype C] [∀ j, Fintype (L j)] {B : Index C} (T : Data B L A)

structure Stable : Prop where
  op : ∀ j i, MapsTo (T.frame j i).op (U.entry j) (U.entry j)
  ring : ∀ i j (g : B.below i j), MapsTo (T.map g).ring (U.entry i) (U.entry j)
  matrix : ∀ i j (g : B.below i j) b c, (T.map g).matrix b c ∈ U.entry j

namespace Stable

variable {T U} (h : Stable U T)

include h in
theorem internal : MapsTo T.internal (U.space L) (U.space L) :=
  fun _ hx j => inside_exterior (hx j) (h.op j)

include h in
theorem boundary : MapsTo T.boundary (U.space L) (U.space L) := fun _ hx =>
  T.diagram.preserves (fun j => inside (L j) (U.entry j))
    (fun _ _ g _ hy => inside_pull hy (h.ring _ _ g) (h.matrix _ _ g)) hx

include h in
theorem differential : MapsTo T.differential (U.space L) (U.space L) := fun _ hx =>
  (U.space L).add_mem (h.internal hx) (fun j => inside_switch (h.boundary hx j))

variable [Fintype H] {F : Data B (total H L) A} (hf : Stable U F)

include hf in
theorem rel (g : F.Adapted) : Stable U g.rel :=
  ⟨fun j i => hf.op j (.inr i),hf.ring,fun i j p b c => hf.matrix i j p (.inr b) (.inr c)⟩

include hf in
theorem action (i : H) : MapsTo (F.action i) (U.space L) (U.space L) := by
  intro x hx
  have he : up x ∈ U.space (total H L) := fun j => inside_embed (hx j)
  exact fun j t => hf.differential he j (.inl i :: t.map Sum.inr)

end Stable
end Data

end Stable

/-!
## Integral coefficient arrays and their triangular action
-/

section Chart

open SharpPeriods.Lattice

namespace Data

variable {K J : Type} {I R : J → Type} [Field K] [∀ j, CommRing (R j)] [∀ j, Algebra K (R j)]
  (U : Lattice K R)

abbrev Label (I : J → Type) := Σ j, List (I j)

namespace Lattice

abbrev Coefficient (x : Label I) := ↥(U.entry x.1)

def write : (∀ x : Label I, U.Coefficient x) →+ Cochains I R where
  toFun y i v := (y ⟨i,v⟩).val
  map_zero' := rfl
  map_add' _ _ := rfl

theorem write_mem (y : ∀ x : Label I, U.Coefficient x) : U.write y ∈ U.space I :=
  fun i v => (y ⟨i,v⟩).property

def read (y : Cochains I R) (hy : y ∈ U.space I) : ∀ x : Label I, U.Coefficient x :=
  fun x => ⟨y x.1 x.2,hy x.1 x.2⟩

theorem write_read (y : Cochains I R) (hy : y ∈ U.space I) : U.write (U.read y hy) = y := rfl

def restrict (f : Cochains I R →+ Cochains I R) (h : MapsTo f (U.space I) (U.space I)) :
    (∀ x : Label I, U.Coefficient x) →+ (∀ x : Label I, U.Coefficient x) where
  toFun x := U.read (f (U.write x)) (h (U.write_mem x))
  map_zero' := by
    funext j; apply Subtype.ext
    change f (U.write 0) j.1 j.2 = 0
    rw [map_zero,map_zero]
    rfl
  map_add' x y := by
    funext j; apply Subtype.ext
    change f (U.write (x+y)) j.1 j.2 = _
    rw [map_add,map_add]
    rfl

end Lattice

namespace Stable

variable [Fintype J] [∀ j, Fintype (I j)] {B : Index J} {n : ℕ}
  {T : Data B (total (Fin n) I) R} {D : Calculus K (Fin n)} (h : T.Absolute D) {U} (w : Stable U T)

def deriv (i : Fin n) (j : J) : RingDerivative (U.entry j) :=
  (T.frame j (.inl i)).restrict _ (w.op j (.inl i))

def charts : Gauss.Charts h.lifts (U.space I) (fun x : Label I => B.degree x.1) U.Coefficient where
  represent := U.write
  integral := U.write_mem
  onto x hx := ⟨U.read x hx,rfl⟩
  act i := U.restrict (T.action i) (w.action i)
  action _ _ := rfl
  deriv i j := w.deriv i j.1
  diagonal i j x hx := by
    apply Subtype.ext
    have he : ∀ k, (B.degree k).val < (B.degree j.1).val → U.write x k = 0 := fun k hk =>
      funext fun v => congrArg Subtype.val (hx ⟨k,v⟩ hk)
    exact congrFun (h.adapted.lower i j.1 he) j.2

/-- Only the horizontal fields need be ordinary. Logarithmic
vertical frames are allowed, including at the marked divisors. -/
def Ordinary {C : Type} [CommRing C] (X : ∀ j, Gauss.Coordinates C (U.entry j)) :=
  ∀ i j, (X j).Ordinary (w.deriv i j)

theorem divisible {C : Type} [CommRing C] (X : ∀ j, Gauss.Coordinates C (U.entry j)) (ho : w.Ordinary X) :
    h.lifts.Divisible U.scalar (U.space I) (fun _ _ => B.levels) :=
  (w.charts h).ordinary_divisible (fun j => X j.1) (fun i j => ho i j.1)

end Stable
end Data

end Chart

end
end SharpPeriods.Cartan
