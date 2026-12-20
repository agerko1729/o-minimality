module

public import PeriodOrderedMarks.Cover

@[expose] public section

/-!
# Ordered markings cover the entire base, including nonclosed points
-/

noncomputable section

namespace SharpPeriods.OrderedMarks

open Set Function CategoryTheory AlgebraicGeometry
open Schemes (Space Point along origin pull pr₁ pr₂ join)
open scoped Classical Schemes Topology
set_option autoImplicit false
variable {X S T Z : Space} {n : ℕ}

open IntrinsicFibers (condition)
variable (q : Z ⟶ S) [IsFinite q.left] [Etale q.left]
variable [LocallyOfFiniteType S.hom]
omit [LocallyOfFiniteType S.hom] [IsFinite q.left] [Etale q.left] in
theorem Splitting.distinct (B : Splitting q n) (x : Point B.T) : Injective (fun j => along (B.m j) x) := by
  intro j k h
  have a : along q (along (B.m k) x)=along B.g x := by
    change (x ≫ _) ≫ _=x ≫ _;rw [Category.assoc,B.first]
  exact (B.full x _ a).unique h rfl

theorem covers (s : S.left) : ∃ n,s∈range (split q n).g.left := by
  let I := ⋃ n,range (split q n).g.left
  have i : IsOpen I := isOpen_iUnion fun n => (split q n).g.left.isOpenMap.isOpen_range
  by_contra! h
  obtain ⟨x,a⟩ := detects i.isClosed_compl ⟨s,fun e => by obtain ⟨n,g⟩ := mem_iUnion.mp e;exact h n g⟩
  let k := (Fiber q x).ncard
  obtain ⟨y,r⟩ := (split q k).lifts x rfl
  exact a (mem_iUnion_of_mem k ⟨origin y,congrArg origin r⟩)

theorem single (a : ∀ x,(Fiber q x).ncard=n) : Function.Surjective (split q n).g.left := by
  intro z
  by_contra h
  obtain ⟨x,f⟩ := detects (split q n).g.left.isOpenMap.isOpen_range.isClosed_compl ⟨z,h⟩
  obtain ⟨y,r⟩ := (split q n).lifts x (a x)
  exact f ⟨origin y,congrArg origin r⟩

def Claims := ∀ {S Z : Space} [LocallyOfFiniteType S.hom] (q : Z ⟶ S) [IsFinite q.left] [Etale q.left],
  ∃ B : (n : ℕ) → Splitting q n, (∀s,∃n,s∈range (B n).g.left) ∧
    ∀ n,(∀x,(Fiber q x).ncard=n) → Function.Surjective (B n).g.left

theorem verified : Claims := fun q _ _ => ⟨split q,covers q,fun _ => single q⟩


end SharpPeriods.OrderedMarks
