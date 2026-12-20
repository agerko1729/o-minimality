module

public import PeriodOrderedMarks.Sections

@[expose] public section

/-!
# Full orderings are precisely the complex points of the good locus
-/

noncomputable section

namespace SharpPeriods.OrderedMarks

open Set Function CategoryTheory AlgebraicGeometry
open Schemes (Space Point along origin pull pr₁ pr₂ join)
open scoped Classical Schemes Topology
set_option autoImplicit false
variable {X S T Z : Space} {n : ℕ}

open IntrinsicFibers (condition)
variable {q : Z ⟶ S} [IsFinite q.left] [Etale q.left] (A : Tuple q n)
variable [LocallyOfFiniteType S.hom]

namespace Tuple
instance ft : LocallyOfFiniteType A.T.hom := by rw [←A.g.w];infer_instance
instance source : LocallyOfFiniteType A.B.hom := by rw [←A.r.w];infer_instance

theorem value (j) (y : Point A.B) :
    origin y∈A.span j ↔ along (A.m j) (along A.r y)=along (pr₁ q A.g) y := by
  have v (x : Point A.T) : along A.r (along (A.sheet j) x)=x := by
    change (x ≫ _) ≫ _=x;rw [Category.assoc,identity,Category.comp_id]
  have w (x : Point A.T) : along (pr₁ q A.g) (along (A.sheet j) x)=along (A.m j) x := by
    change (x ≫ _) ≫ _=x ≫ _;rw [Category.assoc,reads]
  change y∈origin ⁻¹' range (A.sheet j).left ↔ _
  have := A.source
  rw [←Schemes.closed_image]
  constructor
  · rintro ⟨x,rfl⟩;rw [v,w]
  intro h
  exact ⟨_,Schemes.pull_ext _ _ ((w _).trans h) (v _)⟩

theorem good (y : Point A.B) : origin y∉A.errorSet ↔
    ∃! j,along (A.m j) (along A.r y)=along (pr₁ q A.g) y := by
  simp only [errorSet,mem_union,mem_compl_iff,mem_iUnion,mem_inter_iff,value,not_or,not_not]
  constructor
  · rintro ⟨⟨j,h⟩,s⟩;exact ⟨j,h,fun k w => by_contra fun e => s ⟨k,j,e,w,h⟩⟩
  rintro ⟨j,h,u⟩
  exact ⟨⟨j,h⟩,fun ⟨a,b,e,t,w⟩ => e ((u _ t).trans (u _ w).symm)⟩

theorem full (x : Point A.T) : origin x∈A.domain ↔
    ∀ z,along q z=along A.g x → ∃! j,along (A.m j) x=z := by
  rw [domain,mem_compl_iff,image A.r x A.defects.1]
  constructor
  · intro t z b
    let y := join q A.g z x b
    have v : along A.r y=x := Schemes.join_snd _ _ _ _ _
    have w : along (pr₁ q A.g) y=z := Schemes.join_fst _ _ _ _ _
    have a := (A.good y).mp (fun k => t ⟨y,k,v⟩)
    rwa [v,w] at a
  rintro t ⟨y,k,rfl⟩
  apply (A.good y).mpr _ k
  apply t
  change (y ≫ _) ≫ q=(y ≫ _) ≫ A.g
  rw [Category.assoc,Category.assoc,condition]
end Tuple


end SharpPeriods.OrderedMarks
