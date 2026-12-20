module

public import PeriodRelativeBettiExact.Link
public import PeriodRelativeBettiExact.Sheaf

@[expose] public section

/-!
# Functoriality of all rational higher direct image maps of a pair
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.LongExact

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Schemes Set HomologicalComplex
open scoped Schemes
attribute [local instance] HasDerivedCategory.standard

variable {S : Space} [LocallyOfFiniteType S.hom]

def contra (k : ℕ) := cochainFunctor ℚ ⋙ homologyFunctor _ _ k

theorem equivariant {P Q M N : TopPair.{0}} (f : P ⟶ Q) (g : Q ⟶ N) (v : P ⟶ M) (u : M ⟶ N)
    (he : f ≫ g = v ≫ u) (k : ℕ) :
    (contra k).map g.op ≫ (contra k).map f.op = (contra k).map u.op ≫ (contra k).map v.op := by
  rw [← Functor.map_comp,← Functor.map_comp,← op_comp,← op_comp,he]

theorem Operation.ext {P Q : Position S} {f g : Operation P Q} (hm : f.map = g.map)
    (hf : ∀ x, f.fiber x = g.fiber x) : f = g := by
  cases f
  cases g
  cases hm
  cases funext hf
  rfl

namespace Triple.Hom

variable {A B C : Triple S} (f : A.Hom B) (g : B.Hom C) (j : Degree)

def operation : Operation (B.position j) (A.position j) where
  map := { app := fun U => (f.tube U.unop).arrow ℚ j
           naturality := fun _ _ a => equivariant _ _ _ _ ((f.link j.tag).enlarge _ (leOfHom a.unop)) j.k }
  fiber x := (f.fiber x).arrow ℚ j
  compatible hx := (equivariant _ _ _ _ ((f.link j.tag).compatible _ _ hx) j.k).symm

theorem intertwines : (f.operation j).comp (A.operation j) = (B.operation j).comp (f.operation j.next) :=
  Operation.ext (NatTrans.ext (funext fun U => (f.tube U.unop).natural ℚ j)) (fun x => (f.fiber x).natural ℚ j)

theorem natural : (f.operation j).higher ≫ A.arrow j = B.arrow j ≫ (f.operation j.next).higher := by
  rw [← Operation.compose,← Operation.compose,f.intertwines]

def id (A : Triple S) : A.Hom A := ⟨𝟙 _,𝟙 _,Category.id_comp _,(Category.comp_id _).trans (Category.id_comp _).symm⟩

def comp : A.Hom C := ⟨f.u ≫ g.u,f.v ≫ g.v,
  by rw [Category.assoc,g.base,f.base],by rw [← Category.assoc,f.marked,Category.assoc,g.marked,Category.assoc]⟩

omit [LocallyOfFiniteType S.hom] in
theorem id_link (t : Tag) : ((id A).link t).u = 𝟙 _ := by cases t <;> rfl

omit [LocallyOfFiniteType S.hom] in
theorem comp_link (t : Tag) : ((f.comp g).link t).u = (f.link t).u ≫ (g.link t).u := by cases t <;> rfl

theorem id_tube (t : Tag) (U : Set (Point S)) : ((id A).link t).tube U = 𝟙 _ := by
  apply Cycles.Transport.pair_ext
  refine ConcreteCategory.hom_ext _ _ fun y => Subtype.ext ?_
  refine Prod.ext rfl ?_
  change (A.space t).bundle.total U at y
  change y.val.2 ≫ ((id A).link t).u = y.val.2
  rw [id_link,Category.comp_id]

theorem id_fiber (t : Tag) (x : Point S) : ((id A).link t).fiber x = 𝟙 _ := by
  have he : ((id A).link t).scheme x = 𝟙 _ := by
    apply fiber_ext (A.node t).p x
    rw [Link.factor,id_link,Category.comp_id,Category.id_comp]
  apply Cycles.Transport.pair_ext
  refine ConcreteCategory.hom_ext _ _ fun y => ?_
  change Point (Schemes.fiber (A.node t).p x) at y
  change y ≫ ((id A).link t).scheme x = y
  rw [he,Category.comp_id]

theorem comp_tube (t : Tag) (U : Set (Point S)) :
    ((f.comp g).link t).tube U = (f.link t).tube U ≫ (g.link t).tube U := by
  apply Cycles.Transport.pair_ext
  refine ConcreteCategory.hom_ext _ _ fun y => Subtype.ext ?_
  refine Prod.ext rfl ?_
  change (A.space t).bundle.total U at y
  change y.val.2 ≫ ((f.comp g).link t).u = (y.val.2 ≫ (f.link t).u) ≫ (g.link t).u
  rw [comp_link,Category.assoc]

theorem comp_fiber (t : Tag) (x : Point S) :
    ((f.comp g).link t).fiber x = (f.link t).fiber x ≫ (g.link t).fiber x := by
  have he : ((f.comp g).link t).scheme x = (f.link t).scheme x ≫ (g.link t).scheme x := by
    apply fiber_ext (C.node t).p x
    rw [Link.factor,comp_link,Category.assoc,Link.factor,← Category.assoc ((f.link t).scheme x),Link.factor,
      Category.assoc]
  apply Cycles.Transport.pair_ext
  refine ConcreteCategory.hom_ext _ _ fun y => ?_
  change Point (Schemes.fiber (A.node t).p x) at y
  change y ≫ ((f.comp g).link t).scheme x = (y ≫ (f.link t).scheme x) ≫ (g.link t).scheme x
  rw [he,Category.assoc]

theorem identity (A : Triple S) : (id A).operation j = Operation.id _ := by
  refine Operation.ext (NatTrans.ext (funext fun U => ?_)) (fun x => ?_)
  · change (contra j.k).map (((id A).link j.tag).tube U.unop).op = 𝟙 _
    rw [id_tube,op_id,CategoryTheory.Functor.map_id]
  · change (contra j.k).map (((id A).link j.tag).fiber x).op = 𝟙 _
    rw [id_fiber,op_id,CategoryTheory.Functor.map_id]

theorem compose : (f.comp g).operation j = (g.operation j).comp (f.operation j) := by
  refine Operation.ext (NatTrans.ext (funext fun U => ?_)) (fun x => ?_)
  · change (contra j.k).map (((f.comp g).link j.tag).tube U.unop).op = _
    rw [comp_tube,op_comp,Functor.map_comp]
    rfl
  · change (contra j.k).map (((f.comp g).link j.tag).fiber x).op = _
    rw [comp_fiber,op_comp,Functor.map_comp]
    rfl

end Triple.Hom

end SharpPeriods.RelativeBetti.LongExact
