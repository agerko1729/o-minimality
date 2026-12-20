module

public import PeriodRelativeBettiExact.Exact
public import PeriodRelativeBettiRealization.Strata

@[expose] public section

/-!
# A common stratification for the whole long exact sequence in all degrees
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.LongExact

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Schemes Set HodgeBundles
open scoped Schemes Geometric
attribute [local instance] HasDerivedCategory.standard

variable {S T : Space} [LocallyOfFiniteType S.hom] [LocallyOfFiniteType T.hom] [CompactSpace T.left]
  (A : Triple S) (u : T ⟶ S)

def Node.change (B : Node S) : Node T :=
  ⟨Schemes.pull B.p u,Schemes.pull (B.i ≫ B.p) u,pr₂ B.p u,pullMap B.p u B.i⟩

def Triple.change : Triple T where
  toNode := A.toNode.change u
  E := Schemes.pull (A.a ≫ A.p) u
  F := Schemes.pull (A.b ≫ A.i ≫ A.p) u
  emptyE := ⟨fun t => isEmptyElim ((pr₁ (A.a ≫ A.p) u).left t)⟩
  emptyF := ⟨fun t => isEmptyElim ((pr₁ (A.b ≫ A.i ≫ A.p) u).left t)⟩
  a := pullMap A.p u A.a
  b := pullMap (A.i ≫ A.p) u A.b
  closedA := inferInstanceAs (IsClosedImmersion (pullMap A.p u A.a).left)
  closedB := inferInstanceAs (IsClosedImmersion (pullMap (A.i ≫ A.p) u A.b).left)

omit [LocallyOfFiniteType S.hom] in
theorem Triple.change_node (j : Tag) : (A.change u).node j = (A.node j).change u := by
  cases j with
  | rel => rfl
  | whole => rfl
  | part =>
    exact congrArg (fun q : Schemes.pull (A.i ≫ A.p) u ⟶ T =>
      (⟨_,_,q,pullMap (A.i ≫ A.p) u A.b⟩ : Node T)) (pullMap_snd A.p u A.i)

section

variable {Q : Space} [Smooth Q.hom] (B : Triple Q) (n d : ℕ)

def Triple.Gives :=
  (∀ j, Perverse.Identifies (B.node j).p (B.node j).i n d) ∧
    ∃ h : B.Stable, Nonempty (B.System h d) ∧ ∀ D : B.System h d,
      (∀ s, Function.Injective (Map.stalk (D.map initial) s)) ∧
      ∀ j, PerverseMorphisms.Compares (D j) (D j.next) (D.step j) (B.operation j).perverse ∧
        (∀ s, Function.Exact (Map.stalk (D.map j) s) (Map.stalk (D.map j.next) s)) ∧
        ∀ U : Q.left.Opens, IsAffineOpen U → Function.Exact (Map.app (D.map j) U) (Map.app (D.map j.next) U)

theorem Triple.gives (h : ∀ j, Perverse.Identifies (B.node j).p (B.node j).i n d) : B.Gives n d := by
  let hb : B.Stable := fun j => (h j).1.1.1.stable
  exact ⟨h,hb,⟨B.canonical hb d⟩,fun D => ⟨D.injective_stalk,fun j =>
    ⟨D.compares j,D.exact_stalks j,fun _ hu => D.exact_affine j hu⟩⟩⟩

end

variable [CompactSpace S.left] {I : Type*} [Finite I] (F : I → Triple S)

def Simultaneous := ∃ (n : ℕ) (P : Geometric.Partition S univ),
  (∀ i j, Perverse.BoundedBy ((F i).node j).p ((F i).node j).i n) ∧
    ∀ V ∈ P.pieces, ∃ d, SmoothOfRelativeDimension d V.space.hom ∧
      (∀ i, ((F i).change V.enter).Gives n d) ∧
      ∀ (Q : Space) [Smooth Q.hom] [CompactSpace Q.left] (v : Q ⟶ S),
        range v.left ⊆ V.support → ∀ m i, ((F i).change v).Gives n m

theorem simultaneous : Simultaneous F := by
  let B := fun i : I × Tag => (F i.1).node i.2
  obtain ⟨n,_,P,hb,h⟩ := PerversePeriods.simultaneous (fun i => (B i).X) (fun i => (B i).Y)
    (fun i => (B i).p) (fun i => (B i).i)
  refine ⟨n,P,fun i j => hb (i,j),fun V hv => ?_⟩
  obtain ⟨d,hd,hr⟩ := h V hv
  refine ⟨d,hd,fun i => Triple.gives _ _ _ (fun j => ?_),fun Q _ _ v he m i => Triple.gives _ _ _ (fun j => ?_)⟩
  · rw [Triple.change_node]
    exact (hr (i,j)).2.1.1
  · rw [Triple.change_node]
    exact ((hr (i,j)).2.2 Q v he m).1

end SharpPeriods.RelativeBetti.LongExact
