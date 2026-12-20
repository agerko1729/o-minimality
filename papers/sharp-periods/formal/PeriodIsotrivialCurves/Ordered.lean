module

public import PeriodIsotrivialCurves.Enumeration
public import PeriodIsotrivialCurves.Variable

@[expose] public section

/-!
# Admissible variation when the relative marking splits
-/

noncomputable section

namespace SharpPeriods.IsotrivialCurves

open Set Function CategoryTheory AlgebraicGeometry
open Schemes (Space Point along origin pull pr₁ pr₂ pullMap join fiber)
open IntrinsicFibers (Product condition Good start length System)
open GeometricPeriods (Pair)
open OrderedMarks (Splitting)
open scoped Classical Schemes Topology
set_option autoImplicit false
variable {X L S T Z : Space} {n : ℕ}


namespace Enumeration
variable {q : Z ⟶ S} (D : Enumeration q n)
theorem eval (j) (x : Point S) : along q (along (D.m j) x)=x := by
  change (x ≫ _) ≫ _=x;rw [Category.assoc,D.right,Category.comp_id]

def global : Splitting q n where
  T := S
  g := 𝟙 S
  m := D.m
  first := D.right
  full x z a := by
    have t : along q z=x := a.trans (Category.comp_id _)
    rw [←t];exact D.values z
  lifts x _ := ⟨x,Category.comp_id _⟩
end Enumeration

variable {p : L ⟶ S} (d : Product p X) (i : Z ⟶ L) (F : Enumeration (i ≫ p) n)
theorem enumerated : d.Above i (b d i F.global) := by
  intro y
  constructor
  · rintro ⟨z,rfl⟩
    obtain ⟨j,h,_⟩ := F.values z
    refine ⟨j,?_⟩
    change ((z ≫ i) ≫ p) ≫ F.m j ≫ i ≫ d.coord=(z ≫ i) ≫ d.coord
    change (z ≫ i ≫ p) ≫ F.m j=z at h
    rw [Category.assoc z i p,←Category.assoc _ (F.m j),h,Category.assoc]
  rintro ⟨j,h⟩
  let z := along (F.m j) (along p y)
  refine ⟨z,d.ext ?_ ?_⟩
  · exact (Category.assoc _ _ _).trans (F.eval j _)
  exact (Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans h)

variable [Smooth S.hom] [LocallyOfFiniteType L.hom] [CompactSpace L.left] [IsClosedImmersion i.left]
include F in
theorem model (t : Fixed p) (k : ℕ) :
    ∃ h : RelativeBetti.Local.Stable (RelativeBetti.family p i),Good ⟨L,Z,p,i,k,h⟩ := by
  obtain ⟨A,_,_,_,⟨f⟩⟩ := t
  have : IsProper A.hom := PureIntrinsic.proper A
  have := DeligneModification.hausdorff A
  have u := distinct f i F.global
  have v := enumerated f i F
  let e := f.graph i _ u v
  exact ⟨(GraphProduct.invariant _ _ e).stable,f.ordered _ _ u v k⟩


end SharpPeriods.IsotrivialCurves
