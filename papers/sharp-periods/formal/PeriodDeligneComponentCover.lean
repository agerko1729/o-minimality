module

public import PeriodDeligneClosedCover
public import PeriodDeligneCurveComponents
public import PeriodDeligneQuasiFinite

@[expose] public section

/-! # Markings that separate irreducible components -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneComponentCover
open CategoryTheory AlgebraicGeometry Schemes RelativeBetti
open scoped Schemes AlgebraicGeometry
open TopologicalSpace (Closeds)
open Scheme (IdealSheafData)
open DeligneMarked (Mark)
open DeligneExceptional (pair pre)
variable {X Y:Space} {M N:Mark X}

open DeligneClosedSupports

open DeligneIrreducibleComponents (Index piece enter)
open DeligneDimensionOne (degree Curve)

open DeligneCurveDimension (Types Curves subset exceptional)
open DeligneExceptional (projection)
variable [LocallyOfFiniteType X.hom] [CompactSpace X.left] [IsSeparated X.hom]
structure Large (M:Mark X) where
  B : Mark X
  larger : M⊆B
  extra : (B \ M).Finite
  enough : exceptional X⊆B
  marked : ∀i:Index X,(pre (enter i) B).Nonempty

omit [CompactSpace X.left] [IsSeparated X.hom] in
theorem inhabited (i:Index X) : Nonempty (Point (piece i)) := by
  obtain ⟨C,y,_⟩ := DeligneSmoothCompletion.contains (genericPoint (piece i).left)
  have : Nonempty (affine C.ring).left := ⟨y⟩
  have := DeligneCurveDimension.domain (piece i) C
  obtain ⟨v,_⟩ := DeligneQuasiFinite.witness (1:C.ring) one_ne_zero
  exact ⟨along C.enter (specMap v)⟩

def large (c:Curves X) (M:Mark X) : Large M := by
  let t := fun (i:Index X) => (inhabited i).some
  let v := fun i => along (enter i) (t i)
  let E := exceptional X ∪ range v
  have p : E.Finite := (DeligneCurveDimension.fin c).union (finite_range v)
  exact ⟨M∪E,subset_union_left,p.subset (fun _ h => h.1.resolve_left h.2),
    fun _ h => Or.inr (Or.inl h),fun i => ⟨t i,Or.inr (Or.inr (mem_range_self i))⟩⟩

def Large.add (L:Large M) (e:N.Finite) : Large M where
  B := L.B∪N
  larger := L.larger.trans subset_union_left
  enough := L.enough.trans subset_union_left
  marked i := (L.marked i).mono (preimage_mono subset_union_left)
  extra := (L.extra.union e).subset (fun _ h => h.1.imp_left fun u => ⟨u,h.2⟩)

omit [CompactSpace X.left] [IsSeparated X.hom] in
theorem Large.closed (L:Large M) (m:Algebraic M) : Algebraic L.B := by
  rw [←union_sdiff_cancel L.larger]
  exact m.union (DeligneClosedSupports.finite L.extra)

end SharpPeriods.DeligneComponentCover


end

/-! ## Relative cohomology splits over the reduced components -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneComponentCover
open CategoryTheory AlgebraicGeometry Schemes RelativeBetti
open scoped Schemes AlgebraicGeometry
open TopologicalSpace (Closeds)
open Scheme (IdealSheafData)
open DeligneMarked (Mark)
open DeligneExceptional (pair pre)
variable {X Y:Space} {M N:Mark X}

open DeligneClosedSupports

open DeligneIrreducibleComponents (Index piece enter)
open DeligneDimensionOne (degree Curve)

open DeligneCurveDimension (Types Curves subset exceptional)
open DeligneExceptional (projection)
variable [LocallyOfFiniteType X.hom] [CompactSpace X.left] [IsSeparated X.hom]
abbrev maps (X:Space) [LocallyOfFiniteType X.hom] (i:Index X) : C(Point (piece i),Point X) :=
  ⟨along (enter i),(closed_embedding (enter i)).continuous⟩
namespace Large
variable (L:Large M) (m:Algebraic M)
include m
theorem ready : DeligneClosedCover.Ready (maps X) L.B where
  closed i := (closed_embedding (enter i)).isClosedMap
  outside x hx := by
    obtain ⟨i,y,h⟩ := DeligneIrreducibleComponents.covers x
    refine ⟨⟨i,y⟩,h,?_⟩
    rintro ⟨j,z⟩ e
    have a : j=i := by
      by_contra! t
      exact hx (L.enough (mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨t,⟨z,e⟩,⟨y,h⟩⟩⟩⟩))
    subst j
    exact congrArg (Sigma.mk i) ((closed_embedding (enter i)).injective (e.trans h.symm))
  marking := (L.closed m).closed
  deforms := (L.closed m).retract
  marked := L.marked
  pieces i := ((L.closed m).pull _).retract

def split (k:ℕ) : Cohomology (pair L.B) k ≃ₗ[ℂ] (∀i:Index X,Cohomology (pair (pre (enter i) L.B)) k) :=
  DeligneClosedCover.split (L.ready m) k
theorem evaluate (k:ℕ) (x:Cohomology (pair L.B) k) (i:Index X) :
    L.split m k x i=RelativeBetti.pull k (projection (enter i) L.B) x :=
  DeligneClosedCover.apply (L.ready m) k x i
theorem integral (k:ℕ) (x:Cohomology (pair L.B) k) :
    x∈lattice (pair L.B) k ↔ ∀i,L.split m k x i∈lattice (pair (pre (enter i) L.B)) k :=
  DeligneClosedCover.integralSteps (L.ready m) k x
end Large
structure Claims : Prop where
  enlarge : ∀(X:Space) [LocallyOfFiniteType X.hom] [CompactSpace X.left] [IsSeparated X.hom]
    (_:Curves X) (M:Mark X),Nonempty (Large M)
  split : ∀(X:Space) [LocallyOfFiniteType X.hom] [CompactSpace X.left] [IsSeparated X.hom]
    (M:Mark X) (m:Algebraic M) (L:Large M) (k:ℕ) (x:Cohomology (pair L.B) k),
      (∀i,L.split m k x i=RelativeBetti.pull k (projection (enter i) L.B) x) ∧
      (x∈lattice (pair L.B) k ↔ ∀i,L.split m k x i∈lattice (pair (pre (enter i) L.B)) k)
theorem verified : Claims := ⟨fun _ _ _ _ c M => ⟨large c M⟩,fun _ _ _ _ _ m L k x => ⟨L.evaluate m k x,L.integral m k x⟩⟩
end SharpPeriods.DeligneComponentCover
