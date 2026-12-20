module

public import PeriodDeligneCurves

@[expose] public section

/-! # Smooth curve sheets over an arbitrary closed pair -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneCurveSheets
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

open PurePunctured (Compactification)
open DeligneCurveModels (Model)
open DeligneCurveDimension (Small curves)
open DeligneMarked (arrow)
open DeligneExceptional (enlarge)
open DeligneTerms (continuousMap)
structure Sheets (M:Mark X) where
  I : Type
  [small:Finite I]
  U : I→Space
  f : ∀i,U i⟶X
  D : ∀i,Compactification (U i)
  B : Mark X
  larger : M⊆B
  extra : (B \ M).Finite
  total : ∀i,(pre (f i) B).Finite
  ready : DeligneClosedCover.Ready (fun i => continuousMap (f i)) B
attribute [instance] Sheets.small
namespace Sheets
variable (T:Sheets M)
instance (i:T.I) : LocallyOfFiniteType (T.U i).hom := (T.D i).finite
instance (i:T.I) : CompactSpace (T.U i).left := (T.D i).compact
instance (i:T.I) : IsSeparated (T.U i).hom := DeligneCurveModels.separated (T.D i)
instance (i:T.I) : SmoothOfRelativeDimension 1 (T.U i).hom := (T.D i).regular
instance (i:T.I) : AlgebraicGeometry.IsIntegral (T.U i).left := (T.D i).domain
omit [CompactSpace X.left] [IsSeparated X.hom] in
theorem closed (m:Algebraic M) : Algebraic T.B := by
  rw [←union_sdiff_cancel T.larger]
  exact m.union (DeligneClosedSupports.finite T.extra)
end Sheets

abbrev Active (M:Mark X) := {i:Index X // Curve (piece i) ∧ (pre (enter i) M).Finite}
abbrev normal (i:Active M) := DeligneCurveModels.normalization (piece i.val) i.prop.1
abbrev link (i:Active M) := (normal i).f≫enter i.val

variable (t:Curves X) (m:Algebraic M) (L:DeligneComponentCover.Large M)
omit [CompactSpace X.left] in
include t m in
theorem active {i:Index X} {x:Point (piece i)} (h:along (enter i) x∉L.B) :
    Curve (piece i) ∧ (pre (enter i) M).Finite := by
  have a : Curve (piece i) := by
    rcases t i with s | s
    · exact s
    have := DeligneCurveDimension.point (piece i) s
    have : Subsingleton (Point (piece i)) := origin_injective.subsingleton
    obtain ⟨y,hy⟩ := L.marked i
    exact (h (Subsingleton.elim y x ▸ hy)).elim
  refine ⟨a,((DeligneCurveComponents.allowed (t i) (m.pull (enter i))).resolve_right ?_)⟩
  exact fun y => h (L.larger (show x∈pre (enter i) M from y.symm ▸ mem_univ _))

end SharpPeriods.DeligneCurveSheets


end

/-! ## A finite exceptional marking for all normalizations -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneCurveSheets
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

open PurePunctured (Compactification)
open DeligneCurveModels (Model)
open DeligneCurveDimension (Small curves)
open DeligneMarked (arrow)
open DeligneExceptional (enlarge)
variable (i:Active M)
local instance : AlgebraicGeometry.IsIntegral (normal i).Y.left := (normal i).curve.domain
local instance : LocallyOfFiniteType (normal i).Y.hom := (normal i).curve.finite
local instance : CompactSpace (normal i).Y.left := (normal i).curve.compact
local instance : IsFinite (link i).left := inferInstanceAs (IsFinite ((normal i).f.left≫(enter i.val).left))

omit [CompactSpace X.left] in
theorem nonempty : Nonempty (Point (normal i).Y) := by
  let Y := (normal i).Y
  let j : Index Y := ⟨_,irreducibleComponent_mem_irreducibleComponents (genericPoint Y.left)⟩
  exact Nonempty.map (along (enter j)) (DeligneComponentCover.inhabited j)

abbrev points : Mark X := {along (link i) (nonempty i).some} ∪ along (enter i.val) '' (normal i).E
theorem finite : (⋃i:Active M,points i).Finite :=
  Set.finite_iUnion fun i => (finite_singleton _).union ((normal i).fin.image _)
def large (t:Curves X) (M:Mark X) := (DeligneComponentCover.large t M).add (finite (M:=M))
omit [CompactSpace X.left] in
theorem eq (y:Point (normal i).Y) : along (link i) y=along (enter i.val) (along (normal i).f y) :=
  (Category.assoc ..).symm

omit [CompactSpace X.left] in
theorem bounds (L:DeligneComponentCover.Large M) : (pre (link i) L.B).Finite := by
  have e:pre (link i) M=pre (normal i).f (pre (enter i.val) M) := by
    ext y;change along (link i) y∈M ↔ along (enter i.val) (along (normal i).f y)∈M;rw [eq]
  rw [←union_sdiff_cancel L.larger,pre,preimage_union,←pre,e]
  exact (DeligneExceptional.preimage _ i.prop.2).union (DeligneExceptional.preimage _ L.extra)

end SharpPeriods.DeligneCurveSheets


end

/-! ## Existence of a logarithmic presentation by normalized components -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneCurveSheets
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

open PurePunctured (Compactification)
open DeligneCurveModels (Model)
open DeligneCurveDimension (Small curves)
open DeligneMarked (arrow)
open DeligneExceptional (enlarge)
variable (t:Curves X) (m:Algebraic M)
open DeligneTerms (continuousMap)
theorem contains (i:Active M) : points i⊆(large t M).B :=
  fun _ h => Or.inr (mem_iUnion.mpr ⟨i,h⟩)
include m in
theorem ready : DeligneClosedCover.Ready (fun i:Active M => continuousMap (link i)) (large t M).B := by
  let L := large t M
  have E (i:Active M) : IsFinite (link i).left := inferInstanceAs (IsFinite ((normal i).f.left≫(enter i.val).left))
  have T (i:Active M) : LocallyOfFiniteType (normal i).Y.hom := (normal i).curve.finite
  have Q (i:Active M) : CompactSpace (normal i).Y.left := (normal i).curve.compact
  have G (i:Active M) : IsSeparated (normal i).Y.hom := DeligneCurveModels.separated (normal i).curve
  refine ⟨fun i => (BaseChange.Ultra.proper (link i)).isClosedMap,?_,(L.closed m).closed,(L.closed m).retract,
    fun i => ⟨(nonempty i).some,contains t i (.inl rfl)⟩,fun i => ((L.closed m).pull (link i)).retract⟩
  intro x hx
  obtain ⟨⟨j,y⟩,z,u⟩ := (L.ready m).outside x hx
  change along (enter j) y=x at z
  have v : along (enter j) y∉L.B := by rwa [z]
  let i : Active M := ⟨j,active t m L v⟩
  have a : y∉(normal i).E := fun w => v (contains t i (.inr ⟨y,w,rfl⟩))
  obtain ⟨r,g,p⟩ := (normal i).outside y a
  change along (normal i).f r=y at g
  refine ⟨⟨i,r⟩,?_,?_⟩
  · change along (link i) r=x
    rw [eq,g];exact z
  rintro ⟨l,s⟩ h
  change along (link l) s=x at h
  rw [eq] at h
  have b:l=i := Subtype.ext (congrArg Sigma.fst (u ⟨l.val,along (normal l).f s⟩ h))
  subst l
  exact congrArg (Sigma.mk i) (p _ ((closed_embedding (enter j)).injective (h.trans z.symm)))

def sheets : Sheets M where
  I := Active M
  U i := (normal i).Y
  f := link
  D i := (normal i).curve
  B := (large t M).B
  larger := (large t M).larger
  extra := (large t M).extra
  total i := bounds i _
  ready := ready t m

structure Claims : Prop where
  sheets : ∀(X:Space) [LocallyOfFiniteType X.hom] [CompactSpace X.left] [IsSeparated X.hom]
    (_:Small X) (M:Mark X) (_:Algebraic M),Nonempty (Sheets M)
theorem verified : Claims := ⟨fun _ _ _ _ s _ m => ⟨sheets (curves s) m⟩⟩
end SharpPeriods.DeligneCurveSheets
