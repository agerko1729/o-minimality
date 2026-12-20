module

public import PeriodDeligneCurveDimension

@[expose] public section

/-! # Finite irreducible closed sets in Jacobson schemes are points -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneDimensionBound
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
variable [LocallyOfFiniteType X.hom] [IsSeparated X.hom]

open DeligneCurveDimension (Small)
open TopologicalSpace
omit [IsSeparated X.hom] in
theorem smallest (u:IrreducibleCloseds X.left) (a:(u:Set X.left).Finite) : IsMin u := by
  have : JacobsonSpace X.left := LocallyOfFiniteType.jacobsonSpace X.hom
  let C: Set X.left := (u:Set X.left)∩closedPoints X.left
  have h:IsClosed C := by
    rw [←biUnion_of_singleton C]
    exact (a.subset inter_subset_left).isClosed_biUnion fun _ hx => hx.2
  have e:C=(u:Set X.left) := h.closure_eq.symm.trans (JacobsonSpace.closure_inter_closedPoints u.isClosed)
  let x:=u.isIrreducible.genericPoint
  have y:closure {x}=(u:Set X.left) := u.isIrreducible.closure_genericPoint u.isClosed
  have p:x∈C := by rw [e,←y];exact subset_closure rfl
  have z : (u:Set X.left)={x} := y.symm.trans (show IsClosed {x} from p.2).closure_eq
  intro v s
  obtain ⟨w,t⟩ := v.isIrreducible.1
  change (u:Set X.left)⊆v
  rw [z,←show w=x from show w∈({x}:Set X.left) from z ▸ s t]
  exact singleton_subset_iff.mpr t

theorem proper [AlgebraicGeometry.IsIntegral X.left] (h:Types X) {Z:Set X.left} (c:IsClosed Z) (s:Z≠univ) :
    Z.Finite := by
  rcases h with u|u
  · exact DeligneCurveConductor.closed X u c s
  have := DeligneCurveDimension.point X u
  exact toFinite _
theorem integral [AlgebraicGeometry.IsIntegral X.left] (h:Types X) : Small X := by
  refine Order.krullDim_le_one_iff.mpr (fun (u:IrreducibleCloseds X.left) => ?_)
  by_cases s:(u:Set X.left)=univ
  · right;intro v _;change (v:Set X.left)⊆u;rw [s];exact subset_univ _
  exact Or.inl (smallest u (proper h u.isClosed s))

end SharpPeriods.DeligneDimensionBound


end

/-! ## Componentwise transcendence degree and Krull dimension coincide at the curve cutoff -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneDimensionBound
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
variable [LocallyOfFiniteType X.hom] [IsSeparated X.hom]

open DeligneCurveDimension (Small)
open TopologicalSpace
theorem small (s:Curves X) : Small X := by
  refine Order.krullDim_le_one_iff.mpr (fun (u:IrreducibleCloseds X.left) => ?_)
  obtain ⟨v,hv,z⟩:=exists_mem_irreducibleComponents_subset_of_isIrreducible _ u.isIrreducible
  by_cases c:v⊆u
  · exact Or.inr fun b t => (hv.2 b.isIrreducible (c.trans t)).trans c
  let i : Index X:=⟨v,hv⟩
  let f := (enter i).left
  have e:range f=v := support _
  have r : f ⁻¹' (u:Set X.left)≠univ := by
    intro h
    apply c;rw [←e]
    exact range_subset_iff.mpr (fun x => show x∈f ⁻¹' (u:Set X.left) from h.symm ▸ mem_univ x)
  have g := proper (s i) (u.isClosed.preimage f.continuous) r
  left;apply smallest
  rw [←inter_eq_left.mpr z,←e,←image_preimage_eq_inter_range]
  exact g.image f

omit [LocallyOfFiniteType X.hom] [IsSeparated X.hom] in
theorem isomorphic (s:Small X) (e:Y≅X) : Small Y :=
  e.hom.left.isOpenEmbedding.isInducing.topologicalKrullDim_le.trans s

structure Claims : Prop where
  pieces : ∀(X:Space) [LocallyOfFiniteType X.hom] [IsSeparated X.hom],Small X ↔ Curves X
  integral : ∀(X:Space) [AlgebraicGeometry.IsIntegral X.left] [LocallyOfFiniteType X.hom] [IsSeparated X.hom],
    Small X ↔ Types X
theorem verified : Claims :=
  ⟨fun _ _ _ => ⟨DeligneCurveDimension.curves,small⟩,fun X _ _ _ => ⟨DeligneCurveDimension.types X,integral⟩⟩

end SharpPeriods.DeligneDimensionBound
