module

public import PeriodBoundaryStrata.Generic
public import PeriodGeometricStrata.Partition

@[expose] public section

/-!
# Admissible geometric mixed systems on all smooth affine strata
-/

namespace SharpPeriods.BoundaryStrata

open Set Function Filter Topology DeligneKummer BoundarySpreading

set_option autoImplicit false

noncomputable section

/-!
## Simultaneous tests over a common integral site
-/

section d45many

open scoped Schemes Classical AlgebraicGeometry TensorProduct
open AlgebraicGeometry CategoryTheory
open Schemes (affine specMap principal)
open BoundaryAffine (T map Ready)
open BoundaryGeneric (FieldOf)
variable (A R:Type)[CommRing A][CommRing R][Algebra ℂ A][Algebra ℂ R]
  [Algebra A R][IsScalarTower ℂ A R] (J:Finset (Ideal R))
variable [Algebra.FiniteType ℂ R]
open GeometricStrata (Site Generic)
open RelativeBetti.Geometric (Piece Partition Selectable)

variable {S:Schemes.Space}(f:S⟶affine A)(X:Site S)
theorem along (h:Tests A R J):
    ∃r:X.R,r≠0 ∧ ∀s,r∣s → s≠0 → ∃(_:Smooth (affine (Localization.Away s)).hom),
      Works A R J ((principal s ≫ X.enter) ≫ f):=by
  let g:=Schemes.algebraMapOf (X.enter≫f)
  let _:=g.toRingHom.toAlgebra
  have :IsScalarTower ℂ A X.R:=IsScalarTower.of_algebraMap_eq fun x=>(g.commutes x).symm
  have eqn:map A X.R=X.enter≫f:=Schemes.spec_recover (X.enter≫f)
  obtain ⟨r,hr,e⟩:=jointly (C:=X.R) A R J h
  refine ⟨r,hr,fun s hs ht=>?_⟩
  obtain ⟨hu,hb⟩:=e s hs ht
  exact ⟨hu,by rw [Category.assoc,←eqn];exact hb⟩

variable (S) in
structure Family where
  A:Type
  R:Type
  [base:CommRing A]
  [ring:CommRing R]
  [scalars:Algebra ℂ A]
  [complex:Algebra ℂ R]
  [project:Algebra A R]
  [tower:IsScalarTower ℂ A R]
  [finite:Algebra.FiniteType ℂ R]
  marking:Finset (Ideal R)
  map:S⟶affine A

attribute [instance] Family.base Family.ring Family.scalars Family.complex Family.project Family.tower Family.finite

def Family.tests (F:Family S):=Tests F.A F.R F.marking
def Family.works (F:Family S)(U:Piece S):=Works F.A F.R F.marking (U.enter≫F.map)
variable {ι:Type}[Fintype ι][Nonempty ι](D:ι→Family S)
def Good (U:Piece S):=∀i,(D i).works U

theorem generic (h:∀i,(D i).tests):Generic (Good D) (fun _=>True):=by
  intro X _
  choose r hr hs using fun i=>along _ _ _ (D i).map X (h i)
  let s:=∏i,r i
  have hn:s≠0:=Finset.prod_ne_zero_iff.mpr fun i _=>hr i
  have e (i):=hs i s (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) hn
  let Y:=X.shrink s hn
  have :Smooth Y.space.hom:=(e (Classical.arbitrary ι)).choose
  exact ⟨Y.piece,fun i=>(e i).choose_spec,X.shrink_open s hn⟩

end d45many

/-!
## Admissible geometric mixed systems on all smooth affine strata
-/

section d45result

open scoped Schemes Classical AlgebraicGeometry TensorProduct
open AlgebraicGeometry CategoryTheory
open Schemes (affine specMap principal)
open BoundaryAffine (T map Ready)
open BoundaryGeneric (FieldOf)
variable (A R:Type)[CommRing A][CommRing R][Algebra ℂ A][Algebra ℂ R]
  [Algebra A R][IsScalarTower ℂ A R] (J:Finset (Ideal R))
variable [Algebra.FiniteType ℂ R]
open GeometricStrata (Site Generic)
open RelativeBetti.Geometric (Piece Partition Selectable)

variable {S:Schemes.Space}[LocallyOfFiniteType S.hom][CompactSpace S.left]
  {ι:Type}[Fintype ι](D:ι→Family S)(W:TopologicalSpace.Closeds S.left)
  {H:Set S.left→Prop}
theorem many (h:∀i,(D i).tests)(e:Selectable H):
    ∃P:Partition S W,∀U∈P.pieces,Good D U ∧ H U.support:=by
  rcases isEmpty_or_nonempty ι with a|a
  · obtain ⟨P,hP⟩:=RelativeBetti.Geometric.partition W e
    exact ⟨P,fun t ht=>⟨fun i=>isEmptyElim i,hP t ht⟩⟩
  obtain ⟨P,hP⟩:=(generic D h).partition (e.mono fun _ _=>trivial) W e
  exact ⟨P,fun t ht=>⟨(hP t ht).1,(hP t ht).2.2⟩⟩

theorem stratify [Algebra.FiniteType ℂ A](h:Tests A R J):
    ∃P:Partition (affine A) univ,∀U∈P.pieces,Works A R J U.enter:=by
  have:=DeligneNormalization.affine_type A
  let F:Family (affine A):={A:=A,R:=R,marking:=J,map:=𝟙 _}
  let a:=Selectable.closed (isClosed_univ (X:=(affine A).left))
  obtain ⟨P,hP⟩:=many (fun _:Unit=>F) ⊤ (fun _=>h) a
  refine ⟨P,fun t ht=>?_⟩
  have hb:Works A R J (t.enter≫𝟙 _):=(hP t ht).1 ()
  rwa [Category.comp_id] at hb

structure Claims:Prop where
  affine: ∀(A R:Type)[CommRing A][CommRing R][Algebra ℂ A][Algebra ℂ R]
    [Algebra A R][IsScalarTower ℂ A R](J:Finset (Ideal R))[Algebra.FiniteType ℂ R][Algebra.FiniteType ℂ A],
    Tests A R J → ∃P:Partition (Schemes.affine A) univ,∀U∈P.pieces,Works A R J U.enter
  joint:∀{S:Schemes.Space}[LocallyOfFiniteType S.hom][CompactSpace S.left]
    {ι:Type}[Fintype ι](D:ι→Family S)(W:TopologicalSpace.Closeds S.left)
    {H:Set S.left→Prop},(∀i,(D i).tests) → Selectable H →
    ∃P:Partition S W,∀U∈P.pieces,Good D U ∧ H U.support

theorem verified:Claims:=⟨@stratify,@many⟩

end d45result

end
end SharpPeriods.BoundaryStrata
