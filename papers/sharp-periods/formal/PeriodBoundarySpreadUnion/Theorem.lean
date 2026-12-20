module

public import PeriodBoundarySpreadUnion.Open

@[expose] public section

/-!
# Admissibility on a finite partition with the frontier property
-/

namespace SharpPeriods.BoundarySpreadUnion

open Set Function Filter Topology DeligneKummer BoundarySpreading

set_option autoImplicit false

noncomputable section

/-!
## Testing rationality and properness on complex fiber components
-/

section d56tests

open scoped Schemes Classical AlgebraicGeometry TensorProduct
open AlgebraicGeometry CategoryTheory
open Schemes (affine specMap principal)
open BoundaryAffine (T map)
open BoundaryAtlas (Ready)
open BoundaryGeneric (FieldOf)
open MarkedScheme (Pt)
open BoundaryAffine.Fiber (Q quot)
open GeometricStrata (Site Generic)
open RelativeBetti.Geometric (Piece Partition Selectable)
open BoundaryStrata (Family)
variable (A R:Type)[CommRing A][CommRing R][Algebra ℂ A][Algebra ℂ R]
  [Algebra A R][IsScalarTower ℂ A R] (J:Finset (Ideal R))
def Tests:Prop:=∀(C:Type)[CommRing C][Algebra ℂ C][IsDomain C][Algebra.FiniteType ℂ C]
    [Algebra A C][IsScalarTower ℂ A C],∀I∈insert ⊤ J,BoundaryBranches.Split A R (FieldOf C) I

def Points:Prop:=∀x:Pt A,∀p∈minimalPrimes (Q R x),
    BoundaryPoints.Line ℂ (Q R x ⧸ p) ∧ ∀I∈J,¬ (I.map (quot R x).toRingHom ≤ p)

theorem complex_points [Algebra.FiniteType ℂ A][Algebra.FiniteType ℂ R](h:Points A R J):Tests A R J:=by
  have e:BoundaryBranches.Test A R (insert ⊤ J):=by
    intro x I hi p hp
    obtain ⟨g,k⟩:=h x p hp
    refine ⟨g,?_⟩
    rcases Finset.mem_insert.mp hi with rfl|t
    · rw [Ideal.map_top];exact fun ht=>hp.isPrime.ne_top (top_unique ht)
    exact k _ t
  intro C _ _ _ _ _ _
  exact BoundaryBranches.test A R _ e _ (BoundaryLefschetz.field C)

variable [Algebra.FiniteType ℂ R]{C:Type}[CommRing C][Algebra ℂ C][IsDomain C][Algebra.FiniteType ℂ C]
    [Algebra A C][IsScalarTower ℂ A C]

def Works {S:Schemes.Space}[Smooth S.hom][CompactSpace S.left](f:S⟶affine A):Prop:=
  Ready R f ⊤ ∧ ∀I∈J,Ready R f I

theorem jointly (h:Tests A R J):∃r:C,r≠0 ∧ ∀s,r∣s → s≠0 →
    ∃(_:Smooth (affine (Localization.Away s)).hom),Works A R J (principal s≫map A C):=by
  let U:=insert (⊤:Ideal R) J
  choose d hd e using fun v:U=>openAt (C:=C) v.val (BoundaryBranches.certificate A R _ v.val (h C v.val v.prop))
  refine ⟨∏v,d v,Finset.prod_ne_zero_iff.mpr (fun v _=>hd v),fun s hs ht=>?_⟩
  have p (v:U):On (A:=A) v.val s:=e v s ((Finset.dvd_prod_of_mem _ (Finset.mem_univ v)).trans hs) ht
  obtain ⟨m,t⟩:=p ⟨⊤,Finset.mem_insert_self ..⟩
  exact ⟨m,t,fun v hv=>(p ⟨v,Finset.mem_insert_of_mem hv⟩).choose_spec⟩

end d56tests

/-!
## Common dense opens for finitely many families
-/

section d56many

open scoped Schemes Classical AlgebraicGeometry TensorProduct
open AlgebraicGeometry CategoryTheory
open Schemes (affine specMap principal)
open BoundaryAffine (T map)
open BoundaryAtlas (Ready)
open BoundaryGeneric (FieldOf)
open MarkedScheme (Pt)
open BoundaryAffine.Fiber (Q quot)
open GeometricStrata (Site Generic)
open RelativeBetti.Geometric (Piece Partition Selectable)
open BoundaryStrata (Family)
variable (A R:Type)[CommRing A][CommRing R][Algebra ℂ A][Algebra ℂ R]
  [Algebra A R][IsScalarTower ℂ A R] (J:Finset (Ideal R))
variable [Algebra.FiniteType ℂ R]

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



def input (F:Family S):=Tests F.A F.R F.marking
def output (F:Family S)(U:Piece S):=Works F.A F.R F.marking (U.enter≫F.map)
variable {ι:Type}[Fintype ι][Nonempty ι](D:ι→Family S)
def Good (U:Piece S):=∀i,output (D i) U

theorem generic (h:∀i,input (D i)):Generic (Good D) (fun _=>True):=by
  intro X _
  choose r hr hs using fun i=>along _ _ _ (D i).map X (h i)
  let s:=∏i,r i
  have hn:s≠0:=Finset.prod_ne_zero_iff.mpr fun i _=>hr i
  have e (i):=hs i s (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) hn
  let Y:=X.shrink s hn
  have :Smooth Y.space.hom:=(e (Classical.arbitrary ι)).choose
  exact ⟨Y.piece,fun i=>(e i).choose_spec,X.shrink_open s hn⟩

end d56many

/-!
## Admissibility on a finite partition with the frontier property
-/

section d56end

open scoped Schemes Classical AlgebraicGeometry TensorProduct
open AlgebraicGeometry CategoryTheory
open Schemes (affine specMap principal)
open BoundaryAffine (T map)
open BoundaryAtlas (Ready)
open BoundaryGeneric (FieldOf)
open MarkedScheme (Pt)
open BoundaryAffine.Fiber (Q quot)
open GeometricStrata (Site Generic)
open RelativeBetti.Geometric (Piece Partition Selectable)
open BoundaryStrata (Family)
variable (A R:Type)[CommRing A][CommRing R][Algebra ℂ A][Algebra ℂ R]
  [Algebra A R][IsScalarTower ℂ A R] (J:Finset (Ideal R))
variable [Algebra.FiniteType ℂ R]

variable {S:Schemes.Space}[LocallyOfFiniteType S.hom][CompactSpace S.left]
  {ι:Type}[Fintype ι](D:ι→Family S)(W:TopologicalSpace.Closeds S.left)
  {H:Set S.left→Prop}
theorem many (h:∀i,input (D i))(e:Selectable H):
    ∃P:Partition S W,∀U∈P.pieces,Good D U ∧ H U.support:=by
  rcases isEmpty_or_nonempty ι with a|a
  · obtain ⟨P,hP⟩:=RelativeBetti.Geometric.partition W e
    exact ⟨P,fun t ht=>⟨fun i=>isEmptyElim i,hP t ht⟩⟩
  obtain ⟨P,hP⟩:=(generic D h).partition (e.mono fun _ _=>trivial) W e
  exact ⟨P,fun t ht=>⟨(hP t ht).1,(hP t ht).2.2⟩⟩

theorem stratify [Algebra.FiniteType ℂ A](h:Points A R J):
    ∃P:Partition (affine A) univ,∀U∈P.pieces,Works A R J U.enter:=by
  have:=DeligneNormalization.affine_type A
  let F:Family (affine A):={A:=A,R:=R,marking:=J,map:=𝟙 _}
  let a:=Selectable.closed (isClosed_univ (X:=(affine A).left))
  obtain ⟨P,hP⟩:=many (fun _:Unit=>F) ⊤ (fun _=>complex_points A R J h) a
  refine ⟨P,fun t ht=>?_⟩
  have hb:Works A R J (t.enter≫𝟙 _):=(hP t ht).1 ()
  rwa [Category.comp_id] at hb

structure Claims:Prop where
  affine: ∀(A R:Type)[CommRing A][CommRing R][Algebra ℂ A][Algebra ℂ R]
    [Algebra A R][IsScalarTower ℂ A R](J:Finset (Ideal R))[Algebra.FiniteType ℂ R][Algebra.FiniteType ℂ A],
    Points A R J → ∃P:Partition (Schemes.affine A) univ,∀U∈P.pieces,Works A R J U.enter
  joint:∀{S:Schemes.Space}[LocallyOfFiniteType S.hom][CompactSpace S.left]
    {ι:Type}[Fintype ι](D:ι→Family S)(W:TopologicalSpace.Closeds S.left)
    {H:Set S.left→Prop},(∀i,input (D i)) → Selectable H →
    ∃P:Partition S W,∀U∈P.pieces,Good D U ∧ H U.support

theorem verified:Claims:=⟨@stratify,@many⟩

end d56end

end
end SharpPeriods.BoundarySpreadUnion
