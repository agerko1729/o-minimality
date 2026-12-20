module

public import PeriodBoundaryLefschetz.Theorem

@[expose] public section

/-!
# Admissible relative systems on simultaneous strata from ordinary complex fibers
-/

namespace SharpPeriods.BoundaryPoints

open Set Function

set_option autoImplicit false

noncomputable section

/-!
## Rational function fields are invariant under semilinear isomorphisms
-/

section d47rat

open scoped Classical
variable {E F U V:Type}[Field E][Field F][CommRing U][CommRing V][Algebra E U][Algebra F V]

def Line (E U:Type)[Field E][CommRing U][Algebra E U]:Prop:=
  ∃(_ : IsDomain U),Nonempty (FractionRing U≃ₐ[E]RatFunc E)

theorem fractions (a:E≃+*F)(b:U≃+*V)(h:∀x,b (algebraMap E U x)=algebraMap F V (a x))
    (P Q:Type)[CommRing P][CommRing Q][Algebra E P][Algebra F Q][Algebra U P][Algebra V Q]
    [IsScalarTower E U P][IsScalarTower F V Q][IsFractionRing U P][IsFractionRing V Q]:
    ∃g:P≃+*Q,∀x,g (algebraMap E P x)=algebraMap F Q (a x):=by
  refine ⟨IsFractionRing.ringEquivOfRingEquiv b,fun x=>?_⟩
  rw [IsScalarTower.algebraMap_apply E U P,IsFractionRing.ringEquivOfRingEquiv_algebraMap,h,
      ←IsScalarTower.algebraMap_apply]

theorem Line.transfer (f:Line E U)(a:E≃+*F)(b:U≃+*V)
    (h:∀x,b (algebraMap E U x)=algebraMap F V (a x)):Line F V:=by
  obtain ⟨u,⟨e⟩⟩:=f
  have :=u
  have v:=Function.Injective.isDomain b.symm b.symm.injective
  obtain ⟨p,hp⟩:=fractions a b h (FractionRing U) (FractionRing V)
  obtain ⟨q,hq⟩:=fractions a (Polynomial.mapEquiv a)
    (fun _=>Polynomial.map_C a.toRingHom) (RatFunc E) (RatFunc F)
  let r:=p.symm.trans (e.toRingEquiv.trans q)
  refine ⟨v,⟨{r with commutes' := fun y=>?_}⟩⟩
  obtain ⟨x,rfl⟩:=a.surjective y
  change q (e (p.symm (algebraMap F _ (a x))))=algebraMap F _ (a x)
  rw [←hp,p.symm_apply_apply,e.commutes,hq]

end d47rat

/-!
## Transfer of fiber rationality and of properness for each marking
-/

section d47test

open scoped Classical
open MarkedScheme (Pt)
open BoundaryAffine.Fiber (Q quot)
open BoundaryStrata (Tests Works)
open BoundaryParameter (Rational Proper)
variable (A R:Type)[CommRing A][CommRing R][Algebra ℂ A][Algebra ℂ R][Algebra A R][IsScalarTower ℂ A R]

def Test (J:Finset (Ideal R)):Prop:=
  ∀x:Pt A,Line ℂ (Q R x) ∧ ∀I∈J,∃v∈I,quot R x v≠0

theorem test [Algebra.FiniteType ℂ A][Algebra.FiniteType ℂ R](J:Finset (Ideal R))(h:Test A R J)
    (E:Type)[Field E][Algebra ℂ E][Algebra A E][IsScalarTower ℂ A E][IsAlgClosed E]
    (he:Cardinal.mk E=Cardinal.mk ℂ):Rational A R E ∧ ∀I∈J,Proper A R E I:=by
  obtain ⟨x,a,b,hb,_,_,_,hd⟩:=BoundaryLefschetz.closed A R E he ∅ ∅ ∅ J
  obtain ⟨g,k⟩:=h x
  refine ⟨g.transfer a b hb,fun I hi=>?_⟩
  by_contra hn
  have e:I.map (BoundaryLefschetz.restrictR A R E)=⊥:=
    (Ideal.map_eq_bot_iff_le_ker _).mpr (fun r hr=>by
      by_contra ha
      exact hn ⟨r,hr,ha⟩)
  obtain ⟨r,hr,ht⟩:=k I hi
  have ha:=Ideal.mem_map_of_mem b.toRingHom (Ideal.mem_map_of_mem (quot R x).toRingHom hr)
  rw [hd I hi,e] at ha
  exact ht (b.injective (ha.trans b.map_zero.symm))

theorem generic [Algebra.FiniteType ℂ A][Algebra.FiniteType ℂ R](J:Finset (Ideal R))(h:Test A R J):
    Tests A R J:=fun C _ _ _ _ _ _=>test A R J h _ (BoundaryLefschetz.field C)

end d47test

/-!
## Admissible relative systems on simultaneous strata from ordinary complex fibers
-/

section d47result

open scoped Classical
open MarkedScheme (Pt)
open BoundaryAffine.Fiber (Q quot)
open BoundaryStrata (Tests Works)
open BoundaryParameter (Rational Proper)
variable (A R:Type)[CommRing A][CommRing R][Algebra ℂ A][Algebra ℂ R][Algebra A R][IsScalarTower ℂ A R]

open scoped Schemes
open AlgebraicGeometry
open RelativeBetti.Geometric (Partition Selectable)
open BoundaryStrata (Family Good)

theorem stratify [Algebra.FiniteType ℂ A][Algebra.FiniteType ℂ R](J:Finset (Ideal R))(h:Test A R J):
    ∃P:Partition (Schemes.affine A) univ,∀U∈P.pieces,Works A R J U.enter:=
  BoundaryStrata.stratify A R J (generic A R J h)

variable {S:Schemes.Space}[LocallyOfFiniteType S.hom][CompactSpace S.left]
  {ι:Type}[Fintype ι](D:ι→Family S)(W:TopologicalSpace.Closeds S.left)
  {H:Set S.left→Prop}
def Input (X:Family S):Prop:=Algebra.FiniteType ℂ X.A ∧ Test X.A X.R X.marking

theorem many (h:∀i,Input (D i))(e:Selectable H):
    ∃P:Partition S W,∀U∈P.pieces,Good D U ∧ H U.support:=by
  apply BoundaryStrata.many D W _ e
  intro i
  have:=(h i).1
  exact generic _ _ _ (h i).2

structure Claims:Prop where
  affine:∀(A R:Type)[CommRing A][CommRing R][Algebra ℂ A][Algebra ℂ R]
    [Algebra A R][IsScalarTower ℂ A R][Algebra.FiniteType ℂ A][Algebra.FiniteType ℂ R](J:Finset (Ideal R)),
    Test A R J → ∃P:Partition (Schemes.affine A) univ,∀U∈P.pieces,Works A R J U.enter
  joint:∀{S:Schemes.Space}[LocallyOfFiniteType S.hom][CompactSpace S.left]
    {ι:Type}[Fintype ι](D:ι→Family S)(W:TopologicalSpace.Closeds S.left)
    {H:Set S.left→Prop},(∀i,Input (D i)) → Selectable H →
    ∃P:Partition S W,∀U∈P.pieces,Good D U ∧ H U.support

theorem verified:Claims:=⟨@stratify,@many⟩

end d47result

end
end SharpPeriods.BoundaryPoints
