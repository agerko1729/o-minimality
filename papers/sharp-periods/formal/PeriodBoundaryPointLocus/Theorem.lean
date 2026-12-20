module

public import PeriodBoundaryPointLocus.Separation

@[expose] public section

/-!
# Geometric specialization and the uniqueness theorem
-/

namespace SharpPeriods.BoundaryPointLocus

open Set Function Topology CategoryTheory AlgebraicGeometry

set_option autoImplicit false

noncomputable section

/-!
## Admissible fiber structures for points and rational irreducible components
-/

section d71single

open scoped Classical Schemes AffineRings AlgebraicGeometry
open Schemes (affine specMap along cut)
open MarkedScheme (Pt atPt)
open BoundaryAffine (inc)
open BoundaryAffine.Fiber (Q quot)
open BoundaryRecognition (mark)
open BoundaryPointBranches (Isolated Label ideal add)
open BoundaryBranches (Index)
open DeligneRationalCurves (locus)
open BoundaryRelative (Closed)
open BoundaryIsolated (Extra)
open BoundaryRelative (Ready)
open BoundaryVanish (Higher)
open BoundaryPointBranches (Good Ordinary)
open BoundaryDeligne (Functorial Structure)
open DeligneRationalCurves (Points)
attribute [local instance] DeligneNormalization.affine_type DeligneNormalization.cut_closed
variable {R:Type}[CommRing R][Algebra ℂ R][Algebra.FiniteType ℂ R](I:Ideal R)

theorem single (h:Good ℂ I):Ready (locus I) ∧ Higher (locus I):=by
  have :Smooth (affine ℂ).hom:=by
    change Smooth (Spec.map (𝟙 (CommRingCat.of ℂ)))
    rw [Spec.map_id];infer_instance
  let x:=specMap (AlgHom.id ℂ ℂ)
  let g:=𝟙 (affine ℂ)
  let y:=along g x
  let J:=add ℂ R ℂ I
  obtain ⟨a,ha,e⟩:=extra ℂ R ℂ (fun v=>Algebra.IsAlgebraic.isAlgebraic v)
  have v:=e y ((map_ne_zero (atPt y)).mpr ha) I
  have u:BoundaryOff.At ℂ R J y:=BoundaryDeligne.rational J (BoundaryPointBranches.static R ℂ I h) y
  have b:Ready (mark R I y):=v.ready ⟨_,rfl⟩ (BoundaryDeligne.ready _ u)
  have c:Higher (mark R I y):=v.smaller (BoundaryVanish.vanishing _ u)
  let z:=BoundaryDeligne.peel I g x
  have d:(BoundaryAffine.site R g I x).marking=mark R I y:=BoundaryIntrinsic.marking ..
  exact ⟨z.ready (d.symm ▸ b),BoundaryVanish.peel z (d.symm ▸ c)⟩

open DeligneNormalization (cut_iff)
theorem larger {D:Set (Points R)}(h:Good ℂ I)(a:locus I⊆D)(e:Closed D):Ready D:=by
  obtain ⟨J,rfl⟩:=e
  have eqn:locus (I⊓J)=locus I∪locus J:=by
    ext z
    obtain ⟨v,rfl⟩:=(Schemes.affineHomeo _).surjective z
    change specMap v∈DeligneModification.mark (cut (I⊓J)) ↔ specMap v∈DeligneModification.mark (cut I) ∨ specMap v∈DeligneModification.mark (cut J)
    rw [cut_iff,cut_iff,cut_iff]
    exact (RingHom.ker_isPrime v.toRingHom).inf_le

  rw [union_eq_right.mpr a] at eqn
  rw [←eqn]
  exact (single _ (fun p hp g=>h p hp (mt (le_trans inf_le_left) g))).1

theorem exists' (h:Good ℂ I):Functorial (single I h).1.mixed:=by
  intro D t e
  let r:=larger I h e ((show Closed (locus I) from ⟨I,rfl⟩).larger e t)
  exact ⟨r.mixed,BoundaryDeligne.restricts r _ e,BoundaryDeligne.probes r⟩

theorem determines (h:Good ℂ I):∃!s:Structure (locus I),Functorial s:=
  ⟨_,exists' I h,fun t e=>BoundaryDeligne.identifies ⟨I,rfl⟩ t e _⟩

end d71single

/-!
## Geometric specialization and the uniqueness theorem
-/

section d71summary

open scoped Classical Schemes AffineRings AlgebraicGeometry
open Schemes (affine specMap along cut)
open MarkedScheme (Pt atPt)
open BoundaryAffine (inc)
open BoundaryAffine.Fiber (Q quot)
open BoundaryRecognition (mark)
open BoundaryPointBranches (Isolated Label ideal add)
open BoundaryBranches (Index)
open DeligneRationalCurves (locus)
open BoundaryRelative (Closed)
open BoundaryIsolated (Extra)
open BoundaryRelative (Ready)
open BoundaryVanish (Higher)
open BoundaryPointBranches (Good Ordinary)
open BoundaryDeligne (Functorial Structure)
open DeligneRationalCurves (Points)
attribute [local instance] DeligneNormalization.affine_type DeligneNormalization.cut_closed
variable {R:Type}[CommRing R][Algebra ℂ R][Algebra.FiniteType ℂ R](I:Ideal R)

structure Claims:Prop where
  openLocus:∀(A R E:Type)[CommRing A][CommRing R][Field E][Algebra ℂ A][Algebra ℂ R]
    [Algebra A R][IsScalarTower ℂ A R][Algebra A E][IsDomain A](_:∀v:E,IsAlgebraic A v)[Algebra.FiniteType ℂ R],
    ∃a:A,a≠0 ∧ ∀x:Pt A,atPt x a≠0 → ∀J:Ideal R,Extra (mark R J x) (mark R (add A R E J) x)
  component:∀{R:Type}[CommRing R][Algebra ℂ R][Algebra.FiniteType ℂ R](I:Ideal R),Ordinary I→
    (∃r:Ready (locus I),Functorial r.mixed) ∧ Higher (locus I) ∧ ∃!s:Structure (locus I),Functorial s

theorem verified:Claims:=⟨@extra,fun I z=>by
  have h:=(BoundaryPointBranches.ordinary I).mpr z
  exact ⟨⟨_,exists' I h⟩,(single I h).2,determines I h⟩⟩

end d71summary

end
end SharpPeriods.BoundaryPointLocus
