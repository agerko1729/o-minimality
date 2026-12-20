module

public import PeriodBoundarySplitting.Example

@[expose] public section

/-!
# Canonical Hodge steps, rational splitting and nontrivial variation on singular fibers
-/

namespace SharpPeriods.BoundarySplitting

open Set Function Filter Topology CategoryTheory RelativeBetti

set_option autoImplicit false

noncomputable section

/-!
## The nontrivial generator is a meromorphic boundary test
-/

section d35disc

open AlgebraicGeometry DeligneKummer
open scoped Classical AlgebraicGeometry Schemes
open Schemes (affine specMap)
open MarkedScheme (Pt atPt)
open DeligneLineExtension (Torsion)
namespace Example

open AlgebraicBundle CurveTest CurveTest.DiscGerm
open scoped AffineRings CurveTest CurveTest.DiscGerm
def field: B →ₐ[ℂ] K:=DeligneLineBase.send base (Algebra.ofId ℂ K) (inc X) (by
  intro i
  apply isUnit_iff_ne_zero.mpr
  rw [sub_ne_zero]
  fin_cases i
  · change inc X≠algebraMap ℂ K 0
    rw [map_zero]
    exact IsFractionRing.to_map_eq_zero_iff.not.mpr (HolomorphicGerm.coord_ne 0)
  change inc X≠algebraMap ℂ K 1
  rw [map_one]
  intro e
  have he:=euler_X
  rw [e,euler.one] at he
  exact zero_ne_one he)

theorem meromorphic : DiscMonodromy.Meromorphic disc:=by
  let U:= FreeConnection.full B
  let _ : Algebra ℂ (Op.ring U):=(Op.chart U).algebra
  let _ : Algebra.Smooth ℂ (Op.ring U):=(show ∀(U:Op (affine B)), Algebra.Smooth ℂ (Op.ring U) from fun _=>inferInstance) U
  let E:=AlgEquiv.ofBijective (FreeConnection.fromRing U) FreeConnection.fromRing_bijective
  obtain ⟨H,h⟩:=DiscMonodromy.models (field.comp E.symm.toAlgHom)
  refine ⟨U,H,?_⟩
  have ht:H.germ (E base.t)=inc X:=by
    rw [h,AlgHom.comp_apply]
    change field (E.symm (E base.t))=_
    rw [E.symm_apply_apply,field,DeligneLineBase.send_t]
  filter_upwards [(H.germ_rep (E base.t)).eq Rep.parameter ht] with z hz w
  have hc:DeligneLineBetti.atPoint base (part ⟨z,w⟩)=(H.point z).comp (FreeConnection.fromRing U):=by
    apply DeligneLineBase.ext
    · intro a;exact ((DeligneLineBetti.atPoint base _).commutes a).trans (((H.point z).comp (FreeConnection.fromRing U)).commutes a).symm
    exact (DeligneLineBetti.at_t _ _).trans hz.symm
  change specMap (DeligneLineBetti.atPoint base (part ⟨z,w⟩))=specMap _≫FreeConnection.inclusion U
  rw [hc,Schemes.spec_comp,FreeConnection.fromRing,Schemes.spec_recover]
end Example

end d35disc

/-!
## Canonical Hodge steps, rational splitting and nontrivial variation on singular fibers
-/

section d35thm

open scoped Classical AlgebraicGeometry Schemes
open AlgebraicGeometry DeligneKummer
open Schemes (affine)
open MarkedScheme (Pt model)
open BoundaryFamily (pair system)
open Example (B Q T identify marks point splits)
structure Claims : Prop where
  splitting : ∀ {S X:Type}[TopologicalSpace S][TopologicalSpace X]{m n:ℕ}
    {F:MarkedMotion.Family S n m}{D:Family S X}
    (q:BoundaryPinching.Labeled F D)(x:S),Split q x ↔ Test q x
  geometric : ∀{A:Type}[CommRing A][Algebra ℂ A][Smooth (affine A).hom]
    {n m:ℕ}{P:Poles A n}(M:Marks P m){X Y:Schemes.Space}
    [LocallyOfFiniteType X.hom][CompactSpace X.left]
    (f:X⟶affine A)(d:Y⟶X)[IsClosedImmersion d.left]
    (q:BoundaryCurves.Cover M f d)(x:Pt A),Rational M f d q x ↔ Test q x
  inputs : ∀{A:Type}[CommRing A][Algebra ℂ A][Smooth (affine A).hom]
    {n m:ℕ}{P:Poles A n}(M:Marks P m){ι:Type}(p:Fin (m+1)→ι)(s:Set ι)(x:Pt A),
    RationalHodge.Rational ((pair M p s).lattice.carrier x) ((system M p s).G 1 x) ↔ Condition M p s x
  family : BoundaryFamily.Result marks identify ∅
  singular : ∀x:Pt B,¬Algebra.FormallySmooth ℂ (BoundaryFamily.R marks identify x)
  values : ∀x:Pt B,splits x ↔ DeligneLineExtension.Torsion (MarkedScheme.atPt x Example.base.t)
  nonsplit : ¬ splits (point 2 (by norm_num) (by norm_num))
  split_at : splits (point (-1) (by norm_num) (by norm_num))
  disc : DiscMonodromy.Meromorphic Example.disc
  boundary : ∀(d:ℤ)(D:PerversePeriods.Realization Q d),MixedFlags.Accepted T D ∧ BoundaryMixed.Passes T D Example.disc
  turns : ∀(z:Monodromy.left 0)(k:ℕ),0<k → (AdmissibleBetti.TC Q (Example.γ z))^k≠1

theorem verified : Claims where
  splitting:=@split
  geometric:=@criterion
  inputs:=@pinched
  family:=BoundaryFamily.result marks identify ∅
  singular:=Example.singular
  values:=Example.value
  nonsplit:=Example.not_split
  split_at:=Example.yes_split
  disc:=Example.meromorphic
  boundary _ D:=by
    obtain ⟨a,b⟩:=BoundaryFamily.admissible marks identify ∅ D
    exact ⟨a,b _ _ Example.meromorphic⟩
  turns:=Example.infinite

end d35thm

end
end SharpPeriods.BoundarySplitting
