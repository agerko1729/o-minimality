module

public import PeriodBoundaryPointLocus.Theorem

@[expose] public section

/-!
# Invariance under cohomological equivalences of affine models
-/

namespace SharpPeriods.BoundaryAgreement

open Set Function Topology CategoryTheory AlgebraicGeometry GeometricPeriods RelativeBetti

set_option autoImplicit false

noncomputable section

/-!
## The reverse integral Betti comparison
-/

section d72reverse

open scoped Classical Schemes AlgebraicGeometry RelativeBetti.Geometric
open Schemes (Point along affine cut specMap)
open MixedFlags (System Accepted)
open BoundaryMixed (weights Both)
open BoundaryExcision (Comparison)
open BoundaryIntrinsic (Realized Canonical)
open BoundaryRelative (Ready)
open BoundaryAffine (site)
open BoundaryRecognition (part)
open AdmissibleGraded (level)
open MarkedWeights (centers)
variable {S:Schemes.Space}[Smooth S.hom]

variable {P Q:Pair S}(C:Comparison P Q)
def reverse:Comparison Q P where
  t x:=(C.t x).symm
  transport {x y} γ {a b} h:=by
    let c:=(C.t x).symm a
    let d:=RelativeBetti.Local.lift Q.space Q.degree γ Q.stable c 1 γ.target
    have e:Q.Travels γ c d:=(RelativeBetti.Local.enters Q.space Q.degree γ Q.stable c 1 γ.target).symm
    have f:P.Travels γ a (C.t y d):=by
      simpa only [c,LinearEquiv.apply_symm_apply] using C.transport γ e
    let D:=GeometricGlobal.image P 0
    have ht:C.t y d=b:=(D.dual y).injective ((D.travel γ f).trans (D.travel γ h).symm)
    rw [←(C.t y).eq_symm_apply.mpr ht]
    exact e
  integral x v:=by
    have h:=C.integral x ((C.e x).symm v)
    change C.e x ((C.e x).symm v)∈_ ↔ _ at h
    erw [LinearEquiv.apply_symm_apply] at h
    exact h.symm

end d72reverse

/-!
## The two integer-indexed fields of an affine model
-/

section d72data

open scoped Classical Schemes AlgebraicGeometry RelativeBetti.Geometric
open Schemes (Point along affine cut specMap)
open MixedFlags (System Accepted)
open BoundaryMixed (weights Both)
open BoundaryExcision (Comparison)
open BoundaryIntrinsic (Realized Canonical)
open BoundaryRelative (Ready)
open BoundaryAffine (site)
open BoundaryRecognition (part)
open AdmissibleGraded (level)
open MarkedWeights (centers)
variable {S:Schemes.Space}[Smooth S.hom]
variable [CompactSpace S.left]

structure Model (S:Schemes.Space)[Smooth S.hom] extends BoundaryOff.Family S where
  stable:BoundaryDeleting.Stable R map I

namespace Model
variable (A:Model S)
abbrev pair:=BoundaryDeleting.pair A.R A.map A.I A.stable
abbrev chart:=site A.R A.map A.I
abbrev Data:=∀x,Ready (A.chart x).marking
abbrev Has:=Realized A.R A.map A.I
abbrev W (b:Bool)(k:ℤ)(x:Point S):Submodule ℂ (MixedComparison.V A.pair x):=
  (part (A.chart x).marking b k).map (A.chart x).compare.toLinearMap

theorem data (h:A.Has):A.Data:=by
  obtain ⟨_,_,_,e⟩:=h
  exact fun x=>(e x).choose

omit [CompactSpace S.left] in
theorem read (h:∀x,BoundaryPointBranches.At A.A A.R A.I (along A.map x)):A.Data:=by
  intro x
  have e:=BoundaryIntrinsic.marking A.R A.map A.I x
  exact e.symm ▸ (BoundaryPointLocus.single _ (h x)).1
end Model

end d72data

/-!
## Transport of the computed mixed systems in either direction
-/

section d72transfer

open scoped Classical Schemes AlgebraicGeometry RelativeBetti.Geometric
open Schemes (Point along affine cut specMap)
open MixedFlags (System Accepted)
open BoundaryMixed (weights Both)
open BoundaryExcision (Comparison)
open BoundaryIntrinsic (Realized Canonical)
open BoundaryRelative (Ready)
open BoundaryAffine (site)
open BoundaryRecognition (part)
open AdmissibleGraded (level)
open MarkedWeights (centers)
variable {S:Schemes.Space}[Smooth S.hom]
variable [CompactSpace S.left]

variable {A B:Model S}(C:Comparison A.pair B.pair)
def Reads:Prop:=∀b k x, (B.W b k x).map (C.e x).toLinearMap=A.W b k x

theorem back (t:Reads C):Reads (reverse C):=by
  intro b k x
  change (A.W b k x).map (C.e x).symm.toLinearMap=B.W b k x
  rw [←Submodule.comap_equiv_eq_map_symm,←t,Submodule.comap_map_eq_of_injective (C.e x).injective]

theorem transfers (t:Reads C)(r:A.Data)(u:B.Has):A.Has:=by
  obtain ⟨_,U,hu,hk⟩:=u
  let E:=PerversePeriods.canonical B.pair 0
  obtain ⟨T,hT,h⟩:=C.transfer U E (hu _ E).1
  refine ⟨A.stable,T,fun d D=>⟨(h d D).1,(h d D).2.mpr (hu _ E).2⟩,fun x=>⟨r x,fun k=>?_⟩⟩
  obtain ⟨q,hq⟩:=hk x
  have a:level (weights T x) centers k=(level (weights U x) centers k).map (C.e x).toLinearMap:=by
    simp only [level,Submodule.map_iSup,weights,MixedFlags.betti,hT.1]
  have b:level (weights U x) centers k=B.W false k x:=(hq k).1
  have c:U.G k x=B.W true k x:=(hq k).2
  exact ⟨a.trans ((congrArg _ b).trans (t false k x)),(hT.2 k x).trans ((congrArg _ c).trans (t true k x))⟩

theorem equivalent (t:Reads C)(r:A.Data)(s:B.Data):A.Has ↔ B.Has:=
  ⟨transfers _ (back C t) s,transfers C t r⟩

end d72transfer

/-!
## Algebraic fiber maps inducing isomorphisms identify the intrinsic filtrations
-/

section d72map

open scoped Classical Schemes AlgebraicGeometry RelativeBetti.Geometric
open Schemes (Point along affine cut specMap)
open MixedFlags (System Accepted)
open BoundaryMixed (weights Both)
open BoundaryExcision (Comparison)
open BoundaryIntrinsic (Realized Canonical)
open BoundaryRelative (Ready)
open BoundaryAffine (site)
open BoundaryRecognition (part)
open AdmissibleGraded (level)
open MarkedWeights (centers)
variable {S:Schemes.Space}[Smooth S.hom]
variable [CompactSpace S.left]
open DeligneRationalCurves (move Valid)
open BoundaryPinching (Arrow)
variable (A B:Model S)(a:Arrow B.pair.space A.pair.space)(x:Point S)
local notation "U" => Model.chart A x
local notation "V" => Model.chart B x

def Algebraic:Prop:=∃(g:(U).R→ₐ[ℂ](V).R)(h:Valid g (V).marking (U).marking),
  a.pair x≫(U).iso.hom=(V).iso.hom≫move g h

theorem square (g:(U).R→ₐ[ℂ](V).R)(h:Valid g (V).marking (U).marking)
    (t:∀z,(U).h (a.f x z)=along (specMap g) ((V).h z)):
    a.pair x≫(U).iso.hom=(V).iso.hom≫move g h:=by
  let w:=DeligneExcision.iso (U).h (U).marked
  let v:=DeligneExcision.iso (V).h (V).marked
  have s:a.map x≫w.hom=v.hom≫move g h:=by
    apply Cycles.Transport.pair_ext
    ext z
    exact t z
  change (((B.pair.space.iso x).hom≫a.map x≫(A.pair.space.iso x).inv)≫(A.pair.space.iso x).hom≫w.hom)=
    ((B.pair.space.iso x).hom≫v.hom)≫move g h
  erw [Category.assoc,Category.assoc,Category.assoc,Iso.inv_hom_id_assoc,s]
  rfl

variable (t:BoundaryExcision.Excises a 1)
abbrev compare:=BoundaryExcision.compare (P:=A.pair) (Q:=B.pair) a rfl t
local notation "d" => Comparison.e (compare A B a t) x

theorem reads (w:Ready (U).marking)(v:Ready (V).marking)(e:Algebraic A B a x)(b:Bool)(j:ℤ):
    (B.W b j x).map (d).toLinearMap=A.W b j x:=by
  obtain ⟨g,h,h'⟩:=e
  let q:=pull 1 (move g h)
  have rel (u:BoundaryCanonical.Vec (U).marking):d ((V).compare (q u))=(U).compare u:=by
    apply (d).eq_symm_apply.mp
    exact (BettiModel.compound (V).iso.hom (move g h) 1 u).symm.trans
      ((congrArg (fun f=>pull 1 f u) h'.symm).trans (BettiModel.compound (a.pair x) (U).iso.hom 1 u))
  have sur:Surjective q:=by
    intro s
    obtain ⟨u,hu⟩:=(U).compare.surjective (d ((V).compare s))
    exact ⟨u,(V).compare.injective ((d).injective ((rel u).trans hu))⟩
  have z:(part (U).marking b j).map q=part (V).marking b j:=by
    obtain ⟨p,l⟩:=(w.maps v g h).identifies sur j
    cases b
    · exact l
    exact p
  ext u
  constructor
  · rintro ⟨_,⟨r,hr,rfl⟩,rfl⟩
    obtain ⟨s,hs,rfl⟩:=z.ge hr
    exact ⟨s,hs,(rel s).symm⟩
  rintro ⟨s,hs,rfl⟩
  exact ⟨_,⟨q s,z.le ⟨s,hs,rfl⟩,rfl⟩,rel s⟩

end d72map

/-!
## Invariance under cohomological equivalences of affine models
-/

section d72sum

open scoped Classical Schemes AlgebraicGeometry RelativeBetti.Geometric
open Schemes (Point along affine cut specMap)
open MixedFlags (System Accepted)
open BoundaryMixed (weights Both)
open BoundaryExcision (Comparison)
open BoundaryIntrinsic (Realized Canonical)
open BoundaryRelative (Ready)
open BoundaryAffine (site)
open BoundaryRecognition (part)
open AdmissibleGraded (level)
open MarkedWeights (centers)
variable {S:Schemes.Space}[Smooth S.hom]
variable [CompactSpace S.left]
open DeligneRationalCurves (move Valid)
open BoundaryPinching (Arrow)
variable (A B:Model S)(a:Arrow B.pair.space A.pair.space)(x:Point S)
local notation "U" => Model.chart A x
local notation "V" => Model.chart B x

def Condition:=BoundaryExcision.Excises a 1 ∧ ∀x,Algebraic A B a x
def Result:=A.Data → B.Data → Condition A B a → (A.Has ↔ B.Has)

theorem result:Result A B a:=fun u v t=>equivalent (compare A B a t.1)
  (fun b k y=>reads A B a y t.1 (u y) (v y) (t.2 y) b k) u v

def Claims:Prop:=∀{S:Schemes.Space}[Smooth S.hom][CompactSpace S.left](A B:Model S)
  (a:Arrow B.pair.space A.pair.space),Result A B a

theorem verified:Claims:=@result

end d72sum

end
end SharpPeriods.BoundaryAgreement
