module

public import PeriodBoundaryCurves.Theorem
public import PeriodBoundaryTrace.Theorem

@[expose] public section

/-!
# Algebraic curve models over a common fiber coordinate ring
-/

namespace SharpPeriods.BoundaryRational

open Set Function Filter Topology CategoryTheory AlgebraicGeometry GeometricPeriods RelativeBetti

set_option autoImplicit false

noncomputable section

/-!
## Fiber coordinates independent of the covering sheets
-/

section d39setup

open scoped Classical Schemes AlgebraicGeometry RelativeBetti.Geometric
open Schemes (affine Point along)
open DeligneKummer (Poles Marks)
open DeligneRationalCurves (Chart Points intrinsic)
open BoundaryPinching.Labeled (small)
variable {S X Y:Schemes.Space}[Smooth S.hom]
  (p:X⟶S)(i:Y⟶X)(y:Point S)

structure Site where
  R : Type
  [ring : CommRing R]
  [alg : Algebra ℂ R]
  h : (family p i).bundle.space y ≃ₜ Points R

attribute [instance] Site.ring Site.alg

variable {p i y}(H:Site p i y)
namespace Site
def marking:=H.h '' small (B:=family p i) y
theorem marked (v:(family p i).bundle.space y): v∈small (B:=family p i) y ↔ H.h v∈H.marking:=
  ⟨fun h=>⟨v,h,rfl⟩,fun ⟨_,h,he⟩=>H.h.injective he ▸ h⟩

def iso : (family p i).pair y≅DeligneExcision.pair H.marking:=
  ((family p i).iso y).trans (DeligneExcision.iso H.h H.marked)
abbrev compare:=backward 1 H.iso
structure Data where
  chart:Chart H.R
  finite:H.marking.Finite

variable {H}
namespace Data
variable (A:Data H)
abbrev W (j:ℤ):=((intrinsic A.chart A.finite).W j).map H.compare.toLinearMap
abbrev F (j:ℤ):=((intrinsic A.chart A.finite).F j).map H.compare.toLinearMap
end Data
end Site

end d39setup

/-!
## Algebraic curve models over a common fiber coordinate ring
-/

section d39model

open scoped Classical Schemes AlgebraicGeometry RelativeBetti.Geometric
open Schemes (affine Point along)
open DeligneKummer (Poles Marks)
open DeligneRationalCurves (Chart Points intrinsic)
open BoundaryPinching.Labeled (small)
variable {S X Y:Schemes.Space}[Smooth S.hom]
  (p:X⟶S)(i:Y⟶X)(y:Point S)
variable {B:Type}[CommRing B][Algebra ℂ B][Smooth (affine B).hom]{n m:ℕ}{P:Poles B n}{M:Marks P m}
  {f:affine B⟶S}
variable {p i}
variable (q:BoundaryCurves.Cover M (Schemes.pr₂ p f) (Schemes.pullMap p f i))(x:Point (affine B))(H:Site p i (along f x))
variable {x}
abbrev down: (family (Schemes.pr₂ p f) (Schemes.pullMap p f i)).bundle.space x ≃ₜ Points H.R:=
  ((Schemes.geometric p i f).point x).trans H.h

structure Model : Type where
  data:BoundaryCurves.AffineModel q x H.R
  coordinates: data.h= ((Schemes.geometric p i f).point x).trans H.h

namespace Model
variable {q H}(C:Model (f:=f) (x:=x) q H)
omit [Smooth (affine B).hom] in
theorem marks : C.data.V=H.marking:=by
  change C.data.h '' small (B:=family (Schemes.pr₂ p f) (Schemes.pullMap p f i)) x=H.h '' small (B:=family p i) (along f x)
  rw [C.coordinates]
  ext z
  let g:=Schemes.geometric p i f
  have e (u:(family (Schemes.pr₂ p f) (Schemes.pullMap p f i)).bundle.space x) :u∈small (B:=family (Schemes.pr₂ p f) (Schemes.pullMap p f i)) x ↔ (g.point x) u∈small (B:=family p i) (along f x):=
    g.relative x u.val u.prop
  constructor
  · rintro ⟨u,hu,rfl⟩;exact ⟨_,(e u).mp hu,rfl⟩
  rintro ⟨v,hv,rfl⟩
  obtain ⟨u,rfl⟩:=(g.point x).surjective v
  exact ⟨u,(e u).mpr hv,rfl⟩

def site : H.Data:=⟨DeligneRationalCurves.chart C.data.normal,C.marks ▸ C.data.large.finite⟩
end Model

end d39model

end
end SharpPeriods.BoundaryRational
