module

public import PeriodPureResidueLift

@[expose] public section

/-! # Two affine charts with reciprocal projection coordinates -/

noncomputable section
open CategoryTheory Function Set Filter AlgebraicGeometry
open scoped Topology Classical
namespace SharpPeriods.PurePrincipal
open PureCharts (SpaceOf Algebraic)
open PureDisk (Atlas)
open PureResidueLift PureTangent PureLogarithm Schemes
open scoped AffineRings Schemes
variable {X:Schemes.Space} {R S:Type}[CommRing R][Algebra ℂ R][CommRing S][Algebra ℂ S]
    (A:Atlas (SpaceOf X))(h:Algebraic A)(u:affine R ⟶ X) [IsOpenImmersion u.left]

attribute [local instance] AlgebraicBundleRelative.scalar
variable {B:Type}[CommRing B][Algebra ℂ B] {f:R→ₐ[ℂ]B} {g:S→ₐ[ℂ]B}
    (D:PureDuo.Two X f g) {x:Point X}

def flip :PureDuo.Two X g f where
  l:=D.r
  r:=D.l
  o:=D.o
  wl:=D.wr
  wr:=D.wl
  covered x:=(D.covered x).symm
  joint:=D.joint.trans (inter_comm ..)

theorem covered (x:Point X):x∈O D.l ∨ x∈O D.r:=by
  simp only [O,chart_image,mem_ofPred_eq]
  exact D.covered (origin x)

theorem overlap :O D.o=O D.l∩O D.r:=by
  simp only [O,chart_image,D.joint]
  rfl

theorem subs (w:x∈O D.o):x∈O D.l ∧ x∈O D.r:=(overlap D ▸ w: x∈O D.l∩O D.r)

theorem lies (q:R) (e:IsUnit (f q))(s:Injective f) (d:∀b,Proj.Cleared f q b)
    (w:x∈O D.l)(t:get D.l q x≠0):x∈O D.o:=by
  let _:=f.toRingHom.toAlgebra
  have k:IsLocalization.Away q B:=.mk q e (fun b=>by
    obtain ⟨i,a,l⟩:=d b;exact ⟨i,a,(mul_comm _ _).trans l.symm⟩)
    (fun a b l=>⟨0,by rw [s l]⟩)
  let p:=pt D.l x w
  have y:IsUnit (p.toRingHom q):=isUnit_iff_ne_zero.mpr (by rw [view _ _ w] at t;exact t)
  let v:B→+*ℂ:=IsLocalization.Away.lift q y
  have z (b:R):v (f b)=p b:=IsLocalization.Away.lift_eq q y b
  let c:Character B:=⟨v,fun a=>by
    change v (algebraMap ℂ B a)=_
    rw [←f.commutes,z,p.commutes]⟩
  refine ⟨c,?_⟩
  rw [←linear _ _ _ D.wl,show c.comp f=p from AlgHom.ext z]
  exact puts _ _ w

structure Model (a:R)(b:S):Prop where
  unit : f a*g b=1
  left : Injective f
  right : Injective g
  clears : ∀w,Proj.Cleared f a w
  clears' : ∀w,Proj.Cleared g b w
  finite : ∀c:ℂ,(zeros D.l (a-C c)).Finite
  finite' : ∀c:ℂ,(zeros D.r (b-C c)).Finite

namespace Model
variable {D} {a:R}{b:S}(m:Model D a b)

include m in
theorem reverse :Model (flip D) b a:=
  ⟨(mul_comm ..).trans m.unit,m.right,m.left,m.clears',m.clears,m.finite',m.finite⟩

include m in
theorem visible (w:x∈O D.l)(k:get D.l a x≠0):x∈O D.o:=
  lies D a (isUnit_iff_exists_inv.mpr ⟨_,m.unit⟩) m.left m.clears w k

end Model
end SharpPeriods.PurePrincipal
