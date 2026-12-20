module

public import PeriodPurePrincipal.Projection

@[expose] public section

/-! # Matching the coefficients of logarithmic forms on reciprocal charts -/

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

namespace Model
variable {D} {a:R}{b:S}(m:Model D a b)(c:ℂ)

abbrev west (a:R)(c:ℂ):=a-C c
abbrev east (b:S)(c:ℂ):=1-C c*b

include m

theorem bind:f (west a c)*g b=g (east b c):=by
  simp only [west,east,C,map_sub,map_mul,AlgHom.commutes,map_one,sub_mul,m.unit]

theorem lift (p:R):∃v:S,∃w:B,f p-g v=w*f (west a c):=by
  obtain ⟨n,v,d⟩:=m.clears' (f p)
  obtain ⟨w,k⟩:=sub_dvd_pow_sub_pow 1 ((C c:B)*g b) n
  rw [one_pow] at k
  have t:g (east b c)=1-C c*g b:=by rw [east,map_sub,map_mul,map_one,C,g.commutes]
  rw [←t,←m.bind c] at k
  refine ⟨C c^n*v,g b*w*f p,?_⟩
  rw [map_mul,map_pow,C,g.commutes,d]
  change f p-C c^n*(g b^n*f p)=_
  rw [mul_pow] at k
  linear_combination f p*k

theorem east_indicator (v:x∈O D.r)(d:get D.r (east b c) x=0):x∈O D.o:=by
  apply m.reverse.visible v
  intro e
  change get D.r b x=0 at e
  rw [view _ _ v] at d e
  rw [east,map_sub,map_mul,map_one,e,mul_zero,sub_zero] at d
  exact one_ne_zero d

theorem equal (v:x∈O D.o):
    get D.l (west a c) x*get D.r b x=get D.r (east b c) x:=by
  rw [←restrict _ _ _ D.wl _ v,←restrict _ _ _ D.wr _ v,←restrict _ _ _ D.wr _ v]
  rw [view _ _ v,view _ _ v,view _ _ v,←map_mul,m.bind c]

theorem inverse (v:x∈O D.o):get D.l a x*get D.r b x=1:=by
  rw [←restrict _ _ _ D.wl _ v,←restrict _ _ _ D.wr _ v,view _ _ v,view _ _ v,←map_mul,m.unit,map_one]

theorem finite_east :(zeros D.r (east b c)).Finite:=by
  refine (m.finite c).subset fun _ ⟨v,d⟩=>?_
  have t:=m.east_indicator c v d
  have e:=m.equal c t
  rw [d] at e
  exact ⟨(subs D t).1,(mul_eq_zero.mp e).resolve_right (right_ne_zero_of_mul ((m.inverse t).symm ▸ one_ne_zero))⟩

end Model
end SharpPeriods.PurePrincipal
