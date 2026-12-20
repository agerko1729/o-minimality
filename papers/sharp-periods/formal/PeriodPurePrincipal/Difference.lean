module

public import PeriodPurePrincipal.Matching

@[expose] public section

/-! # A regular Čech difference of two logarithmic forms -/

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

theorem d_mul (p q:R):d (p*q)=p • d q+ q • d p:=by
  apply (PureCurve.differentials ℂ R).injective
  simp only [map_add,map_smul,d,PureCurve.linear,Derivation.leibniz]

theorem pull_d (f:R→ₐ[ℂ]B)(p:R):DeRham.pull f 1 (d p)=d (f p):=DeRham.pull_symbol ..

namespace Model
variable {D} {a:R}{b:S}(m:Model D a b)(c:ℂ)
variable (p:R)(v:S)(w:B)
include m

theorem clearsForms (t:f p-g v=w*f (west a c)):
    (f p*g (east b c)) • d (f (west a c))-(g v*f (west a c)) • d (g (east b c))=
    (f (west a c)*g (east b c)) • (w • d (f (west a c)) - (g v*f a) • d (g b)):=by
  have q:f p*g b-g v*g b=w*f (west a c)*g b:=by rw [←sub_mul,t]
  rw [←m.bind c,d_mul,smul_add,smul_sub,smul_smul,smul_smul,smul_smul,smul_smul]
  have s:f p*(f (west a c)*g b)-g v*f (west a c)*g b=f (west a c)*(f (west a c)*g b)*w:=by
    linear_combination f (west a c)*q
  have r:g v*f (west a c)*f (west a c)=f (west a c)*(f (west a c)*g b)*(g v*f a):=by
    linear_combination -g v*f (west a c)^2*m.unit
  rw [←s,←r,sub_smul];abel

theorem difference (t:f p-g v=w*f (west a c))(e:x∈O D.o)(l:get D.l (west a c) x≠0):
    log A h D.l p (west a c) x-log A h D.r v (east b c) x=
      form A h D.o (w • d (f (west a c))-(g v*f a) • d (g b)) x:=by
  have j:get D.r (east b c) x≠0:=by rw [←m.equal c e];exact mul_ne_zero l (right_ne_zero_of_mul ((m.inverse e).symm ▸ one_ne_zero))
  have k:=congrArg (fun η:F B=>form A h D.o η x) (m.clearsForms c p v w t)
  let η:=w • d (f (west a c))-(g v*f a) • d (g b)
  change _=form A h D.o (_ • η) x at k
  change _=form A h D.o η x
  rw [map_sub,Pi.sub_apply,scalar _ _ _ _ _ e,scalar _ _ _ _ _ e,scalar _ _ _ _ _ e,
    ←pull_d f,←pull_d g,natural _ _ _ _ _ D.wl _ e,natural _ _ _ _ _ D.wr _ e] at k
  simp only [get_mul,Pi.mul_apply,restrict _ _ _ D.wl _ e,restrict _ _ _ D.wr _ e] at k
  unfold log
  field_simp
  linear_combination k

end Model
end SharpPeriods.PurePrincipal
