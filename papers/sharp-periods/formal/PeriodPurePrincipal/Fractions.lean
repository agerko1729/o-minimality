module

public import PeriodPurePrincipal.Difference

@[expose] public section

/-! # Rational one-forms and their analytic values -/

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

structure Fraction where
  top:F R
  q:R
  finite:(zeros u q).Finite

namespace Fraction
variable {u}(b t:Fraction u)

def values :Values X:=fun x=>form A h u b.top x/get u b.q x

theorem analytic (s:x∈O u)(l:get u b.q x≠0):AnalyticAt ℂ (density A (b.values A h) x) (center A x):=by
  have e:density A (b.values A h) x=density A (form A h u b.top) x/(get u b.q ∘ A.chart x):=by
    funext z;simp only [density,values,Pi.div_apply,comp_apply];ring
  rw [e]
  exact (PureTangent.analytic A h u _ s).div (PureTangent.regular A h u s _) (by rw [comp_apply,pivot];exact l)

def regular (u:affine R⟶X)(η:F R):Fraction u:=⟨η,1,by
  apply Set.finite_empty.subset
  rintro _ ⟨s,k⟩
  rw [view _ _ s,map_one] at k
  exact one_ne_zero k⟩

theorem equals (η:F R)(t:x∈O u):(regular u η).values A h x=form A h u η x:=by
  change _/get u 1 x=_
  rw [view _ _ t,map_one,div_one];rfl

def fromLog (u:affine R⟶X)(p q:R)(k:(zeros u q).Finite):Fraction u:=⟨p • d q,q,k⟩

theorem logarithm (p q:R)(k:(zeros u q).Finite)(w:x∈O u):
    (fromLog u p q k).values A h x=log A h u p q x:=by
  change form A h u (p • d q) x/get u q x=_
  rw [scalar _ _ _ _ _ w,mul_div_assoc]

def plus :Fraction u:=⟨b.q • t.top+t.q • b.top,b.q*t.q,by
  apply (b.finite.union t.finite).subset
  rintro y ⟨s,k⟩
  rw [get_mul] at k
  exact (mul_eq_zero.mp k).imp (fun e=>⟨s,e⟩) (fun e=>⟨s,e⟩)⟩

def scale (c:ℂ):Fraction u:=⟨c • b.top,b.q,b.finite⟩

theorem scale_value (c:ℂ):(b.scale c).values A h=c • b.values A h:=by
  funext y
  change form A h u (c • b.top) y/_=_
  rw [map_smul,Pi.smul_apply,smul_eq_mul,mul_div_assoc];rfl

theorem add_value (s:x∈O u)(e:get u b.q x≠0)(l:get u t.q x≠0):
    (b.plus t).values A h x=b.values A h x+t.values A h x:=by
  unfold values plus
  rw [map_add,Pi.add_apply,scalar _ _ _ _ _ s,scalar _ _ _ _ _ s,get_mul,Pi.mul_apply]
  field_simp;ring

theorem nonzero [T1Space (Point X)](s:x∈O u):∀ᶠy in 𝓝 x,y≠x→get u b.q y≠0:=by
  have t:x∉zeros u b.q \ {x}:=fun e=>e.2 rfl
  filter_upwards [b.finite.sdiff.isClosed.isOpen_compl.mem_nhds t,(opened u).mem_nhds s] with y hy h' l p
  exact hy ⟨⟨h',p⟩,l⟩

theorem merge [T1Space (Point X)]{p q:ℂ}(s:x∈O u)
    (k:Has A (b.values A h) x p)(l:Has A (t.values A h) x q):Has A ((b.plus t).values A h) x (p+q):=by
  apply (k.add l).congr
  filter_upwards [(opened u).mem_nhds s,b.nonzero s,t.nonzero s] with y hy hb ht v
  exact (b.add_value A h t hy (hb v) (ht v)).symm

end Fraction
end SharpPeriods.PurePrincipal
