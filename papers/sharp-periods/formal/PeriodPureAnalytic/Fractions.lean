module

public import PeriodPureAnalytic.Cech

@[expose] public section

/-! # Regular representatives and addition of algebraic differentials -/

noncomputable section
open CategoryTheory Function Set Filter AlgebraicGeometry
open scoped Topology Classical
namespace SharpPeriods.PureAnalytic
open PureCharts (Algebraic SpaceOf parameter cm)
open PureDisk (Atlas)
open PureLogarithm PureTangent AlgebraicBundleSheet Schemes
open AlgebraicBundleLine (Sheet)
open scoped AffineRings Schemes
variable {X:Schemes.Space} {R J:Type}[CommRing R][Algebra ℂ R]
    (A:Atlas (SpaceOf X))(h:Algebraic A)(u:affine R ⟶ X) [IsOpenImmersion u.left]

attribute [local instance] AlgebraicBundleRelative.scalar

open AlgebraicBundleCech

open PurePrincipal PureThirdKind

variable {Y:Space} {S B:Type}[CommRing S][Algebra ℂ S][CommRing B][Algebra ℂ B]
    {f:R→ₐ[ℂ]B} {g:S→ₐ[ℂ]B} (D:PureDuo.Two X f g)
    {b:Y⟶X} (T:Regions D.cover b) (p:X⟶affine ℂ) (e:range (along b)=∅)

variable {A h} {M:Finset (Point X)} {v:PureCup.V (SpaceOf X) 1}

theorem regular [T1Space (Point X)](E:Presentation X)(m:Presents A h E.D v):
    Represents A h E M (PureMarks.res (X:=SpaceOf X) M v) 0:=by
  have:T1Space (SpaceOf X):=inferInstanceAs (T1Space (Point X))
  obtain ⟨η,ξ,w,e,k,s,t⟩:=m
  have l:Log A ∅ w:=by
    intro x
    rcases covered E.D x with a|a
    · obtain ⟨g,g',q,_⟩:=s x a
      exact ⟨0,fun _=>rfl,local_zero q g'⟩
    obtain ⟨g,g',q,_⟩:=t x a
    exact ⟨0,fun _=>rfl,local_zero q g'⟩
  obtain ⟨d,m,r,eq,I⟩:=characterization.mp l
  have n (x:SpaceOf X):x∈PureMarks.W ∅:=by simp [PureMarks.W]
  refine ⟨d,⟨.regular _ η,.regular _ ξ,?_,?_,?_⟩,⟨fun _ _=>rfl,?_⟩,w,
    PureGerms.read (PureGerms.i _) k,fun x _=>r x (n x)⟩
  · simp only [Agrees,Fraction.regular,map_one,one_smul,smul_zero,sub_eq_zero]
    exact e
  · intro x hx
    obtain ⟨a,f',_,j⟩:=s x hx.1
    rw [Fraction.equals _ _ _ hx.1,←j]
    exact (integralD r (n x) f').symm
  · intro x hx
    obtain ⟨a,f',_,j⟩:=t x hx.1
    rw [Fraction.equals _ _ _ hx.1,←j]
    exact (integralD r (n x) f').symm
  intro x
  obtain ⟨a,ha,j⟩:=I x
  rw [eq x (n x)] at j
  exact ⟨a,ha,j.mono fun y hy _=>hy (n _)⟩

end SharpPeriods.PureAnalytic
end

noncomputable section
open CategoryTheory Function Set Filter AlgebraicGeometry
open scoped Topology Classical
namespace SharpPeriods.PureAnalytic
open PureCharts (Algebraic SpaceOf parameter cm)
open PureDisk (Atlas)
open PureLogarithm PureTangent AlgebraicBundleSheet Schemes
open AlgebraicBundleLine (Sheet)
open scoped AffineRings Schemes
variable {X:Schemes.Space} {R J:Type}[CommRing R][Algebra ℂ R]
    (A:Atlas (SpaceOf X))(h:Algebraic A)(u:affine R ⟶ X) [IsOpenImmersion u.left]

attribute [local instance] AlgebraicBundleRelative.scalar

open AlgebraicBundleCech

open PurePrincipal PureThirdKind

variable {Y:Space} {S B:Type}[CommRing S][Algebra ℂ S][CommRing B][Algebra ℂ B]
    {f:R→ₐ[ℂ]B} {g:S→ₐ[ℂ]B} (D:PureDuo.Two X f g)
    {b:Y⟶X} (T:Regions D.cover b) (p:X⟶affine ℂ) (e:range (along b)=∅)

variable {A h} {M:Finset (Point X)} {v:PureCup.V (SpaceOf X) 1}

variable {u}
theorem combine {s t:Fraction u} {a b:Values X}
    (k:built A h s a)(l:built A h t b):built A h (s.plus t) (a+b):=by
  rintro x ⟨v,w⟩
  change get u (s.q*t.q) x≠0 at w
  rw [get_mul,Pi.mul_apply,mul_ne_zero_iff] at w
  rw [Fraction.add_value A h s t v w.1 w.2,Pi.add_apply,k x ⟨v,w.1⟩,l x ⟨v,w.2⟩]

theorem add {E:Presentation X} {u v:PureMarks.H (X:=SpaceOf X) M} {a b:Values X}
    (k:Represents A h E M u a)(l:Represents A h E M v b):Represents A h E M (u+v) (a+b):=by
  obtain ⟨r,⟨s,t,e,p,q⟩,L,f,w,m⟩:=k
  obtain ⟨r',⟨s',t',e',p',q'⟩,L',f',w',m'⟩:=l
  have ee:=e.merge e'
  rw [zero_add] at ee
  refine ⟨r+r',⟨_,_,ee,combine p p',combine q q'⟩,⟨?_,?_⟩,f+f',w.add w',?_⟩
  · intro x hx;exact (congrArg₂ (·+·) (L.1 x hx) (L'.1 x hx)).trans (zero_add _)
  · intro x
    obtain ⟨j,hj,t⟩:=L.2 x
    obtain ⟨j',hj',t'⟩:=L'.2 x
    refine ⟨j+j',hj.add hj',?_⟩
    filter_upwards [t,t'] with y hy hy' z
    change (r _ + r' _)*_= (j y+j' y)+(a x+b x)*_
    rw [add_mul,add_mul]
    exact (congrArg₂ (·+·) (hy z) (hy' z)).trans (add_add_add_comm _ _ _ _)
  intro x hx
  obtain ⟨j,p,t⟩:=m x hx
  obtain ⟨j',p',t'⟩:=m' x hx
  refine ⟨j+j',p.add p',?_⟩
  filter_upwards [t,t'] with y hy hy'
  exact ⟨hy.1.add hy'.1,(hy.1.differentiableAt.hasDerivAt.add hy'.1.differentiableAt.hasDerivAt).deriv.trans
    (congrArg₂ (·+·) hy.2 hy'.2)⟩

end SharpPeriods.PureAnalytic
