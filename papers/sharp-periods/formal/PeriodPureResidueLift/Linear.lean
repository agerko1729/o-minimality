module

public import PeriodPureResidueLift.Fibers

@[expose] public section

/-! # Residue calculus in conformal coordinates -/

noncomputable section
open CategoryTheory Function Set Filter AlgebraicGeometry
open scoped Topology Classical
namespace SharpPeriods.PureResidueLift
open PureCharts (SpaceOf Algebraic)
open PureDisk (Atlas)
open PureTangent PureLogarithm Schemes
open scoped AffineRings Schemes
variable {X:Schemes.Space} {R S:Type}[CommRing R][Algebra ℂ R][CommRing S][Algebra ℂ S]
    (A:Atlas (SpaceOf X))(h:Algebraic A)(u:affine R ⟶ X) [IsOpenImmersion u.left]

variable {x:Point X} {a b:Values X} {c r:ℂ}

abbrev Has (b:Values X)(x:Point X)(v:ℂ):=PurePole.Simple (density A b x) (center A x) v

theorem regular (k:AnalyticAt ℂ (density A b x) (center A x)):Has A b x 0:=
  ⟨_,k,Filter.Eventually.of_forall fun _ _=>by rw [zero_div,add_zero]⟩

theorem nil (x:Point X):Has A 0 x 0:=by
  apply regular A
  rw [show density A 0 x=0 from funext fun _=>zero_mul _]
  exact analyticAt_const

variable {A}
theorem Has.add (s:Has A a x c)(t:Has A b x r):Has A (a+b) x (c+r):=by
  obtain ⟨p,h,k⟩:=s
  obtain ⟨q,l,u⟩:=t
  refine ⟨p+q,h.add l,?_⟩
  filter_upwards [k,u] with z v w e
  rw [show density A (a+b) x z=density A a x z+density A b x z from add_mul ..,v e,w e,Pi.add_apply,add_div]
  ring

theorem Has.smul (s:Has A a x c)(d:ℂ):Has A (d • a) x (d*c):=by
  obtain ⟨p,h,k⟩:=s
  refine ⟨d • p,analyticAt_const.mul h,?_⟩
  filter_upwards [k] with z v e
  rw [show density A (d • a) x z=d*density A a x z from mul_assoc ..,v e,Pi.smul_apply,smul_eq_mul,mul_add,mul_div_assoc]

theorem Has.sub (s:Has A a x c)(t:Has A b x r):Has A (a-b) x (c-r):=by
  simpa only [neg_one_smul,neg_one_mul,sub_eq_add_neg] using s.add (t.smul (-1))

theorem deleted {x:Point X}{p:Point X→Prop}(t:∀ᶠy in 𝓝 x,y≠x→p y):
    ∀ᶠz in 𝓝 (center A x),z≠center A x→p (A.chart x z):=by
  have l:=middle A x
  rw [←pivot A x] at t
  filter_upwards [(A.chart x).open_source.mem_nhds l,((A.chart x).continuousAt l).eventually t] with z hz w e
  exact w fun j=>e ((A.chart x).injOn hz l j)

theorem Has.congr (s:Has A a x c)(t:∀ᶠy in 𝓝 x,y≠x→a y=b y):Has A b x c:=by
  obtain ⟨p,h,k⟩:=s
  refine ⟨p,h,?_⟩
  filter_upwards [k,deleted (A:=A) t] with z u e d
  rw [density,←e d]
  exact u d

theorem Has.unique (s:Has A a x c)(t:Has A a x r):c=r:=by
  obtain ⟨p,h,k⟩:=s
  obtain ⟨q,u,l⟩:=t
  let b:=center A x
  have d:AnalyticAt ℂ (fun z=>(p z-q z)*(z-b)) b:=(h.sub u).mul (analyticAt_id.sub analyticAt_const)
  have e:∀ᶠz in 𝓝 b,z≠b→(p z-q z)*(z-b)=r-c:=by
    filter_upwards [k,l] with z v w n
    have m:=(v n).symm.trans (w n)
    change p z+c/(z-b)=q z+r/(z-b) at m
    field_simp at m;linear_combination m
  have q:=PurePole.analytic_agreement d (analyticAt_const (v:=r-c)) e
  rw [sub_self,mul_zero] at q
  exact (sub_eq_zero.mp q.symm).symm

end SharpPeriods.PureResidueLift
