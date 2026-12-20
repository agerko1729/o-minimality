module

public import PeriodPureValuation.Jet

@[expose] public section

/-! # Local orders and division by a parameter -/

noncomputable section
open CategoryTheory Function Set Filter AlgebraicGeometry
open scoped Topology Classical
namespace SharpPeriods.PureValuation
open PureCharts (Algebraic SpaceOf parameter cm)
open PureDisk (Atlas)
open PureLogarithm PureTangent AlgebraicBundleSheet Schemes
open AlgebraicBundleLine (Sheet)
open scoped AffineRings Schemes
variable {X:Schemes.Space} {R J:Type}[CommRing R][Algebra ℂ R]
    (A:Atlas (SpaceOf X))(h:Algebraic A)(u:affine R ⟶ X) [IsOpenImmersion u.left]

attribute [local instance] AlgebraicBundleRelative.scalar

variable (v:Character R)
local notation "x₀" => applyAt u v
local notation "z₀" => center A (applyAt u v)

variable {v}(r:Jet v)
local notation "T" => form A h u
local notation "G" => pull A u v

open PurePole (Order)
abbrev locus (η:F R):=density A (T η) x₀
local notation "L" => locus A h u (v:=v)

theorem locusAt (η:F R):AnalyticAt ℂ (L η) z₀:=PureTangent.analytic A h u η ⟨v,rfl⟩

theorem coeff (a:R)(η:F R):L (a • η)=ᶠ[𝓝 z₀] G a * L η:=by
  filter_upwards [window A u (show x₀∈O u from ⟨v,rfl⟩)] with z hz
  change T (a • η) (A.chart x₀ z)*_=_
  rw [scalar A h u _ _ hz.2,mul_assoc]
  rfl

def Near (w:ℂ)(a b:ℂ→ℂ):=∀ᶠz in 𝓝 w,z≠w→a z=b z
theorem Near.full {z:ℂ}{a b:ℂ→ℂ}(e:Near z a b) (t:AnalyticAt ℂ a z)(u:AnalyticAt ℂ b z):
    a=ᶠ[𝓝 z] b:=by
  have d:=PurePole.analytic_agreement t u e
  filter_upwards [e] with y h'
  by_cases k:y=z
  · subst y;exact d
  exact h' k

theorem nonzero {z:ℂ}{a:ℂ→ℂ}{n:ℕ}(w:Order a z n):∀ᶠy in 𝓝 z,y≠z→a y≠0:=
  w.derivative.choose_spec.2.mono fun _ e k=>(e k).1

omit [IsOpenImmersion u.left] in
theorem pull_mul (a b:R): G (a*b)=G a*G b:=by unfold pull;rw [get_mul];rfl

include h in
theorem decrement {s q b:R}{n:ℕ}(a:v s≠0)(e:s*q=r.w*b)(t:Order (G q) z₀ (n+1)):Order (G b) z₀ n:=by
  obtain ⟨k,hk,nk,q'⟩:=t
  obtain ⟨g,hg,ng,w'⟩:=order A h u r
  let l:=G s*k/g
  have hl:AnalyticAt ℂ l z₀:=((analytic A h u v s).mul hk).div hg ng
  have nl:l z₀≠0:=div_ne_zero (mul_ne_zero ((value A u v s).symm ▸ a) nk) ng
  refine ⟨l,hl,nl,Near.full ?_ (analytic A h u v b) (((analyticAt_id.sub analyticAt_const).pow n).mul hl)⟩
  have j:G s*G q=G r.w*G b:=by rw [←pull_mul,←pull_mul,e]
  filter_upwards [q',w',hg.continuousAt.eventually_ne ng] with z qz wz gz zz
  change G b z=(z-z₀)^n*(G s z*k z/g z)
  rw [←mul_div_assoc,eq_div_iff gz]
  apply mul_left_cancel₀ (sub_ne_zero.mpr zz)
  have i:=congrFun j z
  rw [Pi.mul_apply,Pi.mul_apply,qz,wz,pow_succ,pow_one] at i
  linear_combination -i

end SharpPeriods.PureValuation
end

noncomputable section
open CategoryTheory Function Set Filter AlgebraicGeometry
open scoped Topology Classical
namespace SharpPeriods.PureValuation
open PureCharts (Algebraic SpaceOf parameter cm)
open PureDisk (Atlas)
open PureLogarithm PureTangent AlgebraicBundleSheet Schemes
open AlgebraicBundleLine (Sheet)
open scoped AffineRings Schemes
variable {X:Schemes.Space} {R J:Type}[CommRing R][Algebra ℂ R]
    (A:Atlas (SpaceOf X))(h:Algebraic A)(u:affine R ⟶ X) [IsOpenImmersion u.left]

attribute [local instance] AlgebraicBundleRelative.scalar

variable (v:Character R)
local notation "x₀" => applyAt u v
local notation "z₀" => center A (applyAt u v)

variable {v}(r:Jet v)
local notation "T" => form A h u
local notation "G" => pull A u v

open PurePole (Order)
local notation "L" => locus A h u (v:=v)

def Regular (v:Character R)(η:F R)(q:R):=∃s:R,v s≠0 ∧∃m:F R,s • η=q • m

def Factors (η:F R)(q:R):=∃k,AnalyticAt ℂ k z₀ ∧ L η=ᶠ[𝓝 z₀] G q*k
local notation "B" => Factors A h u (v:=v)

theorem factors {η:F R}{q:R}(e:Regular v η q):B η q:=by
  obtain ⟨s,a,m,p⟩:=e
  have b:G s z₀≠0:=(value A u v s).symm ▸ a
  have d:=analytic A h u v s
  refine ⟨L m/G s,(locusAt A h u _).div d b,?_⟩
  have i: G s * L η=ᶠ[𝓝 z₀] G q * L m:=by
    have e:=coeff A h u (v:=v) s η
    rw [p] at e
    exact e.symm.trans (coeff A h u q m)
  filter_upwards [i,d.continuousAt.eventually_ne b] with z l t
  change L η z=G q z*(L m z/G s z)
  rw [←mul_div_assoc,eq_div_iff t,mul_comm]
  exact l

theorem removable {η:F R}{q:R}{n:ℕ}(t:Order (G q) z₀ n):
    B η q ↔ PurePole.Simple (L η/G q) z₀ 0:=by
  constructor
  · rintro ⟨k,a,e⟩
    refine ⟨k,a,?_⟩
    filter_upwards [e,nonzero t] with z l c b
    simp only [Pi.div_apply,l,Pi.mul_apply,zero_div,add_zero]
    exact mul_div_cancel_left₀ _ (c b)
  · rintro ⟨k,a,e⟩
    refine ⟨k,a,Near.full ?_ (locusAt A h u _) ((analytic A h u v q).mul a)⟩
    filter_upwards [e,nonzero t] with z l c b
    simpa only [Pi.mul_apply,Pi.div_apply,zero_div,add_zero,div_eq_iff (c b),mul_comm] using l b

end SharpPeriods.PureValuation
