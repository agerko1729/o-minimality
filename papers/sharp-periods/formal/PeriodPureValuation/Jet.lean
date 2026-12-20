module

public import PeriodPureAnalytic

@[expose] public section

/-! # Affine parameters and Kähler differentials -/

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
abbrev pull (a:R):=get u a ∘ A.chart x₀

@[simp] theorem value (a:R):pull A u v a z₀=v a:=by
  exact (congrArg (get u a) (pivot A x₀)).trans (see u a v)
include h in
theorem analytic (a:R):AnalyticAt ℂ (pull A u v a) z₀:=regular A h u ⟨v,rfl⟩ a

include h in
theorem differentiates:∃a:R,deriv (pull A u v a) z₀≠0:=by
  by_contra! d
  obtain ⟨B,_,_,s,_,r,t,l⟩:=h x₀
  have k:x₀∈O s:=⟨t z₀,((l z₀ (middle _ _)).1).trans (pivot _ _)⟩
  obtain ⟨b,a,n,m,q⟩:=PureCharts.rational u s r v k
  have t' (a:R):HasDerivAt (pull A u v a) 0 z₀:=by
    have e:=(analytic A h u v a).differentiableAt.hasDerivAt
    rwa [d] at e
  have w:pull A u v b z₀≠0:=(value A u v b).symm ▸ m
  have j:id=ᶠ[𝓝 z₀] (pull A u v a)/(pull A u v b)^n:=by
    filter_upwards [window A u (show x₀∈O u from ⟨v,rfl⟩),(t' b).continuousAt.eventually_ne w] with y hy e
    obtain ⟨r',hr⟩:=hy.2
    have s':=l y hy.1
    change y=get u a (A.chart x₀ y)/get u b (A.chart x₀ y)^n
    change get u b (A.chart x₀ y)≠0 at e
    rw [←hr,see] at e
    rw [←hr,see,see]
    exact s'.2.1.symm.trans (q r' (t y) e (hr.trans s'.1.symm))
  have g:=((t' a).div ((t' b).pow n) (pow_ne_zero n w)).congr_of_eventuallyEq j
  have o:=g.unique (hasDerivAt_id z₀)
  simp at o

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

open PureFiniteLine (I)
abbrev C (a:ℂ):R:=algebraMap ℂ R a

theorem d_centered (a:R):d (a-C (v a))=d a:=by
  apply (PureCurve.differentials ℂ R).injective
  simp [d,PureCurve.linear,C]

include h u in
theorem ideal :I v≠⊥:=by
  intro e
  obtain ⟨a,k⟩:=differentiates A h u v
  have b:a-C (v a)∈I v:=PureFiniteLine.centered v a
  have t:a-C (v a)=0:=e.le b
  have r:d a=0:=by
    rw [←d_centered v a,t];exact DeRham.symbol_base ℂ _ 0 0 (map_zero (algebraMap ℂ R)).symm
  apply k
  change PureLogarithm.D A x₀ (get u a)=0
  rw [←evaluationD A h u a ⟨v,rfl⟩,r,map_zero,Pi.zero_apply]

structure Jet where
  s:R
  w:R
  unit:v s=1
  origin:v w=0
  generates:∀a:R,v a=0→w ∣ s*a

include h u in
theorem jet (q:PureThirdKind.Parameters R):Nonempty (Jet v):=by
  obtain ⟨s,w,b,c,_,e⟩:=q v (ideal A h u v)
  exact ⟨⟨s,w,b,c,e⟩⟩

variable {v}(r:Jet v)
theorem expansion (a:R):∃t:R,∃m:F R,r.s^2 • d a=t • d r.w + r.w • m:=by
  let b:=a-C (v a)
  have z:v b=0:=PureFiniteLine.centered v a
  obtain ⟨j,k⟩:=r.generates b z
  have e:=congrArg d k
  rw [PurePrincipal.d_mul,PurePrincipal.d_mul,show d b=d a from d_centered v a] at e
  have l:r.s • d a=r.w • d j+j • d r.w - b • d r.s:=eq_sub_of_add_eq e
  refine ⟨r.s*j,r.s • d j - j • d r.s,?_⟩
  rw [pow_two,mul_smul,l,smul_sub,smul_smul _ b,k]
  module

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

theorem expand (η:F R):∃t:R,∃m:F R,r.s^2 • η=t • d r.w+r.w • m:=by
  obtain ⟨w,rfl⟩:=DeRham.symbol_surj ℂ η
  rw [DeRham.project_sum]
  have e (S:Finset (DeRham.Word R 1)):
      ∃t:R,∃m:F R,r.s^2 • (∑i∈S,w i • DeRham.symbol ℂ i)=t • d r.w+r.w • m:=by
    induction S using Finset.induction_on with
    | empty=>exact ⟨0,0,by simp⟩
    | @insert j s js ih=>
      obtain ⟨a,b,k⟩:=expansion r (j 0)
      obtain ⟨t,m,f⟩:=ih
      have y:DeRham.symbol ℂ j=d (j 0):=congrArg (DeRham.symbol ℂ) (funext fun i=>congrArg j (Subsingleton.elim i 0))
      refine ⟨w j*a+t,w j • b+m,?_⟩
      rw [Finset.sum_insert js,y,smul_add,smul_comm _ (w j),k,f]
      module
  exact e _

theorem eval (s:R)(η:F R):T (s • η) x₀=v s*T η x₀:=by rw [scalar A h u _ _ ⟨v,rfl⟩,see]

theorem test {η m:F R}{a:R}(e:r.s^2 • η=a • d r.w+r.w • m):T η x₀=v a*deriv (G r.w) z₀:=by
  have b:=congrArg (fun c=>T c x₀) e
  rw [eval,map_add,Pi.add_apply,eval,eval,map_pow,r.unit,r.origin,one_pow,one_mul,zero_mul,add_zero,
    evaluationD A h u _ ⟨v,rfl⟩] at b
  exact b

include h in
theorem parameter_ne:deriv (G r.w) z₀≠0:=by
  obtain ⟨a,k⟩:=differentiates A h u v
  obtain ⟨t,m,b⟩:=expansion r a
  intro l
  apply k
  change PureLogarithm.D A x₀ (get u a)=0
  rw [←evaluationD A h u a ⟨v,rfl⟩,test A h u r b,l,mul_zero]

include h in
theorem order:PurePole.Order (G r.w) z₀ 1:=
  PurePole.Order.one (analytic A h u v r.w) ((value A u v r.w).trans r.origin) (parameter_ne A h u r)

theorem divides (η:F R)(e:T η x₀=0):∃m:F R,r.s^3 • η=r.w • m:=by
  obtain ⟨t,b,k⟩:=expand r η
  rw [test A h u r k] at e
  obtain ⟨a,j⟩:=r.generates t ((mul_eq_zero.mp e).resolve_right (parameter_ne A h u r))
  refine ⟨a • d r.w+r.s • b,?_⟩
  rw [pow_succ',mul_smul,k,smul_add,smul_smul,j]
  module

end SharpPeriods.PureValuation
