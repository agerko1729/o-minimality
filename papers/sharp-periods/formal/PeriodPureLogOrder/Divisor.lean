module

public import PeriodPureValuation
public import PeriodPurePunctured

@[expose] public section

/-! # Local algebraic order and residue of a differential -/

noncomputable section
open CategoryTheory Function Set Filter AlgebraicGeometry
open scoped Topology Classical
namespace SharpPeriods.PureLogOrder
open PureValuation
open PureResidueLift (Has)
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

open PurePole (Simple)
abbrev principal (η:F R)(q:R)(c:ℂ):=r.w • η - (algebraMap ℂ R c*q) • d r.w

def Local (η:F R)(q:R)(c:ℂ):=Regular v (principal r η q c) (r.w*q)
abbrev fraction (η:F R)(q:R):=T η / get u q

theorem density_fraction (η:F R)(q:R):
    density A (fraction A h u η q) x₀=L η/G q:=by
  ext z
  exact div_mul_eq_mul_div (T η (A.chart x₀ z)) (G q z) (jac A x₀ z)

include h in
theorem product {q:R}{n:ℕ}(t:Order (G q) z₀ n):Order (G (r.w*q)) z₀ (1+n):=by
  obtain ⟨a,b,c,e⟩:=order A h u r
  obtain ⟨f,g,k,l⟩:=t
  refine ⟨a*f,b.mul g,mul_ne_zero c k,?_⟩
  rw [pull_mul]
  filter_upwards [e,l] with z i j
  rw [Pi.mul_apply,i,j,pow_add,Pi.mul_apply,mul_mul_mul_comm]

theorem equation (η:F R)(q:R)(c:ℂ){n:ℕ}(t:Order (G q) z₀ n):
    Near z₀ (L (principal r η q c)/G (r.w*q))
      (L η/G q - density A (PureResidueLift.log A h u (algebraMap ℂ R c) r.w) x₀):=by
  filter_upwards [nonzero t,nonzero (order A h u r),window A u (show x₀∈O u from ⟨v,rfl⟩)]
    with z a b k z'
  have i:get u q (A.chart x₀ z)≠0:=a z'
  have j:get u r.w (A.chart x₀ z)≠0:=b z'
  simp only [principal,locus,PureValuation.pull,density,PureResidueLift.log,Pi.sub_apply,Pi.div_apply,Function.comp_apply,
    map_sub,scalar A h u _ _ k.2,get_mul,Pi.mul_apply]
  field_simp

theorem subtract {x c:ℂ}{f g u:ℂ→ℂ}(e:Near x u (f-g))(t:Simple g x c):
    Simple u x 0 ↔Simple f x c:=by
  obtain ⟨k,a,b⟩:=t
  constructor
  · rintro ⟨l,p,m⟩
    refine ⟨l+k,p.add a,?_⟩
    filter_upwards [e,b,m] with z hz bz mz w
    have i:=hz w
    rw [Pi.sub_apply,bz w,mz w,zero_div,add_zero] at i
    rw [Pi.add_apply,add_assoc,i,sub_add_cancel]
  rintro ⟨l,p,m⟩
  refine ⟨l-k,p.sub a,?_⟩
  filter_upwards [e,b,m] with z hz bz mz w
  rw [hz w,Pi.sub_apply,Pi.sub_apply,bz w,mz w,zero_div,add_zero,add_sub_add_right_eq_sub]

theorem local_iff {η:F R}{q:R}{n:ℕ}(c:ℂ)(t:Order (G q) z₀ n):
    Local r η q c ↔ Has A (fraction A h u η q) x₀ c:=by
  have b:=PureResidueLift.pole A h u (algebraMap ℂ R c) r.w (show x₀∈O u from ⟨v,rfl⟩) (order A h u r)
  rw [see,v.commutes,Nat.cast_one,mul_one] at b
  change _ ↔ Simple (density A (fraction A h u η q) x₀) _ _
  rw [density_fraction,Local,PureValuation.criterion A h u r (product A h u r t)]
  exact subtract (equation A h u r η q c t) b

end SharpPeriods.PureLogOrder
end

noncomputable section
open CategoryTheory Function Set Filter AlgebraicGeometry
open scoped Topology Classical
namespace SharpPeriods.PureLogOrder
open PureValuation
open PureResidueLift (Has)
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

open PureThirdKind (Presentation built AlgebraicForm)
open PurePrincipal (Fraction Agrees)
variable [T1Space (Point X)]

def Residues {u:affine R⟶X}(s:Fraction u)(a:Values X):=
  ∀v:Character R,Nonempty (Jet v) ∧ ∀r:Jet v,
    Local r s.top s.q (a (applyAt u v)) ∧ (a (applyAt u v)=0 ↔ Regular v s.top s.q)

theorem comparison (s:Fraction u)(a:Values X)(p:PureThirdKind.Parameters R):
    Residues s a ↔ PureResidueLift.Supports A u (s.values A h) a:=by
  constructor
  · rintro l _ ⟨v,rfl⟩
    obtain ⟨⟨r⟩,e⟩:=l v
    obtain ⟨n,t⟩:=PureResidueLift.finite_order A h u _ ⟨v,rfl⟩ s.finite
    exact (local_iff A h u r _ t).mp (e r).1
  intro l v
  refine ⟨jet A h u v p,fun r=>?_⟩
  obtain ⟨n,t⟩:=PureResidueLift.finite_order A h u _ ⟨v,rfl⟩ s.finite
  have e:Has A (fraction A h u s.top s.q) (applyAt u v) (a (applyAt u v)):=l _ ⟨v,rfl⟩
  refine ⟨(local_iff A h u r _ t).mpr e,?_⟩
  rw [criterion A h u r t,←density_fraction]
  exact ⟨fun z=>z ▸ e,fun k=>PureResidueLift.Has.unique e k⟩

theorem weak {M:Finset (Point X)}{b a:Values X}(q:LogForm A M b a):PurePole.Weak A b a:=by
  intro x
  obtain ⟨k,l,f⟩:=q.2 x
  refine ⟨k,l,?_⟩
  have e:∀ᶠy in 𝓝 x,y≠x→y∉M:=by
    have p:x∉(M:Set (Point X))\{x}:=fun l=>l.2 rfl
    filter_upwards [M.finite_toSet.sdiff.isClosed.isOpen_compl.mem_nhds p] with y cy n i
    exact cy ⟨i,n⟩
  filter_upwards [f,PureResidueLift.deleted (A:=A) e] with z d t w
  exact (d (t w)).trans (congrArg _ (div_eq_mul_inv _ _).symm)

theorem residues (s:Fraction u)(p:PureThirdKind.Parameters R){M:Finset (Point X)}{b a:Values X}
    (q:LogForm A M b a)(t:built A h s b):Residues s a:=by
  refine (comparison A h u s a p).mpr fun x k=>PureResidueLift.Has.congr (weak A q x) ?_
  filter_upwards [PureThirdKind.near_good s k] with y hy n
  exact t _ (hy n)

end SharpPeriods.PureLogOrder
