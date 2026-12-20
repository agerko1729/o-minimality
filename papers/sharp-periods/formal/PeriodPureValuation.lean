module

public import PeriodPureValuation.Factors

@[expose] public section

/-! # Local algebraic and analytic regularity of a meromorphic differential -/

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

local notation "B" => Factors A h u (v:=v)

include r in
theorem regular {η:F R}{q:R}{n:ℕ}(t:Order (G q) z₀ n)(e:B η q):Regular v η q:=by
  induction n generalizing q η with
  | zero=>
    refine ⟨q,?_,η,rfl⟩
    intro d
    exact (Nat.lt_irrefl _) (t.pos ((value A u v q).trans d))
  | succ n ih=>
    obtain ⟨k,a,l⟩:=e
    have q':v q=0:=by
      obtain ⟨w,_,_,g⟩:=t
      simpa only [value,sub_self,zero_pow (Nat.succ_ne_zero _),zero_mul] using g.eq_of_nhds
    have η':T η x₀=0:=by
      have p:=l.eq_of_nhds
      rw [Pi.mul_apply,value,q',zero_mul,locus,density,pivot] at p
      exact (mul_eq_zero.mp p).resolve_right (jac_ne (middle _ _))
    let s:=r.s^3
    have unit:v s≠0:=by simp [s,r.unit]
    obtain ⟨b,u'⟩:=r.generates q q'
    let c:=r.s^2*b
    have p:s*q=r.w*c:=by unfold s c;rw [pow_succ,mul_assoc,u',mul_left_comm]
    obtain ⟨m,m'⟩:=divides A h u r η η'
    have j:G s*G q=G r.w*G c:=by rw [←pull_mul,←pull_mul,p]
    have f:B m c:=by
      refine ⟨k,a,Near.full ?_ (locusAt A h u _) ((analytic A h u v c).mul a)⟩
      have b:=coeff A h u (v:=v) s η
      rw [show s • η=r.w • m from m'] at b
      have g:= (coeff A h u r.w m).symm.trans b
      filter_upwards [g,l,nonzero (order A h u r)] with z gz lz wz z'
      apply mul_left_cancel₀ (wz z')
      have i:=congrFun j z
      simp only [Pi.mul_apply] at i gz lz ⊢
      rw [gz,lz,←mul_assoc,i,mul_assoc]
    obtain ⟨a',h',m'',i⟩:=ih (decrement A h u r unit p t) f
    refine ⟨a'*s,(map_mul v _ _).symm ▸ mul_ne_zero h' unit,s • m'',?_⟩
    rw [mul_smul,show s • η=r.w • m from m',smul_comm a',i,smul_smul,←p,mul_comm,mul_smul]

include r in
theorem criterion {η:F R}{q:R}{n:ℕ}(t:Order (G q) z₀ n):
    Regular v η q ↔ PurePole.Simple (L η/G q) z₀ 0:=by
  rw [←removable A h u t]
  exact ⟨factors _ _ _,regular _ _ _ r t⟩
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

structure Claims :Prop where
  parameters :∀{X:Schemes.Space}{R:Type}[CommRing R][Algebra ℂ R]
    (A:Atlas (SpaceOf X))(_h:Algebraic A)(u:affine R⟶X)[IsOpenImmersion u.left]
    (v:Character R),PureThirdKind.Parameters R →Nonempty (Jet v)
  analyticOrder :∀{X:Schemes.Space}{R:Type}[CommRing R][Algebra ℂ R]
    (A:Atlas (SpaceOf X))(h:Algebraic A)(u:affine R⟶X)[IsOpenImmersion u.left]
    (v:Character R)(r:Jet v),Order (pull A u v r.w) (center A (applyAt u v)) 1 ∧
    ∀(η:F R)(q:R)(n:ℕ),Order (pull A u v q) (center A (applyAt u v)) n→
      (Regular v η q ↔PurePole.Simple (locus A h u (v:=v) η/pull A u v q) (center A (applyAt u v)) 0)

theorem verified :Claims where
  parameters A h u _ v:= jet A h u v
  analyticOrder A h u _ _ r:= ⟨order A h u r,fun _ _ _ t=>criterion A h u r t⟩

end SharpPeriods.PureValuation
