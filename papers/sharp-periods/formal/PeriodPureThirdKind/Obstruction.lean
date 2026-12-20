module

public import PeriodPureThirdKind.Rational

@[expose] public section

/-! # The Čech obstruction to prescribing residues -/

noncomputable section
open CategoryTheory Function Set Filter AlgebraicGeometry
open scoped Topology Classical
namespace SharpPeriods.PureThirdKind
open PureCharts (SpaceOf Algebraic)
open PureDisk (Atlas)
open PurePrincipal PureResidueLift PureTangent PureLogarithm Schemes
open scoped AffineRings Schemes
variable {X:Schemes.Space} {R S:Type}[CommRing R][Algebra ℂ R][CommRing S][Algebra ℂ S]
    (A:Atlas (SpaceOf X))(h:Algebraic A)(u:affine R ⟶ X) [IsOpenImmersion u.left]

attribute [local instance] AlgebraicBundleRelative.scalar
variable {B:Type}[CommRing B][Algebra ℂ B] {f:R→ₐ[ℂ]B} {g:S→ₐ[ℂ]B}
    (D:PureDuo.Two X f g) {x:Point X}

variable {n:ℕ}

theorem obstruction (p:PureDuo.Row f g 1 n 1):
    ∃q:F B→ₗ[ℂ]ℂ,∀η,q η=0 ↔∃a b,DeRham.pull g 1 b-DeRham.pull f 1 a=η:=by
  obtain ⟨U,V,_,_,_,_,k,⟨H⟩,p⟩:=p
  have:=p.obstruction.finite
  let u:(V ⧸ k.range) ≃ₗ[ℂ] ℂ:=LinearEquiv.ofFinrankEq _ _ (p.obstruction.rank.trans (Module.finrank_self ℂ).symm)
  let q:=u.toLinearMap.comp (k.range.mkQ.comp H.j.toLinearMap)
  refine ⟨q,fun η=>?_⟩
  change u (k.range.mkQ (H.j η))=0 ↔_
  rw [map_eq_zero_iff u u.injective,←LinearMap.mem_ker,Submodule.ker_mkQ]
  constructor
  · rintro ⟨y,e⟩
    obtain ⟨⟨a,b⟩,rfl⟩:=H.w.surjective y
    exact ⟨a,b,H.j.injective ((H.eq _ _).trans e)⟩
  rintro ⟨a,b,rfl⟩
  exact ⟨H.w (a,b),(H.eq _ _).symm⟩

variable {A h D} [T1Space (Point X)]

theorem cancel {η:F B}{v:Values X}(j:Lifts A h D v η)(p:∃a b,DeRham.pull g 1 b-DeRham.pull f 1 a=η):
    Lifts A h D v 0:=by
  obtain ⟨a,b,rfl⟩:=p
  have d:=j.plus (PurePrincipal.regular A h D a b)
  rwa [add_zero,sub_add_sub_cancel,sub_self] at d

variable (A h D)

omit [T1Space (Point X)] in
theorem null :Lifts A h D 0 0:=by simpa using PurePrincipal.regular A h D 0 0

theorem index {a:R}{b:S}(m:Model D a b)(M:Finset (Point X))(v:Values X):
    ∃η,Lifts A h D (∑x∈M,v x • point x) η:=by
  induction M using Finset.induction_on with
  | empty=>simp only [Finset.sum_empty];exact ⟨0,null A h D⟩
  | insert x M k d=>
    obtain ⟨s,u⟩:=principal A h m x
    obtain ⟨t,w⟩:=d
    rw [Finset.sum_insert k]
    exact ⟨_,(u.scale (v x)).plus w⟩

theorem supported {a:R}{b:S}(m:Model D a b)(M:Finset (Point X))(v:Values X)(t:∀x∉M,v x=0):
    ∃η,Lifts A h D v η:=by
  have e:v=∑x∈M,v x • point x:=by
    funext y
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,point,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq]
    by_cases h:y∈M <;>simp [h,t]
  rw [e];exact index A h D m M v

end SharpPeriods.PureThirdKind
