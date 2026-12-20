module

public import PeriodPureTangent

@[expose] public section

/-! # Finiteness and interpolation for points over the affine line -/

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

abbrev P:=PureCurve.P
abbrev C (a:ℂ):R:=algebraMap ℂ R a

theorem pair (x y:Character R)(h:x≠y):∃v,x v=1 ∧ y v=0:=by
  obtain ⟨t,k⟩:∃t,x t≠y t:=by
    by_contra! e;exact h (AlgHom.ext e)
  refine ⟨(x t-y t)⁻¹ • (t-C (y t)),?_,?_⟩
  · simp [C,sub_ne_zero.mpr k]
  simp [C]

theorem isolate (x:Character R)(t:Finset (Character R)):∃v,x v=1 ∧ ∀y∈t,y≠x→y v=0:=by
  induction t using Finset.induction_on with
  | empty=>exact ⟨1,map_one _,by simp⟩
  | insert y t _ ih=>
    obtain ⟨v,p,q⟩:=ih
    rcases eq_or_ne x y with rfl|k
    · exact ⟨v,p,fun z e d=>q z ((Finset.mem_insert.mp e).resolve_left d) d⟩
    obtain ⟨w,h,l⟩:=pair x y k
    refine ⟨w*v,by rw [map_mul,p,h,mul_one],fun z e d=>?_⟩
    rcases Finset.mem_insert.mp e with rfl|b
    · rw [map_mul,l,zero_mul]
    rw [map_mul,q z b d,mul_zero]

variable [Algebra P R][IsScalarTower ℂ P R]
abbrev T (R:Type)[CommRing R][Algebra P R]:=algebraMap P R Polynomial.X
def fiber (R:Type)[CommRing R][Algebra ℂ R][Algebra P R](a:ℂ):Set (Character R):={x|x (T R)=a}

theorem project {a:ℂ}(p:fiber R a)(u:P):p.val (algebraMap P R u)=Polynomial.eval a u:=by
  have t:p.val.comp (IsScalarTower.toAlgHom ℂ P R)=Polynomial.aeval a:=
    Polynomial.algHom_ext (by rw [Polynomial.aeval_X];exact p.prop)
  exact (DFunLike.congr_fun t u).trans (Polynomial.coe_aeval_eq_eval a ▸ rfl)

theorem finite {J:Type}[Fintype J](b:Module.Basis J P R)(a:ℂ):(fiber R a).Finite:=by
  let g:=fun y:fiber R a=>fun i:J=>y.val (b i)
  have k:LinearIndependent ℂ g:=by
    rw [linearIndependent_iff']
    intro s c h i hi
    let x:=i.val
    obtain ⟨w,t,v⟩:=isolate x (s.image Subtype.val)
    have e (p:fiber R a):p.val w=∑j,Polynomial.eval a (b.repr w j)*g p j:=by
      nth_rw 1 [←b.sum_repr w]
      simp only [map_sum,Algebra.smul_def,map_mul,project,g]
    have l:∑p∈s,c p * p.val w=0:=by
      simp only [e,Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro j _
      simp_rw [mul_left_comm (c _) (Polynomial.eval _ _)]
      rw [←Finset.mul_sum]
      have q:=congrFun h j
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at q
      rw [q,mul_zero]
    rw [Finset.sum_eq_single i,show i.val w=1 from t,mul_one] at l
    · exact l
    · intro j hj d
      rw [v j (Finset.mem_image.mpr ⟨j,hj,rfl⟩) (fun e=>d (Subtype.ext e)),mul_zero]
    exact fun n=>(n hi).elim
  exact k.finite

end SharpPeriods.PureResidueLift
