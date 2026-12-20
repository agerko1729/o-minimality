module

public import PeriodPureNormalization.Coefficient

@[expose] public section

/-! # Integrality in a direction away from a homogeneous hypersurface -/

noncomputable section
open Function Set
open scoped Classical
namespace SharpPeriods.PureNormalization
open MvPolynomial
variable {I R A:Type} [Fintype I] [CommRing R] [Algebra ℂ R] [CommRing A] [Algebra ℂ A] {d:ℕ}

variable {F:Poly I} (dF:F.IsHomogeneous d) (v:I→ℂ)

include dF in
theorem direction (j:I) (h:F≠0):∃v:I→ℂ,v j=1 ∧ aeval v F≠0:=by
  by_contra! t
  have k:F*X j=0:=MvPolynomial.funext fun u=>by
    change aeval u (F*X j)=aeval u (0:Poly I)
    rw [map_mul,aeval_X,map_zero]
    by_cases e:u j=0
    · rw [e,mul_zero]
    have y:(fun i=>u j*(u i/u j))=u:=funext fun _=>mul_div_cancel₀ _ e
    have z:=scale dF (fun i=>u i/u j) (u j)
    rw [y,t (fun i=>u i/u j) (div_self e),mul_zero] at z
    rw [z,zero_mul]
  exact mul_ne_zero h (X_ne_zero _) k

variable {K:Type} [CommRing K] [Algebra ℂ K] [Algebra K A] [IsScalarTower ℂ K A]

include dF in
theorem direct (h:aeval v F=1) (w:I→K) (a:A)
    (u:aeval (fun i=>algebraMap K A (w i)+v i • a) F=0):IsIntegral K a:=by
  let i:=Algebra.ofId ℂ K
  let G:=aeval (parameter w (fun j=>i (v j))) F
  have t:Bound d G 1:=by
    have k:=leading w (fun j=>i (v j)) dF
    rw [←post,h,map_one] at k
    exact k
  refine ⟨G,Polynomial.monic_of_natDegree_le_of_coeff_eq_one d t.deg t.top,?_⟩
  let f:Polynomial K→ₐ[ℂ] A:=(Polynomial.aeval a).restrictScalars ℂ
  change f G=0
  have e (j):f (parameter w (fun k=>i (v k)) j)=algebraMap K A (w j)+v j • a:=by
    change Polynomial.aeval a (Polynomial.C (w j)+Polynomial.C (algebraMap ℂ K (v j))*Polynomial.X)=_
    rw [map_add,map_mul,Polynomial.aeval_C,Polynomial.aeval_C,Polynomial.aeval_X,
      ←IsScalarTower.algebraMap_apply ℂ K A,Algebra.smul_def]
  rw [show f G=aeval (fun j=>f (parameter w (fun k=>i (v k)) j)) F from post ..,funext e,u]

include dF in
theorem integral (h:aeval v F=1) (w:I→A) (hw:∀i,IsIntegral K (w i)) (a:A)
    (u:aeval (fun i=>w i+v i • a) F=0):IsIntegral K a:=by
  let Z:=integralClosure K A
  let b:I→Z:=fun j=>⟨w j,hw j⟩
  exact isIntegral_trans a (direct dF v h b a u)

end SharpPeriods.PureNormalization
