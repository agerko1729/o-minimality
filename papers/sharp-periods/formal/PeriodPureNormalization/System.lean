module

public import PeriodPureNormalization.Integral
public import PeriodSpecializationDimension.Elimination

@[expose] public section

/-! # Linear systems preserving integrality and the irrelevant locus -/

noncomputable section
open Function Set
open scoped Classical
namespace SharpPeriods.PureNormalization
open MvPolynomial
variable {I R A:Type} [Fintype I] [CommRing R] [Algebra ℂ R] [CommRing A] [Algebra ℂ A] {d:ℕ}

variable (𝒜:ℕ→Submodule ℂ R) (p:I→R) {n:ℕ}

structure System (n:ℕ) where
  q : Fin n→R
  degree : ∀i,q i∈𝒜 1
  integral : ∀(K S:Type) [CommRing K] [Algebra ℂ K] [CommRing S] [Algebra ℂ S]
    [Algebra K S] [IsScalarTower ℂ K S] (f:R→ₐ[ℂ] S) (x:S),
    (∀i,IsIntegral K (x*f (q i))) → ∀i,IsIntegral K (x*f (p i))
  radical : ∀J:Ideal R,J.IsPrime → (∀i,q i∈J) → ∀i,p i∈J

def initial (h:∀i,p i∈𝒜 1) : System 𝒜 p (Fintype.card I) where
  q:=p ∘ (Fintype.equivFin I).symm
  degree _:=h _
  integral _ _ _ _ _ _ _ _ _ _ s i:=by simpa only [Function.comp_apply,Equiv.symm_apply_apply] using s (Fintype.equivFin I i)
  radical _ _ s i:=by simpa only [Function.comp_apply,Equiv.symm_apply_apply] using s (Fintype.equivFin I i)

variable {𝒜 p}
namespace System
variable (s:System 𝒜 p (n+1))

structure Relation where
  d:ℕ
  F:Poly (Fin (n+1))
  hom:F.IsHomogeneous d
  zero:aeval s.q F=0
  v:Fin (n+1)→ℂ
  pivot:v (Fin.last n)=1
  value:aeval v F=1

omit [Fintype I] in
theorem relation [GradedRing 𝒜] (e:¬Injective (eval s.q)):Nonempty s.Relation:=by
  obtain ⟨d,F,h,t,k⟩:=PureNormalization.relation 𝒜 s.q s.degree e
  obtain ⟨v,a,b⟩:=direction h (Fin.last n) k
  let c:ℂ:=aeval v F
  refine ⟨d,c⁻¹ • F,(homogeneousSubmodule _ _ _).smul_mem _ h,by rw [map_smul,t,smul_zero],v,a,?_⟩
  rw [map_smul,smul_eq_mul]
  exact inv_mul_cancel₀ b

namespace Relation
variable {s} (h:s.Relation)
def coord (i:Fin (n+1)):=s.q i-h.v i • s.q (Fin.last n)
omit [Fintype I] in
theorem last : h.coord (Fin.last n)=0:=by rw [coord,h.pivot,one_smul,sub_self]

omit [Fintype I] in
theorem radical {J:Ideal R} (u:J.IsPrime) (k:∀i:Fin n,h.coord i.castSucc∈J):∀i,s.q i∈J:=by
  have a (i):h.coord i∈J:=Fin.lastCases (by rw [h.last];exact J.zero_mem) k i
  let f:=Ideal.Quotient.mkₐ ℂ J
  let g:=Algebra.ofId ℂ (R ⧸ J)
  have e (i):f (s.q i)=f (s.q (Fin.last n))*g (h.v i):=by
    have v:f (h.coord i)=0:=Ideal.Quotient.eq_zero_iff_mem.mpr (a i)
    rw [coord,map_sub,sub_eq_zero,map_smul,Algebra.smul_def,mul_comm] at v
    exact v
  have l:=congrArg f h.zero
  rw [post,funext e,scale h.hom,←post,h.value,map_one,mul_one,←map_pow,map_zero] at l
  have z:s.q (Fin.last n)∈J:=u.mem_of_pow_mem _ (Ideal.Quotient.eq_zero_iff_mem.mp l)
  intro i
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change f (s.q i)=0
  rw [e,show f (s.q (Fin.last n))=0 from Ideal.Quotient.eq_zero_iff_mem.mpr z,zero_mul]

end Relation
end System
end SharpPeriods.PureNormalization
