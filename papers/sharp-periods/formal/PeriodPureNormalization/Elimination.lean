module

public import PeriodPureNormalization.System
public import PeriodSpecializationDimension.Elimination

@[expose] public section

/-! # Removing a dependent generator from a homogeneous linear system -/

noncomputable section
open Function Set
open scoped Classical
namespace SharpPeriods.PureNormalization
open MvPolynomial
variable {I R A:Type} [Fintype I] [CommRing R] [Algebra ℂ R] [CommRing A] [Algebra ℂ A] {d:ℕ}

variable (𝒜:ℕ→Submodule ℂ R) (p:I→R) {n:ℕ}

namespace System
variable {𝒜 p} {s:System 𝒜 p (n+1)} (h:s.Relation)
namespace Relation

omit [Fintype I] in
theorem integral (K S:Type) [CommRing K] [Algebra ℂ K] [CommRing S] [Algebra ℂ S]
    [Algebra K S] [IsScalarTower ℂ K S] (f:R→ₐ[ℂ] S) (x:S)
    (u:∀i:Fin n,IsIntegral K (x*f (h.coord i.castSucc))) :∀i,IsIntegral K (x*f (s.q i)):=by
  let a:=x*f (s.q (Fin.last n))
  let w:=fun i=>x*f (h.coord i)
  have k:∀i,IsIntegral K (w i):=Fin.lastCases (by unfold w;rw [last,map_zero,mul_zero];exact isIntegral_zero) u
  have e (i):w i+h.v i • a=x*f (s.q i):=by
    unfold w a
    rw [coord,map_sub,mul_sub,map_smul,mul_smul_comm,sub_add_cancel]
  have v:IsIntegral K a:=PureNormalization.integral h.hom h.v h.value w k a (by
    rw [funext e,scale h.hom,←post,h.zero,map_zero,mul_zero])
  intro i
  rw [←e]
  exact (k i).add (v.smul _)

def reduce : System 𝒜 p n where
  q i:=h.coord i.castSucc
  degree _:=(𝒜 1).sub_mem (s.degree _) ((𝒜 1).smul_mem _ (s.degree _))
  integral K S _ _ _ _ _ _ f x u:=s.integral K S f x (h.integral K S f x u)
  radical J a k:=s.radical J a (h.radical a k)

end Relation
end System

variable [Nontrivial R]
theorem empty (q:Fin 0→R):Injective (eval q):=by
  have h:∀f:Poly (Fin 0),∃a:ℂ,f=C a:=by
    intro f
    induction f using MvPolynomial.induction_on with
    | C a=>exact ⟨a,rfl⟩
    | add _ _ p q=>obtain ⟨u,rfl⟩:=p;obtain ⟨v,rfl⟩:=q;exact ⟨_,(map_add C u v).symm⟩
    | mul_X _ i _=>exact i.elim0
  intro x y e
  obtain ⟨a,rfl⟩:=h x;obtain ⟨b,rfl⟩:=h y
  rw [eval,aeval_C,aeval_C] at e
  rw [(algebraMap ℂ R).injective e]

theorem project [GradedRing 𝒜] (u:∀i,p i∈𝒜 1):
    ∃(n:ℕ)(s:System 𝒜 p n),Injective (eval s.q):=by
  suffices h:∀k:ℕ,System 𝒜 p k → ∃(n:ℕ)(s:System 𝒜 p n),Injective (eval s.q) from h _ (initial 𝒜 p u)
  intro k;induction k with
  | zero=>exact fun s=> ⟨0,s,empty s.q⟩
  | succ k ih=>
    intro s
    by_cases e:Injective (eval s.q)
    · exact ⟨_,s,e⟩
    exact ih (s.relation e).some.reduce

end SharpPeriods.PureNormalization
