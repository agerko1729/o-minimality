module

public import PeriodPureNormalization
public import PeriodPureExtension

@[expose] public section

/-! # Two distinguished linear forms in an enlarged set of homogeneous generators -/

noncomputable section
open Set
open Function (Injective Surjective)
open scoped Classical
namespace SharpPeriods.PureProjection
open PureNormalization (Poly eval System)
open PureCurve (P L)
variable {I R:Type} [CommRing R] [Algebra ℂ R] (p:I→R) (i j:I)

structure Direction : Prop where
  west : ∀c:ℂ,p i≠c • p j
  east : ∀c:ℂ,p j≠c • p i
  integral : ∀(K S:Type) [CommRing K] [Algebra ℂ K] [CommRing S] [Algebra ℂ S]
    [Algebra K S] [IsScalarTower ℂ K S] (f:R→ₐ[ℂ] S) (x:S),
    IsIntegral K (x*f (p i)) → IsIntegral K (x*f (p j)) → ∀k,IsIntegral K (x*f (p k))
  radical : ∀J:Ideal R,J.IsPrime → p i∈J → p j∈J → ∀k,p k∈J

namespace Direction
variable {p i j} (h:Direction p i j)
include h

theorem flip : Direction p j i where
  west:=h.east
  east:=h.west
  integral K S _ _ _ _ _ _ f x a b:=h.integral K S f x b a
  radical J t a b:=h.radical J t b a

theorem distinct : i≠j:=fun t=>h.west 1 (by rw [t,one_smul])
theorem nonzero : p i≠0:=by simpa only [zero_smul] using h.west 0

end Direction

theorem independent {a b:Fin 2} (q:Fin 2→R) (e:Injective (eval q)) (h:a≠b) (c:ℂ):q a≠c • q b:=by
  intro k
  have t:(MvPolynomial.X a:Poly (Fin 2))=c • MvPolynomial.X b:=e (by
    change MvPolynomial.aeval q _= MvPolynomial.aeval q _
    rw [map_smul,MvPolynomial.aeval_X,MvPolynomial.aeval_X,k])
  let x:Fin 2→ℂ:=fun i=>if i=a then 1 else 0
  have v:=congrArg (eval x) t
  simp [eval,x,Ne.symm h] at v

open MvPolynomial (aeval)
variable [Fintype I] {𝒜:ℕ→Submodule ℂ R} {p} (s:System 𝒜 p 2)

abbrev Index (I:Type) [Fintype I]:=Fin (2+Fintype.card I)
abbrev l:I→Index I:=Fin.natAdd 2 ∘ Fintype.equivFin I
abbrev r:Fin 2→Index I:=Fin.castAdd (Fintype.card I)
def vector:Index I→R:=Fin.append s.q (p ∘ (Fintype.equivFin I).symm)

theorem added (v):vector s (r v)=s.q v:=Fin.append_left ..
theorem old (k):vector s (l k)=p k:=by
  rw [vector,l,Function.comp_apply,Fin.append_right,Function.comp_apply,Equiv.symm_apply_apply]

theorem all (U:R→Prop) (a:∀j,U (s.q j)) (b:∀i,U (p i)):∀k,U (vector s k):=by
  refine Fin.addCases (fun i=>?_) (fun i=>?_)
  · rw [vector,Fin.append_left];exact a _
  rw [vector,Fin.append_right];exact b _

theorem degree (u:∀i,p i∈𝒜 1):∀k,vector s k∈𝒜 1:=all s _ s.degree u

theorem onto (v:Surjective (eval p)):Surjective (eval (vector s)):=by
  intro x
  obtain ⟨G,rfl⟩:=v x
  refine ⟨MvPolynomial.rename l G,?_⟩
  change aeval (vector s) (MvPolynomial.rename l G)=_
  rw [MvPolynomial.aeval_rename,show vector s ∘ l=p from funext (old s)]

theorem directions (e:Injective (eval s.q)):Direction (vector s) (r 0) (r 1) where
  west:=by rw [added,added];exact independent _ e (by decide)
  east:=by rw [added,added];exact independent _ e (by decide)
  integral K S _ _ _ _ _ _ f x a b:=by
    rw [added] at a b
    have t:∀i,IsIntegral K (x*f (s.q i)):=by intro i;fin_cases i <;>assumption
    exact all s (fun u=>IsIntegral K (x*f u)) t (s.integral K S f x t)
  radical J h a b:=by
    rw [added] at a b
    have t:∀i,s.q i∈J:=by intro i;fin_cases i <;>assumption
    exact all s (fun u=>u∈J) t (s.radical J h t)

end SharpPeriods.PureProjection
