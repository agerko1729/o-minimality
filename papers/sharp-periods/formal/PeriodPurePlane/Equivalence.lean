module

public import PeriodPurePlane.Parameters

@[expose] public section

/-! # Mutually inverse maps between the homogeneous chart and the monic model -/

noncomputable section
open Set Function
open scoped Classical
namespace SharpPeriods.PurePlane
open MvPolynomial
variable {A B:Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
    {n:ℕ}

open Koszul PureProj
variable {R:Type} [CommRing R] [Algebra ℂ R] {p:V R} {F:Poly}

open PureAdjunction (c y q)
variable (h:Presentation p F) (d:F.IsHomogeneous n)
    {S:Face (Fin 3)} {j:Fin 3} (hp:j∈S.val) {a b:A} {s:Polynomial A}

namespace Param
variable {hp} (B:Param p F S hp s)

theorem back_values (k):B.inverse h d (root s B.a B.b k)=ratios p S hp k:=by
  fin_cases k
  · exact (B.base h d _).trans B.left
  · exact (B.base h d _).trans B.right
  exact B.variable_eq h d

theorem toFrom : (B.inverse h d).comp (B.test h)=AlgHom.id ℂ _ := by
  refine pivot_ext _ _ _ _ j hp fun k=>?_
  change B.inverse h d (B.test h (ratios p S hp k))=_
  rw [B.values,B.back_values];rfl

theorem fromBase_eq : (B.test h).comp B.fromBase=c s:=by
  apply B.ext
  · rw [AlgHom.comp_apply,B.left,B.values];rfl
  rw [AlgHom.comp_apply,B.right,B.values];rfl

theorem fromTo : (B.test h).comp (B.inverse h d)=AlgHom.id ℂ _ := by
  apply AlgHom.ext
  intro z
  obtain ⟨v,rfl⟩:=PureAdjunction.onto s z
  change B.test h (B.inverse h d (q s v))=q s v
  induction v using Polynomial.induction_on' with
  | add f g a b=>rw [map_add,map_add,map_add,a,b]
  | monomial k r=>
    have a:B.test h (B.fromBase r)=c s r:=DFunLike.congr_fun (B.fromBase_eq h) r
    rw [←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_mul,map_mul,map_pow,map_pow,map_pow,
      PureAdjunction.q_C,PureAdjunction.q_X,B.base,B.variable_eq,a,B.values]
    rfl

def chart : patch p S≃ₐ[ℂ]PureAdjunction.A s :=
  AlgEquiv.ofAlgHom (B.test h) (B.inverse h d) (B.fromTo h d) (B.toFrom h d)

theorem frac (k):B.chart h d (ratios p S hp k)=root s B.a B.b k:=B.values h k

end Param
end SharpPeriods.PurePlane
