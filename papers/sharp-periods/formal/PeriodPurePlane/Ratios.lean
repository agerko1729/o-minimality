module

public import PeriodPurePlane.Reciprocal

@[expose] public section

/-! # The plane equation on the degree-zero part of a homogeneous localization -/

noncomputable section
open Set Function
open scoped Classical
namespace SharpPeriods.PurePlane
open MvPolynomial
variable {A B:Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
    {n:ℕ}

open Koszul PureProj
variable {R:Type} [CommRing R] [Algebra ℂ R] {p:V R} {F:Poly}

abbrev evalAt (u:V A):Poly→ₐ[ℂ]A:=aeval u

structure Presentation (p:V R) (F:Poly) : Prop where
  onto : Surjective (evalAt p)
  equation : ∀G:Poly,aeval p G=0 ↔ F ∣ G

namespace Presentation
variable (h:Presentation p F)

include h in
theorem zero : aeval p F=0:=(h.equation _).mpr dvd_rfl

variable (u:V A) (hu:aeval u F=0)

include h hu in
theorem kernel : RingHom.ker (evalAt p).toRingHom ≤ RingHom.ker (evalAt u).toRingHom:=by
  intro G hG
  obtain ⟨t,rfl⟩:=(h.equation _).mp hG
  change aeval u (F*t)=0
  rw [map_mul,hu,zero_mul]

def lift:R→ₐ[ℂ] A:=(evalAt p).liftOfSurjective h.onto (evalAt u) (h.kernel u hu)

theorem coordinate (j):h.lift u hu (p j)=u j:=by
  rw [←aeval_X (R:=ℂ) p j,lift,AlgHom.liftOfSurjective_apply,aeval_X]

end Presentation

abbrev ratios (p:V R) (S:Face (Fin 3)) {j:Fin 3} (hp:j∈S.val):V (patch p S):=
  fun i=>Proj.frac ℂ p S i j hp

variable (h:Presentation p F) (d:F.IsHomogeneous n)
    (S:Face (Fin 3)) {j:Fin 3} (hp:j∈S.val)

include h d in
theorem relation : aeval (ratios p S hp) F=0:=by
  let f:patch p S→ₐ[ℂ]Proj.Loc p S:=(Proj.chart ℂ p S).val
  let g:R→ₐ[ℂ]Proj.Loc p S:=IsScalarTower.toAlgHom ℂ R _
  have k:(fun i=>Proj.coord p S j*f (ratios p S hp i))=(fun i=>g (p i)):=by
    funext i;rw [mul_comm];exact Proj.clear p S i j hp
  have b:Proj.coord p S j ^ n*f (aeval (ratios p S hp) F)=0:=by
    rw [post,←scaling d,k,←post,h.zero,map_zero]
  have a:f (aeval (ratios p S hp) F)=0:=((Proj.unit p S hp).pow n).mul_left_cancel (b.trans (mul_zero _).symm)
  exact Subtype.ext a

end SharpPeriods.PurePlane
