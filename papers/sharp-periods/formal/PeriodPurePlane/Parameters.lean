module

public import PeriodPurePlane.Ratios

@[expose] public section

/-! # Algebra homomorphisms from a normalized plane configuration -/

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

abbrev root (s:Polynomial A) (a b:A) : V (PureAdjunction.A s) := ![c s a,c s b,y s]

theorem vanishes (e:s=cut a b F):aeval (root s a b) F=0:=by
  have v: q s (cut a b F)=0:= e ▸ PureAdjunction.q_f s
  rw [cut,compose,PureAdjunction.q_C,PureAdjunction.q_C,PureAdjunction.q_X] at v
  exact v

structure Param (p:V R) (F:Poly) (S:Face (Fin 3)) {j:Fin 3} (hp:j∈S.val) (s:Polynomial A) where
  a : A
  b : A
  eq : s=cut a b F
  pivot : root s a b j=1
  unit : ∀k∈S.val,IsUnit (root s a b k)
  fromBase : A→ₐ[ℂ]patch p S
  left : fromBase a=ratios p S hp 0
  right : fromBase b=ratios p S hp 1
  ext : ∀u v:A→ₐ[ℂ]PureAdjunction.A s, u a=v a → u b=v b → u=v

namespace Param
variable {hp} (B:Param p F S hp s)

abbrev forward : R→ₐ[ℂ]PureAdjunction.A s:=h.lift _ (vanishes B.eq)

theorem invertible : IsUnit (B.forward h (prodAt p S.val)):=by
  unfold prodAt;rw [map_prod]
  refine IsUnit.prod_iff.mpr fun k hk=>?_
  rw [forward,h.coordinate]
  exact B.unit k hk

abbrev test:=PureProj.evaluate p S (B.forward h) (B.invertible h)

theorem values (k):B.test h (ratios p S hp k)=root s B.a B.b k :=
  (PureProj.normalized p S _ _ _ _ hp ((h.coordinate ..).trans B.pivot)).trans (h.coordinate ..)

abbrev back:=Polynomial.aevalTower B.fromBase (ratios p S hp 2)

include h d in
theorem kernel : PureAdjunction.I s≤ RingHom.ker B.back.toRingHom:=by
  rw [PureAdjunction.ideal_eq,Ideal.span_le]
  refine singleton_subset_iff.mpr ?_
  change B.back s=0
  have t:=relation h d S hp
  have k: ![B.fromBase B.a,B.fromBase B.b,ratios p S hp 2]=ratios p S hp:=by
    rw [B.left,B.right];funext i;fin_cases i <;>rfl
  conv_lhs=>arg 2;rw [B.eq]
  rw [cut,compose]
  simpa only [back,Polynomial.aevalTower_C,Polynomial.aevalTower_X,k] using t

def inverse:PureAdjunction.A s→ₐ[ℂ]patch p S:=
  (q s).liftOfSurjective (PureAdjunction.onto s) B.back (B.kernel h d)

theorem base (r):B.inverse h d (c s r)=B.fromBase r:=by
  rw [←PureAdjunction.q_C,inverse,AlgHom.liftOfSurjective_apply,back,Polynomial.aevalTower_C]

theorem variable_eq:B.inverse h d (y s)=ratios p S hp 2:=by
  rw [←PureAdjunction.q_X,inverse,AlgHom.liftOfSurjective_apply,back,Polynomial.aevalTower_X]

end Param
end SharpPeriods.PurePlane
