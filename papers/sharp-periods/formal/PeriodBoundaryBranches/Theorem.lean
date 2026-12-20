module

public import PeriodBoundaryAtlas.Theorem
public import PeriodBoundaryPoints.Theorem

@[expose] public section

/-!
# Testing the geometric generic statement on complex points
-/

namespace SharpPeriods.BoundaryBranches

open Set Function

set_option autoImplicit false

noncomputable section

/-!
## Semilinear comparison and separation of the irreducible components
-/

section d55base

open scoped Classical
open BoundaryPoints (Line)
variable (E K:Type)[Field E][CommRing K][Algebra E K]
/-- The function field is rational on each component, and the
relative closed subset contains no component. -/
def Good (H:Ideal K):Prop:=∀p∈minimalPrimes K, Line E (K⧸p) ∧ ¬H≤p

variable {E K}{F L:Type}[Field F][CommRing L][Algebra F L]
  {H:Ideal K}(f:Good E K H)(a:E≃+*F)(b:K≃+*L)
  (h:∀x,b (algebraMap E K x)=algebraMap F L (a x))

include f h in
theorem Good.transfer:Good F L (H.map b.toRingHom):=by
  intro p hp
  let q:=p.comap b.toRingHom
  have hq:q∈minimalPrimes K:=by
    have v:=Ideal.minimalPrimes_comap_of_surjective (f:=b.toRingHom) b.surjective hp
    rw [Ideal.comap_bot_of_injective b.toRingHom b.injective] at v
    exact v
  obtain ⟨g,k⟩:=f q hq
  let w:=Ideal.quotientEquiv q p b (Ideal.map_comap_of_surjective b.toRingHom b.surjective p).symm
  refine ⟨g.transfer a w (fun x=>?_ ), fun t=>k (Ideal.map_le_iff_le_comap.mp t)⟩
  dsimp only [w]
  erw [←Ideal.Quotient.mk_algebraMap E q,Ideal.quotientEquiv_mk,h,Ideal.Quotient.mk_algebraMap]

variable {R:Type}[CommRing R]
abbrev Index (R:Type)[CommRing R]:=↥(minimalPrimes R)
theorem separate [Fintype (Index R)](i:Index R):
    ∃c:R,c∉i.val ∧ ∀j:Index R,i≠j→c∈j.val:=by
  have not_le (j:Index R)(hj:j≠i):¬ (j.val ≤ i.val):=by
    intro t
    exact hj (Subtype.ext (le_antisymm t (i.prop.2 j.prop.1 t)))
  have :=i.prop.isPrime
  choose w h₁ h₂ using fun j:{j:Index R//j≠i}=>Set.not_subset.mp (not_le j.val j.prop)
  refine ⟨∏j,w j,?_,fun j hj=>?_⟩
  · intro a
    obtain ⟨v,_,hv⟩:=Ideal.IsPrime.prod_mem_iff.mp a
    exact h₂ v hv
  exact j.val.mem_of_dvd (Finset.dvd_prod_of_mem w (Finset.mem_univ ⟨j,hj.symm⟩)) (h₁ ⟨j,hj.symm⟩)

theorem nil {c:R}(h:∀i:Index R,c∈i.val):IsNilpotent c:=by
  have t:c∈(⊥:Ideal R).radical:=by
    rw [←Ideal.sInf_minimalPrimes]
    exact Ideal.mem_sInf.mpr (fun p hp=>h ⟨p,hp⟩)
  exact t

end d55base

/-!
## A conductor supported on exactly one moving branch
-/

section d55choose

open scoped Classical TensorProduct
open BoundaryAffine (T right)
open BoundaryParameter (reduced π)
open BoundaryAtlas (Branch Data)
open BoundarySum (Line)
open BoundaryLefschetz (restrictR)
variable (A R E:Type)[CommRing A][CommRing R][Field E][Algebra ℂ A][Algebra ℂ R][Algebra ℂ E]
  [Algebra A R][Algebra A E][IsScalarTower ℂ A R][IsScalarTower ℂ A E]
local notation "K" => reduced A R E
local notation "Q" => π A R E
variable (I:Ideal R)
def Split:=Good E K (I.map (restrictR A R E))
def Presentation:Prop:=∃(ι:Type)(_ :Fintype ι)(L:ι→Line E)(u:∀i,T A R E→ₐ[E](L i).P.Ring),
    Nonempty (Data I L u)

variable [Algebra.FiniteType ℂ R][IsAlgClosed E]
theorem component [Fintype (Index K)](h:Split A R E I)(i:Index K):
    ∃(L:Line E)(u:T A R E→ₐ[E]L.P.Ring)(D:Branch I L.M u),
      (∀v,u v=0 ↔ Q v∈i.val) ∧ ∀j:Index K,i≠j→Q D.c∈j.val:=by
  obtain ⟨⟨hd,⟨e⟩⟩,hI⟩:=h _ i.prop
  have:=hd
  have:=Algebra.FiniteType.of_restrictScalars_finiteType ℂ A R
  obtain ⟨U⟩:=BoundaryParameter.rational e
  obtain ⟨d,hi,hj⟩:=separate i
  obtain ⟨t,ht⟩:=(show Surjective Q from Ideal.Quotient.mk_surjective) d
  let p:=Ideal.Quotient.mkₐ E i.val
  let q:=p.comp Q
  have hq:Surjective q:=(show Surjective p from Ideal.Quotient.mk_surjective).comp Ideal.Quotient.mk_surjective
  have h₁ (v):q v=0 ↔ Q v∈i.val:=Ideal.Quotient.eq_zero_iff_mem
  have hz:q t≠0:=mt (h₁ t).mp (ht ▸ hi)
  obtain ⟨v,hv,he⟩:=Set.not_subset.mp (mt Ideal.map_le_iff_le_comap.mpr hI)
  let a:=right A R E v
  have ha:q a≠0:=mt (h₁ a).mp he
  obtain ⟨m,M,b,g,hb,r,k,hk⟩:=BoundaryParameter.choose_marks U _ (mul_ne_zero ha hz)
  obtain ⟨c,hc⟩:=hq b
  let u:=U.a.comp q
  have ec:u c=U.a b:=congrArg U.a hc
  have hc₁:u a ∣ u c:=(dvd_mul_right _ (u t)).trans (by rw [ec,←map_mul];exact hb)
  have hc₂:u t ∣ u c:=(dvd_mul_left _ (u a)).trans (by rw [ec,←map_mul];exact hb)
  let D:Branch I M u:=
    {finite:=U.finite.comp (RingHom.Finite.of_surjective _ hq)
     c:=t*c
     conductor x:=by
       obtain ⟨w,hw⟩:=g x
       obtain ⟨y,hy⟩:=hq w
       exact ⟨t*y,by rw [map_mul,map_mul,show u y=U.a w from congrArg U.a hy,hw,ec,mul_assoc]⟩
     small:=⟨v,hv,hc₁.trans (by rw [map_mul];exact dvd_mul_left _ _)⟩
     divides:=(ec.symm ▸ r).trans (by rw [map_mul];exact dvd_mul_left _ _)
     power:=⟨k+k,by
       rw [map_mul,pow_add]
       exact mul_dvd_mul (hc₂.trans (ec.symm ▸ hk)) (ec.symm ▸ hk)⟩
     tests a':=by
       by_cases H:BoundaryAffine.marked I M u a'
       · exact .inl H
       obtain ⟨w,hw⟩:=not_forall.mp H
       obtain ⟨z,hz'⟩:=not_forall.mp hw
       exact .inr ⟨w,z,isUnit_iff_ne_zero.mpr hz'⟩}
  refine ⟨⟨_,_,_,M⟩,u,D,fun w=>(map_eq_zero_iff U.a U.inj).trans (h₁ w),fun j ej=>?_⟩
  change Q (t*c)∈j.val
  rw [map_mul,ht]
  exact j.val.mul_mem_right _ (hj _ ej)

end d55choose

/-!
## Finite simultaneous algebraic normalization over a geometric fiber
-/

section d55joint

open scoped Classical TensorProduct
open BoundaryAffine (T right)
open BoundaryParameter (reduced π)
open BoundaryAtlas (Branch Data)
open BoundarySum (Line)
open BoundaryLefschetz (restrictR)
variable (A R E:Type)[CommRing A][CommRing R][Field E][Algebra ℂ A][Algebra ℂ R][Algebra ℂ E]
  [Algebra A R][Algebra A E][IsScalarTower ℂ A R][IsScalarTower ℂ A E]
local notation "K" => reduced A R E
local notation "Q" => π A R E
variable (I:Ideal R)

variable [Algebra.FiniteType ℂ R][IsAlgClosed E]
theorem certificate (h:Split A R E I):Presentation A R E I:=by
  have:=Algebra.FiniteType.of_restrictScalars_finiteType ℂ A R
  have:=Algebra.FiniteType.isNoetherianRing E K
  let _:= (minimalPrimes.finite_of_isNoetherianRing K).fintype
  choose L u D hd hs using component A R E I h
  refine ⟨Index K,inferInstance,L,u,⟨⟨D,?_,fun i j e=>(hd j _).mpr (hs i j e),?_⟩⟩⟩
  · intro r hr
    obtain ⟨d,ht⟩:=nil (fun i=>(hd i r).mp (Ideal.mem_iInf.mp hr i))
    have hk:r^d∈(⊥:Ideal (T A R E)).radical:=
      Ideal.Quotient.eq_zero_iff_mem.mp ((map_pow Q r d).trans ht)
    obtain ⟨l,hl⟩:=hk
    exact ⟨d*l,by rw [pow_mul];exact hl⟩
  intro i j
  by_cases e:BoundaryAtlas.collision L u i j
  · exact .inl e
  obtain ⟨v,hv⟩:=not_forall.mp e
  exact .inr ⟨v,isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hv)⟩

end d55joint

/-!
## Testing the geometric generic statement on complex points
-/

section d55transfer

open scoped Classical
open MarkedScheme (Pt)
open BoundaryAffine.Fiber (Q quot)
variable (A R:Type)[CommRing A][CommRing R][Algebra ℂ A][Algebra ℂ R][Algebra A R][IsScalarTower ℂ A R]

def Test (J:Finset (Ideal R)):Prop:=
  ∀x:Pt A,∀I∈J,Good ℂ (Q R x) (I.map (quot R x).toRingHom)

theorem test [Algebra.FiniteType ℂ A][Algebra.FiniteType ℂ R](J:Finset (Ideal R))(h:Test A R J)
    (E:Type)[Field E][Algebra ℂ E][Algebra A E][IsScalarTower ℂ A E][IsAlgClosed E]
    (he:Cardinal.mk E=Cardinal.mk ℂ):∀I∈J,Split A R E I:=by
  obtain ⟨x,a,b,hb,_,_,_,hd⟩:=BoundaryLefschetz.closed A R E he ∅ ∅ ∅ J
  intro I hi
  have t:=(h x I hi).transfer a b hb
  rw [hd I hi] at t
  exact t

structure Claims:Prop where
  split:∀(A R E:Type)[CommRing A][CommRing R][Field E][Algebra ℂ A][Algebra ℂ R][Algebra ℂ E]
    [Algebra A R][Algebra A E][IsScalarTower ℂ A R][IsScalarTower ℂ A E]
    (I:Ideal R)[Algebra.FiniteType ℂ R][IsAlgClosed E],Split A R E I→Presentation A R E I
  transfer:∀(A R:Type)[CommRing A][CommRing R][Algebra ℂ A][Algebra ℂ R][Algebra A R][IsScalarTower ℂ A R]
    [Algebra.FiniteType ℂ A][Algebra.FiniteType ℂ R](J:Finset (Ideal R)),Test A R J →
    ∀(E:Type)[Field E][Algebra ℂ E][Algebra A E][IsScalarTower ℂ A E][IsAlgClosed E],
    Cardinal.mk E=Cardinal.mk ℂ → ∀I∈J,Split A R E I

theorem verified:Claims:=⟨@certificate,@test⟩

end d55transfer

end
end SharpPeriods.BoundaryBranches
