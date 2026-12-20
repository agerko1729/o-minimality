module

public import PeriodBoundaryCurves.Theorem

@[expose] public section

/-!
# The finite affine normalization and its surjectivity on complex points
-/

namespace SharpPeriods.BoundaryFamily

open Set Function Filter Topology CategoryTheory AlgebraicGeometry DeligneKummer

set_option autoImplicit false

noncomputable section

/-!
## An algebraic family obtained by identifying marked sections
-/

section d34ring

open scoped Classical
variable {B:Type}[CommRing B]{n m:ℕ}{P:Poles B n}(M:Marks P m)
  {ι:Type}(p:Fin (m+1)→ι)

def Ring : Subalgebra B P.Ring :=
  ⨅i,⨅j,⨅_:p i=p j,AlgHom.equalizer (M.at' i) (M.at' j)

theorem mem (v:P.Ring) : v∈Ring M p ↔ ∀i j,p i=p j → M.eval v i=M.eval v j := by
  simp only [Ring,Algebra.mem_iInf];rfl
theorem contains (v:P.Ring)(h:M.eval v=0) : v∈Ring M p :=
  (mem M p v).mpr (fun i j _ => by rw [h];rfl)

instance finite : Module.Finite (Ring M p) P.Ring := by
  let R:=Ring M p
  let f := fun j => P.lift (M.term j)
  let Q := Submodule.span R (insert 1 (range f))
  have e (x : P.Ring) : P.lift (M.interpolation (M.eval x))∈Q := by
    rw [Marks.interpolation,map_sum]
    apply Q.sum_mem
    intro i _
    rw [map_mul,P.constant]
    exact Q.smul_mem (algebraMap B R (M.eval x i))
      (Submodule.subset_span (mem_insert_of_mem _ (mem_range_self i)))
  have t : Q=⊤ := by
    apply top_unique
    intro x _
    let v := P.lift (M.interpolation (M.eval x))
    have hv : x-v∈R := contains M p _ (by rw [map_sub,M.interpolates,sub_self])
    let w : R := ⟨x-v,hv⟩
    have g := Q.smul_mem w (Submodule.subset_span (mem_insert _ _))
    change (x-v)*1∈Q at g
    rw [mul_one] at g
    exact (sub_add_cancel x v) ▸ Q.add_mem g (e x)
  exact ⟨t ▸ Submodule.fg_span ((finite_range f).insert 1)⟩


instance finiteType [IsNoetherianRing B] : Algebra.FiniteType B (Ring M p) := by
  have:=P.smooth
  exact ⟨fg_of_fg_of_fg B (Ring M p) P.Ring Algebra.FiniteType.out Module.Finite.fg_top Subtype.val_injective⟩

/-- The relative locus can be any union of label classes, including the empty union. -/
def ideal (s:Set ι) : Ideal (Ring M p) :=
  ⨅j,⨅_:p j∈s,RingHom.ker ((M.at' j).comp (Ring M p).val)
theorem selected (s:Set ι)(u:Ring M p) : u∈ideal M p s ↔ ∀j,p j∈s → M.eval u.val j=0:=by
  simp only [ideal,Ideal.mem_iInf]
  rfl

def named (f:ι→B) : Ring M p:=⟨P.lift (M.interpolation (f ∘ p)),
  (mem M p _).mpr (by rw [M.interpolates];exact fun _ _ h=>congrArg f h)⟩
theorem evaluate (f:ι→B)(i:Fin (m+1)) : M.eval (named M p f).val i=f (p i) :=
  congrFun (M.interpolates (f ∘ p)) i
def multiple (v:P.Ring) : Ring M p :=
  ⟨MarkedScheme.polynomial M*v,contains M p _ (by rw [map_mul,MarkedScheme.vanishes,zero_mul])⟩
theorem multiple_mem (v:P.Ring)(s:Set ι):multiple M p v∈ideal M p s:=by
  apply (selected M p s _).mpr
  simp [multiple,MarkedScheme.vanishes]

end d34ring

/-!
## The finite affine normalization and its surjectivity on complex points
-/

section d34affine

open scoped Classical
variable {B:Type}[CommRing B]{n m:ℕ}{P:Poles B n}(M:Marks P m)
  {ι:Type}(p:Fin (m+1)→ι)

open scoped Schemes AlgebraicGeometry AffineRings
open Schemes (affine specMap along Character)
open MarkedScheme (Pt atPt base coord model)
variable [Algebra ℂ B]

theorem lying_over {C D:Type}[CommRing C][CommRing D][Algebra ℂ C][Algebra ℂ D]
    [Algebra.FiniteType ℂ D](f:C→ₐ[ℂ]D)(hi:Injective f)(h:f.toRingHom.Finite) :
    Surjective (along (specMap f)):=by
  let _:=f.toRingHom.toAlgebra
  let _ : Module.Finite C D:=h
  intro x
  obtain ⟨g,rfl⟩:=(Schemes.affineHomeo C).surjective x
  let J:=RingHom.ker g
  let _ : J.IsPrime:=RingHom.ker_isPrime g
  obtain ⟨Q,_,hQ,eQ⟩ := Ideal.exists_ideal_over_prime_of_isIntegral J (⊥ : Ideal D)
    (show Ideal.under C (⊥ : Ideal D) ≤ J from fun r hr =>
      (hi (hr.trans (map_zero f).symm)) ▸ J.zero_mem)
  obtain ⟨K,hK,s⟩:=Q.exists_le_maximal hQ.ne_top
  obtain ⟨v,hv⟩:=AlgebraicBundleFree.complex_quotient K
  have zero {r:C}(hr:g r=0) : v (f r)=0 := by
    change f r∈RingHom.ker v
    rw [hv]
    apply s
    change r∈Ideal.under C Q
    rw [eQ];exact hr
  have he:v.comp f=g:=by
    apply AlgHom.ext
    intro r
    have a:=zero (r:=r-algebraMap ℂ C (g r)) (by rw [map_sub,g.commutes];exact sub_self _)
    rw [map_sub,map_sub,f.commutes,v.commutes] at a
    exact sub_eq_zero.mp a
  exact ⟨specMap v,(Schemes.spec_comp v f).symm.trans (congrArg specMap he)⟩

abbrev inclusion := (Ring M p).val.restrictScalars ℂ
abbrev normalize := specMap (inclusion M p)
abbrev projection := specMap (IsScalarTower.toAlgHom ℂ B (Ring M p))
abbrev relative (s:Set ι):=Schemes.cut (ideal M p s)

instance closed (s:Set ι) : IsClosedImmersion (relative M p s).left:=DeligneNormalization.cut_closed _
theorem fin : (inclusion M p).toRingHom.Finite:=RingHom.finite_algebraMap.mpr (finite M p)
instance proper : IsFinite (normalize M p).left :=
  (IsFinite.SpecMap_iff (CommRingCat.ofHom (inclusion M p).toRingHom)).mpr (fin M p)
theorem project : normalize M p≫projection M p=MarkedScheme.projection P:=by
  rw [←Schemes.spec_comp]
  rfl

variable [Smooth (affine B).hom]
instance type : LocallyOfFiniteType (affine (Ring M p)).hom := by
  let _:=MarkedVariation.finite_base (B:=B)
  let _:=Algebra.FiniteType.isNoetherianRing ℂ B
  let _ : Algebra.FiniteType ℂ (Ring M p):=Algebra.FiniteType.trans (S:=B) inferInstance inferInstance
  exact DeligneNormalization.affine_type _

theorem onto : Surjective (along (normalize M p)) := by
  let _:=P.smooth
  let _ : Algebra.FiniteType ℂ P.Ring:=Algebra.FiniteType.trans (MarkedVariation.finite_base (B:=B)) inferInstance
  exact lying_over _ Subtype.val_injective (fin M p)

end d34affine

end
end SharpPeriods.BoundaryFamily
