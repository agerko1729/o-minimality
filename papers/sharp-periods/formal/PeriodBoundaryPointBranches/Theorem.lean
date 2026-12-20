module

public import PeriodBoundarySupport.Theorem

@[expose] public section

/-!
# A test by the ordinary irreducible components
-/

namespace SharpPeriods.BoundaryPointBranches

open Set Function

set_option autoImplicit false

noncomputable section

/-!
## Point or rational curve components meeting the complement of a marking
-/

section d70small

open scoped Classical TensorProduct
open BoundaryPoints (Line)
open BoundarySupport (Off Within push_min residue)
variable {E F U V:Type}[Field E][Field F][CommRing U][CommRing V][Algebra E U][Algebra F V]

def Small (E U:Type)[Field E][CommRing U][Algebra E U]:Prop:=
  Surjective (algebraMap E U) ∨ Line E U
def Good (E:Type)[Field E]{R:Type}[CommRing R][Algebra E R](V:Ideal R):Prop:=
  ∀p∈minimalPrimes R, (¬ V≤p) → Small E (R⧸p)

theorem Small.transfer (g:Small E U)(a:E≃+*F)(b:U≃+*V)
    (h:∀x,b (algebraMap E U x)=algebraMap F V (a x)):Small F V:=by
  rcases g with e|e
  · left
    intro v
    obtain ⟨w,rfl⟩:=b.surjective v
    obtain ⟨z,rfl⟩:=e w
    exact ⟨a z,(h z).symm⟩
  exact .inr (e.transfer a b h)

variable {R S:Type}[CommRing R][Algebra E R][CommRing S][Algebra E S]
  (f:R→ₐ[E]S)(hf:Surjective f){I:Ideal R}
include hf in
theorem of_surj (hk:Within f I)(h:Good E (I.map f)):Good E I:=by
  intro p hp v
  obtain ⟨a,b⟩:=push_min f hf hk hp v
  have t:=h _ a (fun q=>v ((Ideal.map_le_iff_le_comap.mp q).trans b.le))
  let g:=(residue f hf (p.map f)).symm.trans (Ideal.quotientEquivAlgOfEq E b)
  exact t.transfer (RingEquiv.refl E) g.toRingEquiv g.commutes

theorem of_reduce (h:Good E (I.map (BoundarySupport.project R E))):Good E I:=
  of_surj _ Ideal.Quotient.mk_surjective (BoundarySupport.reduce R E I) h

variable {L:Type}[CommRing L][Algebra F L]
  {H:Ideal R}(g:Good E H)(a:E≃+*F)(b:R≃+*L)
  (h:∀x,b (algebraMap E R x)=algebraMap F L (a x))

include g h in
theorem Good.transfer:Good F (H.map b.toRingHom):=by
  intro p hp ht
  let q:=p.comap b.toRingHom
  have hq:q∈minimalPrimes R:=by
    have v:=Ideal.minimalPrimes_comap_of_surjective (f:=b.toRingHom) b.surjective hp
    rw [Ideal.comap_bot_of_injective b.toRingHom b.injective] at v
    exact v
  let w:=Ideal.quotientEquiv q p b (Ideal.map_comap_of_surjective b.toRingHom b.surjective p).symm
  refine (g q hq (mt Ideal.map_le_iff_le_comap.mpr ht)).transfer a w (fun x=>?_ )
  dsimp only [w]
  erw [←Ideal.Quotient.mk_algebraMap E q,Ideal.quotientEquiv_mk,h,Ideal.Quotient.mk_algebraMap]

end d70small

/-!
## A single closed subset catching all generic point components
-/

section d70point

open scoped Classical TensorProduct
open BoundaryAffine (T)
open BoundarySupport (Off mark into)
open BoundaryBranches (Index)
variable (A R E:Type)[CommRing A][CommRing R][Field E][Algebra A R][Algebra A E]

abbrev Isolated (p:Ideal R):=∃f:R→ₐ[A]E,RingHom.ker f=p
abbrev Label:={p:Index R//Isolated A R E p.val}
abbrev ideal:=⨅p:Label A R E,p.val.val
abbrev add (I:Ideal R):=I⊓ideal A R E

variable {R}
theorem appears {S:Type}[CommRing S][Algebra E S][Algebra A S][IsScalarTower A E S]
    (g:R→ₐ[A]S)(p:Ideal S)[p.IsPrime](h:Surjective (algebraMap E (S⧸p))):
    Isolated A R E (p.comap g):=by
  let f:=IsScalarTower.toAlgHom A E (S⧸p)
  let b:=AlgEquiv.ofBijective f ⟨f.injective,h⟩
  let v:=b.symm.toAlgHom.comp ((Ideal.Quotient.mkₐ A p).comp g)
  refine ⟨v,?_⟩
  ext a
  change b.symm (Ideal.Quotient.mk p (g a))=0 ↔ g a∈p
  rw [map_eq_zero_iff _ b.symm.injective,Ideal.Quotient.eq_zero_iff_mem]

variable (R)
theorem remove [Module.Flat A E](I:Ideal R)(h:Good E (mark A R E I)):
    Off E (mark A R E (add A R E I)):=by
  let f:=Algebra.TensorProduct.includeRight (R:=A) (A:=E) (B:=R)
  intro p hp a
  have hi:=hp.isPrime
  rcases h p hp (mt (le_trans (Ideal.map_mono inf_le_left)) a) with u|v
  · have b:=appears A E f p u
    have t:p.comap f∈minimalPrimes R:=by
      let _ : Algebra R (T A R E):=Algebra.TensorProduct.rightAlgebra
      have:=Module.Flat.baseChange A R E
      have:=Module.Flat.of_linearEquiv (Algebra.TensorProduct.commRight A R E).symm.toLinearEquiv
      exact BoundarySupport.below p hp
    exact (a (Ideal.map_le_iff_le_comap.mpr
      (inf_le_right.trans (iInf_le _ (⟨⟨p.comap f,t⟩,b⟩:Label A R E))))).elim
  exact v

theorem static [Algebra E R](I:Ideal R)(h:Good E I):Off E (add E R E I):=by
  intro p hp b
  have:=hp.isPrime
  rcases h p hp (mt (le_trans inf_le_left) b) with a|u
  · have e:Isolated E R E p:=appears E E (AlgHom.id E R) _ a
    exact (b (inf_le_right.trans (iInf_le _ (⟨⟨p,hp⟩,e⟩:Label E R E)))).elim
  exact u

end d70point

/-!
## Automatic passage from complex fibers in an image to the geometric generic fiber
-/

section d70test

open scoped Classical Schemes AffineRings AlgebraicGeometry RelativeBetti.Geometric
open BoundaryAffine (T map inc)
open BoundarySupport (Off support mark retained)
open BoundaryLefschetz (restrictR)
open BoundaryAffine.Fiber (Q quot)
open Schemes (Point affine along principal specMap)
open MarkedScheme (Pt atPt)
open RelativeBetti.Geometric (Supports Selectable Piece Partition)
open BoundaryGeneric (FieldOf)
variable (A R:Type)[CommRing A][CommRing R][Algebra ℂ A][Algebra ℂ R]
  [Algebra A R][IsScalarTower ℂ A R] (I:Ideal R)
def At (x:Pt A):=Good ℂ (I.map (quot R x).toRingHom)
variable [Algebra.FiniteType ℂ A][Algebra.FiniteType ℂ R]
  (C:Type)[CommRing C][Algebra ℂ C][Algebra.FiniteType ℂ C]
    [Algebra A C][IsScalarTower ℂ A C]
theorem test (e:∀y:Pt C,At A R I (along (map A C) y))
    (E:Type)[Field E][Algebra ℂ E][Algebra A E][Algebra C E]
    [IsScalarTower ℂ A E][IsScalarTower ℂ C E][IsScalarTower A C E][IsAlgClosed E]
    (he:Cardinal.mk E=Cardinal.mk ℂ):Good E (I.map (restrictR A R E)):=by
  obtain ⟨X,hX⟩:=BoundaryLefschetz.determines A
  obtain ⟨Z,hZ⟩:=BoundaryLefschetz.permits C (X.image (algebraMap A C))
  obtain ⟨x,a,b,hb,ha,hu,_,hd⟩:=BoundaryLefschetz.closed A R E he X ∅ Z {I}
  obtain ⟨f,hf,ef⟩:=hZ ℂ (a.symm.toRingHom.comp (algebraMap C E)) (RingHom.id ℂ) (fun c hc=>by
    change a.symm (algebraMap C E (algebraMap ℂ C c))=c
    rw [←IsScalarTower.algebraMap_apply,←ha c hc,a.symm_apply_apply])
  let z:C→ₐ[ℂ]ℂ:={f with commutes':=hf}
  have h:z.comp (inc A C)=atPt x:=by
    have g:=hX ℂ (z.comp (inc A C)).toRingHom (atPt x).toRingHom
      (fun c=>((z.comp (inc A C)).commutes c).trans ((atPt x).commutes c).symm)
      (fun v hv=>by
        change f (algebraMap A C v)=atPt x v
        rw [ef _ (Finset.mem_image_of_mem _ hv)]
        change a.symm (algebraMap C E (algebraMap A C v))=_
        rw [←IsScalarTower.algebraMap_apply,←hu _ hv,a.symm_apply_apply])
    exact AlgHom.ext fun r=>congrArg (fun t:A→+*ℂ=>t r) g
  have u:along (map A C) (specMap z)=x:=
    (Schemes.spec_comp z (inc A C)).symm.trans ((congrArg specMap h).trans ((Schemes.affineHomeo A).apply_symm_apply _))
  have t:=(show At A R I x from u ▸ e _).transfer a b hb
  rw [hd I (Finset.mem_singleton_self _)] at t
  exact t

end d70test

/-!
## Adding generically isolated components before geometric normalization
-/

section d70gen

open scoped Classical TensorProduct
open BoundaryAffine (T)
open BoundarySupport (Off mark into)
open BoundaryBranches (Index)
variable (A R E:Type)[CommRing A][CommRing R][Field E][Algebra A R][Algebra A E]

variable (V:Ideal R)(C:Type)[CommRing C][Algebra A C][Algebra C E][IsScalarTower A C E]
local notation "Y" => T A R C
local notation "X" => mark A R C V

theorem reindex (h:Good E (mark A R E V)):Good E (mark C Y E X):=by
  let u:=Algebra.TensorProduct.cancelBaseChange A C E E R
  have e:u.toRingEquiv.toRingHom.comp ((into C Y E).comp (into A R C))=into A R E:=RingHom.ext fun v=>by
    change u ((1:E) ⊗ₜ[C] ((1:C) ⊗ₜ[A] v))=_
    rw [Algebra.TensorProduct.cancelBaseChange_tmul,one_smul]
    rfl
  have a:(mark C Y E X).map u.toAlgHom=mark A R E V:=by
    change ((V.map _).map _).map u.toRingEquiv.toRingHom=_
    rw [Ideal.map_map,Ideal.map_map,RingHom.comp_assoc,e]
  exact of_surj u.toAlgHom u.surjective (BoundarySupport.injective_within _ u.injective _) (a.symm ▸ h)


variable [Algebra ℂ A][Algebra ℂ E][Algebra ℂ R][Algebra ℂ C]
  [IsScalarTower ℂ A E][IsScalarTower ℂ A R][IsScalarTower ℂ A C][IsScalarTower ℂ C E]
  [Algebra.FiniteType ℂ A][Algebra.FiniteType ℂ R][Algebra.FiniteType ℂ C][Module.Flat C E][IsAlgClosed E]
open BoundaryLefschetz (restrictR)
open MarkedScheme (Pt)
open Schemes (along)
open BoundaryAffine (map)
theorem generic (h:∀y:Pt C,At A R V (along (map A C) y))(he:Cardinal.mk E=Cardinal.mk ℂ):
    Off E (mark C Y E (add C Y E X)):=by
  have v:=test A R V C h E he
  rw [←BoundarySupport.right_eq] at v
  exact remove C Y E X (reindex A R E V C (of_reduce v))

variable {R} in
theorem maximal (p:Ideal R)(hp:p.IsMaximal):Surjective (algebraMap ℂ (R⧸p)):=by
  have:=hp
  obtain ⟨v,h⟩:=AlgebraicBundleFree.complex_quotient p
  intro z
  obtain ⟨r,rfl⟩:=Ideal.Quotient.mk_surjective z
  refine ⟨v r,?_⟩
  rw [←Ideal.Quotient.mk_algebraMap]
  apply Ideal.Quotient.eq.mpr
  rw [←h]
  change v (_-_)=0
  rw [map_sub,v.commutes]
  exact sub_self _

end d70gen

/-!
## A test by the ordinary irreducible components
-/

section d70sum

open scoped Classical TensorProduct
open BoundaryPoints (Line)
open BoundarySupport (Off Within push_min residue)
variable {E F U V:Type}[Field E][Field F][CommRing U][CommRing V][Algebra E U][Algebra F V]

variable {R:Type}[CommRing R][Algebra ℂ R][Algebra.FiniteType ℂ R](I:Ideal R)
def Ordinary:Prop:=∀p∈minimalPrimes R, (¬ I≤p)→p.IsMaximal ∨ Line ℂ (R⧸p)

theorem ordinary:Good ℂ I ↔ Ordinary I:=by
  constructor
  · intro h p hp e
    rcases h p hp e with g|t
    · have:=hp.isPrime
      obtain ⟨f,hf⟩:=appears ℂ ℂ (AlgHom.id ℂ R) p g
      have d:RingHom.ker f=p:=hf
      left
      rw [←d]
      exact RingHom.ker_isMaximal_of_surjective f (fun y=>⟨algebraMap ℂ R y,f.commutes y⟩)
    exact .inr t
  intro h p hp e
  exact (h p hp e).imp_left (maximal p)

structure Claims:Prop where
  elementary:∀{R:Type}[CommRing R][Algebra ℂ R][Algebra.FiniteType ℂ R](I:Ideal R),Good ℂ I ↔ Ordinary I
  geometric:∀(A R E:Type)[CommRing A][CommRing R][Field E][Algebra A R][Algebra A E]
    (I:Ideal R)(C:Type)[CommRing C][Algebra A C][Algebra C E][IsScalarTower A C E]
    [Algebra ℂ A][Algebra ℂ E][Algebra ℂ R][Algebra ℂ C]
    [IsScalarTower ℂ A E][IsScalarTower ℂ A R][IsScalarTower ℂ A C][IsScalarTower ℂ C E]
    [Algebra.FiniteType ℂ A][Algebra.FiniteType ℂ R][Algebra.FiniteType ℂ C][Module.Flat C E][IsAlgClosed E],
    (∀y:MarkedScheme.Pt C,At A R I (Schemes.along (BoundaryAffine.map A C) y))→Cardinal.mk E=Cardinal.mk ℂ→
    Off E (BoundarySupport.mark C (BoundaryAffine.T A R C) E (add C (BoundaryAffine.T A R C) E (BoundarySupport.mark A R C I)))

theorem verified:Claims:=⟨@ordinary,@generic⟩

end d70sum

end
end SharpPeriods.BoundaryPointBranches
