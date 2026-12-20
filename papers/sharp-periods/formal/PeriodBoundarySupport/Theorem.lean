module

public import PeriodBoundarySupport.Support

@[expose] public section

/-!
# Geometric generic equations for the complement of an arbitrary marking
-/

namespace SharpPeriods.BoundarySupport

open Set Function

set_option autoImplicit false

noncomputable section

/-!
## Survival of precisely the unmarked components under a flat base change
-/

section d57tensor

open scoped Classical TensorProduct
open BoundaryAffine (T)
section
variable (A R E:Type)[CommRing A][CommRing R][CommRing E][Algebra A R][Algebra A E]
abbrev into:R→+*T A R E:=Algebra.TensorProduct.includeRight.toRingHom
abbrev mark (V:Ideal R):=V.map (into A R E)
end
variable (A R E:Type)[CommRing A][CommRing R][Field E][Algebra A R][Algebra A E]
variable (V:Ideal R)
theorem flat [Module.Flat A E](h:Clean V):Clean (mark A R E V):=by
  let _ : Algebra R (T A R E):=Algebra.TensorProduct.rightAlgebra
  have:=Module.Flat.baseChange A R E
  have :=Module.Flat.of_linearEquiv (Algebra.TensorProduct.commRight A R E).symm.toLinearEquiv
  exact h.flat (S:=T A R E)

abbrev remove:=Ideal.Quotient.mk (ideal V)
abbrev retained:=V.map (remove R V)
local notation "K" => T A R E
local notation "Z" => support V
local notation "L" => T A Z E
abbrev component:K →ₐ[E] L :=
  (Algebra.TensorProduct.tensorQuotientEquiv (R:=A) E R E (ideal V)).symm.toAlgHom.comp (Ideal.Quotient.mkₐ E _)
local notation "f" => component A R E V
theorem surj:Surjective f:=(Algebra.TensorProduct.tensorQuotientEquiv (R:=A) E R E (ideal V)).symm.surjective.comp
  Ideal.Quotient.mk_surjective

theorem within:Within f (mark A R E V):=by
  intro p hp hv z hz
  have:=hp
  have t:ideal V≤p.comap (into A R E):=includes (mt Ideal.map_le_iff_le_comap.mpr hv)
  apply Ideal.map_le_iff_le_comap.mpr t
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  exact (map_eq_zero_iff _ (Algebra.TensorProduct.tensorQuotientEquiv (R:=A) E R E (ideal V)).symm.injective).mp hz

theorem image_eq:(mark A R E V).map f = mark A Z E (retained R V):=by
  have e:(f).toRingHom.comp (into A R E)=(into A Z E).comp (remove R V):=RingHom.ext fun x=>
    Algebra.TensorProduct.tensorQuotientEquiv_symm_apply_tmul (R:=A) E R E (ideal V) 1 x
  change (V.map (into A R E)).map (f).toRingHom=(V.map _).map _
  rw [Ideal.map_map,Ideal.map_map,e]

theorem surviving [Module.Flat A E][IsNoetherianRing R](h:Off E (mark A R E V)):
    Off E (mark A Z E (retained R V)) ∧ Clean (mark A Z E (retained R V)):=by
  refine ⟨?_,flat A Z E _ (clean V)⟩
  rw [←image_eq A R E V]
  exact (off_iff f (surj A R E V) (within A R E V)).mpr h

end d57tensor

/-!
## A certificate for the generic base change of the surviving family
-/

section d57packet

open scoped Classical TensorProduct
open BoundaryAffine (T)
variable (A R E:Type)[CommRing A][CommRing R][Field E][Algebra A R][Algebra A E]
open BoundaryLefschetz (restrictR)
variable [Algebra ℂ A][Algebra ℂ E][Algebra ℂ R]
  [IsScalarTower ℂ A E][IsScalarTower ℂ A R]
variable (V:Ideal R)
theorem right_eq:(mark A R E V).map (project (T A R E) E)=V.map (restrictR A R E):=
  Ideal.map_map (into A R E) (project (T A R E) E).toRingHom

theorem obtain_data [Module.Flat A E][IsAlgClosed E][Algebra.FiniteType ℂ R](h:Off E (mark A R E V)):
    BoundaryBranches.Presentation A (support V) E (retained R V):=by
  have:=Algebra.FiniteType.isNoetherianRing ℂ R
  obtain ⟨a,b⟩:=surviving A R E V h
  apply BoundaryBranches.certificate
  unfold BoundaryBranches.Split
  rw [←right_eq]
  exact good ((off_reduce _ _ _).mpr a) (clean_reduce _ _ _ b)

variable (C:Type)[CommRing C][Algebra A C][Algebra C E][IsScalarTower A C E]
local notation "Y" => T A R C
local notation "X" => mark A R C V

omit [Algebra ℂ A][Algebra ℂ E][Algebra ℂ R][IsScalarTower ℂ A E][IsScalarTower ℂ A R] in
theorem reindex (h:Off E (mark A R E V)):Off E (mark C Y E X):=by
  let u:=Algebra.TensorProduct.cancelBaseChange A C E E R
  have e:u.toRingEquiv.toRingHom.comp ((into C Y E).comp (into A R C))=into A R E:=RingHom.ext fun v=>by
    change u ((1:E) ⊗ₜ[C] ((1:C) ⊗ₜ[A] v))=_
    rw [Algebra.TensorProduct.cancelBaseChange_tmul,one_smul]
    rfl
  have a:(mark C Y E X).map u.toAlgHom=mark A R E V:=by
    change ((V.map _).map _).map u.toRingEquiv.toRingHom=_
    rw [Ideal.map_map,Ideal.map_map,RingHom.comp_assoc,e]
  exact (off_iff u.toAlgHom u.surjective (injective_within u.toAlgHom u.injective _)).mp (a.symm ▸ h)

variable [Algebra ℂ C][IsScalarTower ℂ A C][IsScalarTower ℂ C E]
  [Module.Flat C E][IsAlgClosed E][Algebra.FiniteType ℂ R][Algebra.FiniteType ℂ C]

theorem generic (h:Off E (V.map (restrictR A R E))):
    BoundaryBranches.Presentation C (support X) E (retained Y X):=by
  have:=Algebra.FiniteType.of_restrictScalars_finiteType ℂ A R
  have:Algebra.FiniteType ℂ Y:=Algebra.FiniteType.trans (S:=C) inferInstance inferInstance
  rw [←right_eq] at h
  exact obtain_data C Y E X (reindex A R E V C ((off_reduce _ _ _).mp h))

end d57packet

/-!
## Geometric generic equations for the complement of an arbitrary marking
-/

section d57summary

open scoped Classical TensorProduct
open BoundaryAffine (T)
open BoundaryLefschetz (restrictR)

def Claims:Prop:=∀(A R E:Type)[CommRing A][CommRing R][Field E][Algebra A R][Algebra A E]
    [Algebra ℂ A][Algebra ℂ E][Algebra ℂ R][IsScalarTower ℂ A E][IsScalarTower ℂ A R]
    (V:Ideal R)(C:Type)[CommRing C][Algebra A C][Algebra C E][IsScalarTower A C E]
    [Algebra ℂ C][IsScalarTower ℂ A C][IsScalarTower ℂ C E][Module.Flat C E]
    [IsAlgClosed E][Algebra.FiniteType ℂ R][Algebra.FiniteType ℂ C],
    Off E (V.map (restrictR A R E)) →
    BoundaryBranches.Presentation C (support (mark A R C V)) E (retained (T A R C) (mark A R C V))

theorem verified:Claims:=@generic

end d57summary

end
end SharpPeriods.BoundarySupport
