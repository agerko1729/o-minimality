module

public import PeriodRelativeBettiRational.Projector

@[expose] public section

/-!
# A natural rational resolution of the relative constant sheaf
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Rational

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits HomologicalComplex TopologicalSpace Set

variable {X Y : TopCat.{0}} (i : Y ⟶ X)

def start : before i ⟶ pre (range i) :=
  leftIn i ≫ startC i ≫ projection (range i)

theorem start_in : start i ≫ inclusion (range i) = leftIn i ≫ startC i := by
  rw [start,Category.assoc,Category.assoc,← start_retract,← Category.assoc,left_retract,Category.id_comp]

theorem start_out : startC i ≫ projection (range i) = leftOut i ≫ start i := by
  rw [start,← Category.assoc (leftIn i),← Category.assoc (leftOut i),start_retract,
    Category.assoc,Category.assoc,retract,Category.comp_id]

theorem commuteN_natural {K L : CochainComplex (Image.Psh X) ℕ} (f : K ⟶ L) :
    (sheafN X).map ((preResN X).map f) ≫ (commuteN L).hom =
      (commuteN K).hom ≫ (forgetN X).map ((Image.sheafN X).map f) :=
  HomologicalComplex.Hom.ext (funext fun n => (commute X).hom.naturality (f.f n))

theorem startC_quasi (h : Image.Basis (range i)) : QuasiIso ((sheafN X).map (startC i)) := by
  have hc : QuasiIso ((Image.sheafN X).map (Image.start i)) := by
    refine Image.local_quasi _ fun x U hx => ?_
    obtain ⟨V,ho,hx,hl,⟨K⟩⟩ := h x U (U.2.mem_nhds hx)
    exact ⟨⟨V,ho⟩,hx,hl,Image.point_quasi i (U := ⟨V,ho⟩) ⟨x,hx⟩ K⟩
  let a := commuteN (beforeC i)
  let b := commuteN (Image.pre (range i))
  have he := commuteN_natural (Image.start i)
  exact quasi_retract _ _ a.hom a.inv b.hom b.inv a.hom_inv_id b.hom_inv_id he
    (by apply (cancel_epi a.hom).mp;erw [← Category.assoc,← he,Category.assoc,Iso.hom_inv_id,
      Category.comp_id,Iso.hom_inv_id_assoc]) (Image.exact_quasi (forget X) _ hc)

theorem start_quasi (h : Image.Basis (range i)) : QuasiIso ((sheafN X).map (start i)) := by
  let F := sheafN X
  exact quasi_retract _ _ (F.map (leftIn i)) (F.map (leftOut i))
    (F.map (inclusion (range i))) (F.map (projection (range i)))
    (by rw [← F.map_comp,left_retract,F.map_id]) (by rw [← F.map_comp,retract,F.map_id])
    (by rw [← F.map_comp,← F.map_comp,start_in]) (by rw [← F.map_comp,← F.map_comp,start_out]) (startC_quasi i h)

def identifyStart : (atNatZero X).obj (Limits.kernel (restrict i)) ≅ (sheafN X).obj (before i) :=
  (atNatZero X).mapIso (kernelIso i).symm ≪≫ ((singleMapHomologicalComplex (sheaf X) sh 0).app (support i)).symm

def resolution : (atNatZero X).obj (Limits.kernel (restrict i)) ⟶ resolved (range i) :=
  (identifyStart i).hom ≫ (sheafN X).map (start i)

theorem resolution_quasi (h : Image.Basis (range i)) : QuasiIso (resolution i) :=
  quasiIso_comp (identifyStart i).hom ((sheafN X).map (start i))
    (hφ := Image.iso_quasi (identifyStart i)) (hφ' := start_quasi i h)

end SharpPeriods.RelativeBetti.Rational
