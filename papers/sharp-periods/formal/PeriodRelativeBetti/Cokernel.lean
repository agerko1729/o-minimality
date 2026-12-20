module

public import PeriodRelativeBetti.Scalars

@[expose] public section

/-!
# The canonical extension of scalars on relative singular chain complexes
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti

open scoped BigOperators


open CategoryTheory CategoryTheory.Limits

lemma quotient_iso {A : Type*} [Category A] [HasZeroMorphisms A] {X Y X' Y' : A}
    {f : X ⟶ Y} {g : X' ⟶ Y'} {p : CokernelCofork f} {q : CokernelCofork g}
    (hp : IsColimit p) (hq : IsColimit q) (a : X ≅ X') (b : Y ≅ Y')
    (h : f ≫ b.hom = a.hom ≫ g) :
    ∃ i : p.pt ≅ q.pt, p.π ≫ i.hom = b.hom ≫ q.π := by
  have e : g ≫ b.inv = a.inv ≫ f := by
    rw [← cancel_epi a.hom,← Category.assoc,← h,Category.assoc,Iso.hom_inv_id,Category.comp_id,Iso.hom_inv_id_assoc]
  let r := CokernelCofork.ofπ (b.hom ≫ q.π) (show f ≫ b.hom ≫ q.π = 0 by
    rw [← Category.assoc,h,Category.assoc,CokernelCofork.condition,comp_zero])
  let s := CokernelCofork.ofπ (b.inv ≫ p.π) (show g ≫ b.inv ≫ p.π = 0 by
    rw [← Category.assoc,e,Category.assoc,CokernelCofork.condition,comp_zero])
  let u : p.pt ⟶ q.pt := hp.desc r
  let v : q.pt ⟶ p.pt := hq.desc s
  have hu : p.π ≫ u = b.hom ≫ q.π := Cofork.IsColimit.π_desc hp
  have hv : q.π ≫ v = b.inv ≫ p.π := Cofork.IsColimit.π_desc hq
  have := Cofork.IsColimit.epi hp
  have := Cofork.IsColimit.epi hq
  refine ⟨⟨u,v,?_,?_⟩,hu⟩
  · rw [← cancel_epi p.π,← Category.assoc,hu,Category.assoc,hv,Iso.hom_inv_id_assoc,Category.comp_id]
  · rw [← cancel_epi q.π,← Category.assoc,hv,Category.assoc,hu,Iso.inv_hom_id_assoc,Category.comp_id]

variable (P : SSetPair.{0})

theorem relative_ext :
    ∃ i : chains.obj (P.chainComplex Z) ≅ P.chainComplex C,
      chains.map (P.chainComplexπ Z) ≫ i.hom = absolute.hom.app P.right ≫ P.chainComplexπ C :=
  quotient_iso (CokernelCofork.mapIsColimit _ (P.isColimitCokernelCoforkChainComplex Z) chains)
    (P.isColimitCokernelCoforkChainComplex C) (absolute.app P.left) (absolute.app P.right)
    (absolute.hom.naturality P.hom)

def relative (P : SSetPair.{0}) := (relative_ext P).choose

theorem project : chains.map (P.chainComplexπ Z) ≫ (relative P).hom = absolute.hom.app P.right ≫ P.chainComplexπ C :=
  (relative_ext P).choose_spec

theorem proj_natural {K : Type} [CommRing K] (R : ModuleCat.{0} K) {P Q : SSetPair.{0}} (f : P ⟶ Q) :
    SSet.chainComplexMap f.hom.right R ≫ Q.chainComplexπ R = P.chainComplexπ R ≫ SSetPair.chainComplexMap f R :=
  ((SSetPair.chainComplexFunctorπ _).app R).naturality f

theorem natural {P Q : SSetPair.{0}} (f : P ⟶ Q) :
    chains.map (SSetPair.chainComplexMap f Z) ≫ (relative Q).hom =
      (relative P).hom ≫ SSetPair.chainComplexMap f C := by
  have he : Epi (chains.map (P.chainComplexπ Z)) := Cofork.IsColimit.epi
    (CokernelCofork.mapIsColimit _ (P.isColimitCokernelCoforkChainComplex Z) chains)
  have h : chains.map (SSet.chainComplexMap f.hom.right Z) ≫ absolute.hom.app Q.right =
      absolute.hom.app P.right ≫ SSet.chainComplexMap f.hom.right C := absolute.hom.naturality f.hom.right
  rw [← cancel_epi (chains.map (P.chainComplexπ Z)),← Category.assoc,← Functor.map_comp,
    ← proj_natural,Functor.map_comp,Category.assoc,project,← Category.assoc,h,Category.assoc,proj_natural,
    ← Category.assoc,← project,Category.assoc]

def relativeIso : (SSetPair.chainComplexFunctor _).obj Z ⋙ chains ≅ (SSetPair.chainComplexFunctor _).obj C :=
  NatIso.ofComponents relative (fun f => natural f)

end SharpPeriods.RelativeBetti
