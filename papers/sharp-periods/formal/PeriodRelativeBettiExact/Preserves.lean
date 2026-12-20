module

public import PeriodRelativeBettiExact.Snake

@[expose] public section

/-!
# Exact functors preserve the connecting map with its snake-lemma sign
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.LongExact

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace Snake

variable {C D : Type*} [Category C] [Category D] [Abelian C] [Abelian D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

theorem projection (S : ShortComplex C) :
    (S.mapCyclesIso F).inv ≫ (S.map F).homologyπ = F.map S.homologyπ ≫ (S.mapHomologyIso F).inv := by
  let L := S.homologyData.left
  have hd : S.homologyπ = L.cyclesIso.hom ≫ L.π := by
    rw [← L.homologyπ_comp_homologyIso_hom]
    change S.homologyπ = S.homologyπ ≫ S.leftHomologyIso.inv ≫ S.leftHomologyIso.hom
    simp
  erw [L.mapCyclesIso_eq F,hd,F.map_comp,Iso.trans_inv,Category.assoc,Category.assoc]
  change F.map L.cyclesIso.hom ≫ (L.map F).cyclesIso.inv ≫ (S.map F).homologyπ =
    F.map L.cyclesIso.hom ≫ (L.map F).π ≫ (L.map F).homologyIso.inv
  erw [(L.map F).π_comp_homologyIso_inv]
  rfl

variable {ι : Type*} {c : ComplexShape ι}

abbrev lifted := F.mapHomologicalComplex c
abbrev via (A : HomologicalComplex C c) (i : ι) : ((lifted F).obj A).homology i ≅ F.obj (A.homology i) :=
  (A.sc i).mapHomologyIso F
abbrev cyc (A : HomologicalComplex C c) (i : ι) : ((lifted F).obj A).cycles i ≅ F.obj (A.cycles i) :=
  (A.sc i).mapCyclesIso F

theorem cycle (A : HomologicalComplex C c) (i : ι) :
    (cyc F A i).inv ≫ ((lifted F).obj A).iCycles i = F.map (A.iCycles i) :=
  (Iso.inv_comp_eq _).mpr ((A.sc i).mapCyclesIso_hom_iCycles F).symm

theorem projects (A : HomologicalComplex C c) (i : ι) :
    (cyc F A i).inv ≫ ((lifted F).obj A).homologyπ i = F.map (A.homologyπ i) ≫ (via F A i).inv :=
  projection F (A.sc i)

variable {A : ShortComplex (HomologicalComplex C c)} (h : A.ShortExact)

include h in
theorem exact : (A.map (lifted F)).ShortExact := by
  apply shortExact_of_degreewise_shortExact
  intro i
  exact ((shortExact_iff_degreewise_shortExact _).mp h i).map_of_exact F

theorem preserves (i j : ι) (hij : c.Rel i j) :
    (via F A.X₃ i).inv ≫ (exact F h).δ i j hij = F.map (h.δ i j hij) ≫ (via F A.X₁ j).inv := by
  obtain ⟨Z,z,a,y,hz,ha,hy⟩ := testing h i j
  have eq := rule h hij z a y ha hy
  let z' := F.map z ≫ (cyc F A.X₃ i).inv
  let y' := F.map y ≫ (cyc F A.X₁ j).inv
  have ha' : F.map a ≫ F.map (A.g.f i) = z' ≫ ((lifted F).obj A.X₃).iCycles i := by
    rw [show z' = _ ≫ _ from rfl,Category.assoc,cycle,← F.map_comp,← F.map_comp,ha]
  have hy' : y' ≫ ((lifted F).obj A.X₁).iCycles j ≫ F.map (A.f.f j) = F.map a ≫ F.map (A.X₂.d i j) := by
    rw [show y' = _ ≫ _ from rfl,Category.assoc,← Category.assoc (cyc F A.X₁ j).inv,cycle,← F.map_comp,
      ← F.map_comp,← F.map_comp,hy]
  have he : z' ≫ ((lifted F).obj A.X₃).homologyπ i ≫ (exact F h).δ i j hij =
      y' ≫ ((lifted F).obj A.X₁).homologyπ j := rule (exact F h) hij z' (F.map a) y' ha' hy'
  change (F.map z ≫ _) ≫ _ ≫ _ = (F.map y ≫ _) ≫ _ at he
  rw [Category.assoc,Category.assoc,← Category.assoc (cyc F A.X₃ i).inv,projects,projects,Category.assoc] at he
  let _ := hz
  apply (cancel_epi (F.map (A.X₃.homologyπ i))).mp
  apply (cancel_epi (F.map z)).mp
  rw [he,← F.map_comp_assoc,← eq]
  simp only [F.map_comp,Category.assoc]

end Snake

end SharpPeriods.RelativeBetti.LongExact
