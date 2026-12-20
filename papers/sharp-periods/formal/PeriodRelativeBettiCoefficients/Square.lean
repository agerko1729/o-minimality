module

public import PeriodRelativeBettiRational.Compare

@[expose] public section

/-!
# Computing cohomology after two successive exact functors
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Coefficients

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex

variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D]
  (L : ShortComplex A) (F : A ⥤ B) (G : B ⥤ D)
  [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]

theorem projection : (L.map F).homologyπ ≫ (L.mapHomologyIso F).hom =
    (L.mapCyclesIso F).hom ≫ F.map L.homologyπ := by
  let h := L.homologyData.left
  rw [h.mapHomologyIso_eq,h.mapCyclesIso_eq]
  change (L.map F).homologyπ ≫ (h.map F).homologyIso.hom ≫ F.map h.homologyIso.inv =
    ((h.map F).cyclesIso.hom ≫ F.map h.cyclesIso.inv) ≫ F.map L.homologyπ
  erw [← Category.assoc,(h.map F).homologyπ_comp_homologyIso_hom]
  have e : h.π ≫ h.homologyIso.inv = h.cyclesIso.inv ≫ L.homologyπ := by
    apply (cancel_mono h.homologyIso.hom).mp
    rw [Category.assoc,Category.assoc,h.homologyπ_comp_homologyIso_hom]
    simp
  change ((h.map F).cyclesIso.hom ≫ F.map h.π) ≫ F.map h.homologyIso.inv = _
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  exact congrArg ((h.map F).cyclesIso.hom ≫ ·)
    ((F.map_comp _ _).symm.trans ((F.congr_map e).trans (F.map_comp _ _)))

abbrev second := (L.map F).map G

def across : (second L F G).homology ≅ G.obj (F.obj L.homology) :=
  (L.map F).mapHomologyIso G ≪≫ G.mapIso (L.mapHomologyIso F)

def onCycles : (second L F G).cycles ≅ G.obj (F.obj L.cycles) :=
  (L.map F).mapCyclesIso G ≪≫ G.mapIso (L.mapCyclesIso F)

theorem interior : (onCycles L F G).hom ≫ G.map (F.map L.iCycles) = (second L F G).iCycles := by
  unfold onCycles
  rw [Iso.trans_hom,Functor.mapIso_hom,Category.assoc,← Functor.map_comp,mapCyclesIso_hom_iCycles,
    mapCyclesIso_hom_iCycles]

theorem boundary : (second L F G).homologyπ ≫ (across L F G).hom =
    (onCycles L F G).hom ≫ G.map (F.map L.homologyπ) := by
  unfold onCycles across
  simp only [Iso.trans_hom,Functor.mapIso_hom]
  rw [← Category.assoc,projection,Category.assoc,← Functor.map_comp,projection,Functor.map_comp,Category.assoc]

variable (F' : A ⥤ C) (G' : C ⥤ D)
  [F'.Additive] [PreservesFiniteLimits F'] [PreservesFiniteColimits F']
  [G'.Additive] [PreservesFiniteLimits G'] [PreservesFiniteColimits G']

theorem square (t : F ⋙ G ⟶ F' ⋙ G') (φ : second L F G ⟶ second L F' G') (h : φ.τ₂ = t.app L.X₂) :
    homologyMap φ ≫ (across L F' G').hom = (across L F G).hom ≫ t.app L.homology := by
  have hc : cyclesMap φ ≫ (onCycles L F' G').hom = (onCycles L F G).hom ≫ t.app L.cycles := by
    apply (cancel_mono (G'.map (F'.map L.iCycles))).mp
    have hp : t.app L.cycles ≫ G'.map (F'.map L.iCycles) = G.map (F.map L.iCycles) ≫ t.app L.X₂ :=
      (t.naturality _).symm
    rw [Category.assoc,interior,cyclesMap_i,h,Category.assoc,hp,← Category.assoc,interior]
  have hp : t.app L.cycles ≫ G'.map (F'.map L.homologyπ) =
      G.map (F.map L.homologyπ) ≫ t.app L.homology := (t.naturality _).symm
  apply (cancel_epi (second L F G).homologyπ).mp
  rw [homologyπ_naturality_assoc,boundary,← Category.assoc,hc,Category.assoc,hp,← Category.assoc,← boundary,
    Category.assoc]

end SharpPeriods.RelativeBetti.Coefficients
