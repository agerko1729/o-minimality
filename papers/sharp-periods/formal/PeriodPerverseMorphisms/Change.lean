module

public import PeriodPerverseMorphisms.Square
public import PeriodPerverseMorphisms.Functor
public import PeriodRelativeBettiCoefficients

@[expose] public section

/-!
# Morphisms under a change of realization and extension of scalars
-/

noncomputable section

open Set Filter Function CategoryTheory AlgebraicGeometry
open scoped Classical SharpPeriods.Schemes AlgebraicGeometry Topology

namespace SharpPeriods.PerverseMorphisms

namespace Change
variable {C D E : Type*} [Category C] [Category D] [Category E]
  (F : C ⥤ D) (G : D ⥤ E) {A B : C} {X Y : D} {U V : E}

def send (a : X ≅ F.obj A) (b : Y ≅ F.obj B) (k : A ⟶ B) := a.hom ≫ F.map k ≫ b.inv

theorem commute (a : X ≅ F.obj A) (b : Y ≅ F.obj B) (k : A ⟶ B) :
    send F a b k ≫ b.hom = a.hom ≫ F.map k := by
  simp only [send,Category.assoc,Iso.inv_hom_id,Category.comp_id]

theorem injective [F.Faithful] (a : X ≅ F.obj A) (b : Y ≅ F.obj B) : Injective (send F a b) := by
  intro i j h
  exact F.map_injective ((cancel_mono b.inv).mp ((cancel_epi a.hom).mp h))

theorem bijective [F.Full] [F.Faithful] (a : X ≅ F.obj A) (b : Y ≅ F.obj B) : Bijective (send F a b) := by
  refine ⟨injective F a b,fun e => ?_⟩
  obtain ⟨g,hg⟩ := F.map_surjective (a.inv ≫ e ≫ b.hom)
  exact ⟨g,by simp only [send,hg,Category.assoc,Iso.hom_inv_id_assoc,Iso.hom_inv_id,Category.comp_id]⟩

theorem successive (a : X ≅ F.obj A) (b : Y ≅ F.obj B) (c : U ≅ G.obj X) (d : V ≅ G.obj Y) (k : A ⟶ B) :
    send G c d (send F a b k) = send (F ⋙ G) (c ≪≫ G.mapIso a) (d ≪≫ G.mapIso b) k := by
  simp only [send,Functor.map_comp,Iso.trans_hom,Iso.trans_inv,Functor.mapIso_hom,Functor.mapIso_inv,
    Functor.comp_map,Category.assoc]

theorem natural {F' : C ⥤ D} (θ : F ≅ F') (a : X ≅ F.obj A) (b : Y ≅ F.obj B) (k : A ⟶ B) :
    send F a b k = send F' (a ≪≫ θ.app A) (b ≪≫ θ.app B) k := by
  unfold send
  change _ = (a.hom ≫ θ.hom.app A) ≫ F'.map k ≫ θ.inv.app B ≫ b.inv
  rw [Category.assoc,← θ.hom.naturality_assoc,Iso.hom_inv_id_app_assoc]

theorem send_map (a : X ≅ F.obj A) (b : Y ≅ F.obj B) (k : A ⟶ B) :
    G.map (send F a b k) = send (F ⋙ G) (G.mapIso a) (G.mapIso b) k := by
  simp only [send,Functor.map_comp,Functor.mapIso_hom,Functor.mapIso_inv,Functor.comp_map]
end Change

end SharpPeriods.PerverseMorphisms
