module

public import PeriodBettiModel.Joint

@[expose] public section

/-!
# Naturality on the pullbacks of the whole pair to an interval
-/

noncomputable section

namespace SharpPeriods.BettiModel

open Set Function CategoryTheory RelativeBetti Cycles.Transport unitInterval
open scoped Topology
set_option autoImplicit false

variable {S X Y Z : Type} [TopologicalSpace S] [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]


variable {F : Family S X} {G : Family S Y}
namespace Model
variable (e : Model F G)
variable {s t : S} (γ : Path s t)

def interval : C((F.bundle.pull γ).right,(G.bundle.pull γ).right) where
  toFun z := ⟨(z.val.1,(e.fiber (γ z.val.1) ⟨z.val.2,z.2⟩).val),(e.fiber _ _).property⟩
  continuous_toFun := ((continuous_fst.comp continuous_subtype_val).prodMk
    (e.joint (γ.continuous.comp (continuous_fst.comp continuous_subtype_val))
      (continuous_snd.comp continuous_subtype_val) (fun z : (F.bundle.pull γ).right => z.2))).subtype_mk _

def morphism : F.bundle.pull γ ⟶ G.bundle.pull γ :=
  ofMap (e.interval γ) (fun z q => (e.boundary (γ z.val.1) ⟨z.val.2,z.2⟩).mp q)

variable (i : I) {x : S} (hx : γ i=x)

theorem commute : F.bundle.includeAt γ i hx ≫ e.morphism γ=(e.map x).hom ≫ G.bundle.includeAt γ i hx := by
  subst x
  ext <;> rfl

theorem square : Monodromy.entry F γ i hx ≫ e.morphism γ=(e.pair x).hom ≫ Monodromy.entry G γ i hx := by
  simp only [Monodromy.entry,pair,Iso.trans_hom,Iso.symm_hom,Category.assoc,Iso.inv_hom_id_assoc,commute]
end Model


end SharpPeriods.BettiModel
