module

public import PeriodDerivedImage.Sheaves
public import PeriodHodgeSheaf.Represented

@[expose] public section

/-!
# Injective sheaves are flasque
-/

noncomputable section

open Set Filter CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped Classical Topology

namespace SharpPeriods.DerivedImage

open HodgeSheaf

variable {X Y : TopCat.{0}}

open TopCat.Sheaf (IsFlasque)
variable {A B : Sh X}

theorem of_retract (i : A ⟶ B) (r : B ⟶ A) (e : i ≫ r = 𝟙 A) [IsFlasque B] :
    IsFlasque A where
  epi {U V} t := by
    have h : i.hom.app V ≫ r.hom.app V = 𝟙 _ := congrArg (fun f : A ⟶ A => f.hom.app V) e
    have : Epi (r.hom.app V) := epi_of_epi_fac h
    have : Epi (B.obj.map t) := TopCat.Presheaf.IsFlasque.epi t
    exact epi_of_epi_fac (r.hom.naturality t).symm

variable (B)

/-- The sheaf of all assignments of a stalk element to each point
is flasque. There is no continuity or locality requirement. -/
def assignments : Rule (fun x => ↑(Stalks.fiber B x)) where
  atPoint _ := ⊤
  congr _ _ := Submodule.mem_top

instance : IsFlasque (assignments B).sheaf where
  epi {U V} t := by
    apply (ModuleCat.epi_iff_surjective _).2
    change Function.Surjective ((assignments B).res (leOfHom t.unop))
    intro s
    let u : (assignments B).sections U.unop := ⟨s.val, fun _ _ => Submodule.mem_top,
      fun x hx => s.property.2 x (fun hy => hx (leOfHom t.unop hy))⟩
    exact ⟨u, Rule.ext _ fun x hx => (assignments B).res_eq _ u hx⟩

def forgetLocal : (Stalks.rule B).sheaf ⟶ (assignments B).sheaf := ObjectProperty.homMk {
  app _ := ModuleCat.ofHom (Submodule.inclusion (fun _ h => ⟨fun _ _ => Submodule.mem_top, h.2⟩))
  naturality _ _ _ := rfl }

instance : Mono (forgetLocal B) where
  right_cancellation f g h := by
    refine CategoryTheory.Sheaf.hom_ext (NatTrans.ext (funext fun U => ?_))
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro s
    have e := ConcreteCategory.congr_hom
      (congrArg (fun z : _ ⟶ (assignments B).sheaf => z.hom.app U) h) s
    exact Subtype.ext (congrArg (fun v : (assignments B).sections U.unop => v.val) e)

theorem injective_flasque [Injective B] : IsFlasque B := by
  let i := Stalks.canonical B ≫ forgetLocal B
  exact of_retract i (Injective.factorThru (𝟙 B) i) (Injective.comp_factorThru _ _)

end SharpPeriods.DerivedImage
