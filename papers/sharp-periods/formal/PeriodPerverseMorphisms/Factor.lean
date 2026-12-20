module

public import PeriodPerverseMorphisms.Sections

@[expose] public section

/-!
# Factoring morphisms through a sheaf by pointwise inclusions on sections
-/

noncomputable section

open Set Filter Function CategoryTheory AlgebraicGeometry
open scoped Classical SharpPeriods.Schemes AlgebraicGeometry Topology

namespace SharpPeriods.PerverseMorphisms

namespace Factor
variable {T : TopCat.{0}} {A B C : TopCat.Sheaf (ModuleCat.{0} ℚ) T}
  (a : A ⟶ C) (b : B ⟶ C) (h : ∀ U, Injective (b.hom.app U).hom)
  (e : ∀ U v, ∃ w, (b.hom.app U).hom w = (a.hom.app U).hom v)
  (U : (TopologicalSpace.Opens T)ᵒᵖ)

def lift : A.presheaf.obj U →ₗ[ℚ] B.presheaf.obj U where
  toFun v := (e U v).choose
  map_add' x y := by
    apply h U
    rw [(e U (x+y)).choose_spec,map_add,map_add,(e U x).choose_spec,(e U y).choose_spec]
  map_smul' c x := by
    apply h U
    rw [(e U (c • x)).choose_spec,map_smul,map_smul,(e U x).choose_spec,RingHom.id_apply]

theorem eq (v : A.presheaf.obj U) : (b.hom.app U).hom (lift a b h e U v) = (a.hom.app U).hom v :=
  (e U v).choose_spec

def hom : A ⟶ B := ⟨{
  app U := ModuleCat.ofHom (lift a b h e U)
  naturality U V k := by
    refine ModuleCat.hom_ext (LinearMap.ext fun v => h V ?_)
    change (b.hom.app V).hom (lift a b h e V ((A.presheaf.map k).hom v)) =
      (b.hom.app V).hom ((B.presheaf.map k).hom (lift a b h e U v))
    have hh := ConcreteCategory.congr_hom (b.hom.naturality k) (lift a b h e U v)
    change (b.hom.app V).hom ((B.presheaf.map k).hom _) =
      (C.presheaf.map k).hom ((b.hom.app U).hom (lift a b h e U v)) at hh
    rw [eq,hh,eq]
    exact ConcreteCategory.congr_hom (a.hom.naturality k) v }⟩

theorem square : hom a b h e ≫ b = a := by
  refine Sheaf.hom_ext (NatTrans.ext (funext fun U => ModuleCat.hom_ext (LinearMap.ext fun v => ?_)))
  exact eq a b h e U v

include h in
theorem cancel {f g : A ⟶ B} (p : f ≫ b = g ≫ b) : f = g := by
  refine Sheaf.hom_ext (NatTrans.ext (funext fun U => ModuleCat.hom_ext (LinearMap.ext fun v => h U ?_)))
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg (fun t => t.hom) p) U) v

end Factor

end SharpPeriods.PerverseMorphisms
