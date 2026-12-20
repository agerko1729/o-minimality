module

public import PeriodHodgeSheaf.Germs

@[expose] public section

/-!
# Sections of the stalk system recover the original sheaf
-/

noncomputable section

open Set Filter CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped Classical Topology

namespace SharpPeriods.HodgeSheaf

namespace Stalks

variable {X : TopCat.{0}} (B : TopCat.Sheaf (ModuleCat.{0} ℂ) X)
variable {U W : Opens X} {x : X}

theorem system : (rule B).System where
  near := by
    rintro x s ⟨U, hx, u, e⟩
    filter_upwards [U.2.mem_nhds hx, eventually_eventually_nhds.mpr e] with y hy ey
    exact ⟨U, hy, u, ey⟩
  unique := by
    rintro x s t ⟨U, hx, u, e⟩ ⟨W, hw, w, f⟩ h
    have k := e.self_of_nhds.trans (h.trans f.self_of_nhds.symm)
    rw [field_eq _ _ hx, field_eq _ _ hw] at k
    obtain ⟨O, ho, a, b, he⟩ := B.presheaf.germ_eq x hx hw u w k
    filter_upwards [O.2.mem_nhds ho, e, f] with y hy ey fy
    rw [← ey, ← fy, ← res B a u hy, ← res B b w hy]
    exact congrArg (fun v => field B v y) he
  onto x v := by
    obtain ⟨U, hx, s, he⟩ := B.presheaf.exists_germ_eq v
    exact ⟨field B s, ⟨U, hx, s, .of_forall (fun _ => rfl)⟩, (field_eq B s hx).trans he⟩

def toSection (U : Opens X) : B.presheaf.obj (op U) →ₗ[ℂ] (rule B).sections U where
  toFun s := ⟨field B s, (fun _ h => ⟨U, h, s, .of_forall (fun _ => rfl)⟩),
    fun _ h => dite_eq_right h⟩
  map_add' s t := by
    apply Rule.ext
    intro x hx
    change field B (s+t) x = field B s x + field B t x
    rw [field_eq _ _ hx, field_eq _ _ hx, field_eq _ _ hx, map_add]
  map_smul' c s := by
    apply Rule.ext
    intro x hx
    change field B (c • s) x = c • field B s x
    rw [field_eq _ _ hx, field_eq _ _ hx, map_smul]

def canonical : B ⟶ (rule B).sheaf := ObjectProperty.homMk {
  app U := ModuleCat.ofHom (toSection B U.unop)
  naturality _ _ i := by
    refine ModuleCat.hom_ext (LinearMap.ext fun u => ?_)
    exact Rule.ext _ fun x hx =>
      (res B i.unop u hx).trans ((rule B).res_eq (leOfHom i.unop) (toSection B _ u) hx).symm }

theorem canonical_stalk (x : X) :
    ((TopCat.Presheaf.stalkFunctor _ x).map (canonical B).hom).hom =
      ((system B).fiber x).symm.toLinearMap := by
  apply LinearMap.ext
  intro v
  obtain ⟨U, hx, s, rfl⟩ := B.presheaf.exists_germ_eq v
  apply ((system B).fiber x).injective
  have h : ((TopCat.Presheaf.stalkFunctor _ x).map (canonical B).hom).hom
      ((B.presheaf.germ U x hx).hom s) = (rule B).germ hx (toSection B U s) :=
    ConcreteCategory.congr_hom (TopCat.Presheaf.stalkFunctor_map_germ U x hx (canonical B).hom) s
  exact (congrArg ((system B).fiber x) h).trans (((system B).at_germ hx _).trans
    ((field_eq B s hx).trans (((system B).fiber x).apply_symm_apply _).symm))

instance (x : X) : IsIso ((TopCat.Presheaf.stalkFunctor _ x).map (canonical B).hom) := by
  apply (ConcreteCategory.isIso_iff_bijective _).2
  change Function.Bijective ((TopCat.Presheaf.stalkFunctor _ x).map (canonical B).hom).hom
  rw [canonical_stalk]
  exact ((system B).fiber x).symm.bijective

instance : IsIso (canonical B) := TopCat.Presheaf.isIso_of_stalkFunctor_map_iso (canonical B)

end Stalks

end SharpPeriods.HodgeSheaf
