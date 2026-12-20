module

public import PeriodRelativeBettiPerverse.Frames

@[expose] public section

/-!
# Maps of sheaves commute with local representatives near their center
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Perverse

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite TopCat.Presheaf Set Filter
open scoped Classical Topology

variable {K : Type} [Field K] {T : TopCat.{0}} {F G : Sh K T} {x : T}

theorem same {U V : Opens T} {hu : x ∈ U} {hv : x ∈ V} (u : sect F U) (v : sect F V)
    (he : germ F x hu u = germ F x hv v) :
    ∀ᶠ y in 𝓝 x, ∀ (h₁ : y ∈ U) (h₂ : y ∈ V), germ F y h₁ u = germ F y h₂ v := by
  obtain ⟨W,hw,a,b,h⟩ := F.presheaf.germ_eq x hu hv u v he
  filter_upwards [W.2.mem_nhds hw] with y hy _ _
  exact F.presheaf.germ_ext W hy a b h

namespace Frame

variable (s : Frame F x) (t : Frame G x) (f : F ⟶ G)

theorem natural_value (a : stalk F x) :
    ∀ᶠ y in 𝓝 x, (fiber K y).map f (s.atY y a) = t.atY y ((fiber K x).map f a) := by
  let v := f.hom.app (op s.U) (s.lift a)
  let w := t.lift ((fiber K x).map f a)
  have hv (y : T) (hy : y ∈ s.U) :
      (fiber K y).map f (germ F y hy (s.lift a)) = germ G y hy v :=
    stalkFunctor_map_germ_apply s.U y hy f.hom (s.lift a)
  have hs : germ F x s.mem (s.lift a) = a := ConcreteCategory.congr_hom s.center a
  have ht : germ G x t.mem w = (fiber K x).map f a := ConcreteCategory.congr_hom t.center _
  have he : germ G x s.mem v = germ G x t.mem w := by rw [← hv,hs,ht]
  filter_upwards [s.U.2.mem_nhds s.mem,t.U.2.mem_nhds t.mem,same v w he] with y h₁ h₂ h
  rw [s.at_in y h₁,t.at_in y h₂]
  exact (hv y h₁).trans (h h₁ h₂)

theorem natural [FiniteDimensional K (stalk F x)] :
    ∀ᶠ y in 𝓝 x, s.atY y ≫ (fiber K y).map f = (fiber K x).map f ≫ t.atY y := by
  let A := Module.finBasis K (stalk F x)
  filter_upwards [eventually_all.mpr (fun i => s.natural_value t f (A i))] with y h
  exact ModuleCat.hom_ext (A.ext h)

end Frame

instance : (LocalSystem (K := K) (T := T)).IsClosedUnderIsomorphisms where
  of_iso {F G} e h x := by
    obtain ⟨h,s,hs⟩ := h x
    let _ := h
    have : FiniteDimensional K (stalk G x) := ((fiber K x).mapIso e).toLinearEquiv.finiteDimensional
    obtain ⟨t⟩ := exists_frame G x
    refine ⟨this,t,?_⟩
    filter_upwards [hs,s.natural t e.hom] with y h₁ h₂
    let _ := h₁
    exact IsIso.of_isIso_fac_left h₂.symm

theorem zero_system (F : Sh K T) (h : IsZero F) : LocalSystem F := by
  have hi (x : T) : IsZero (stalk F x) := (fiber K x).map_isZero h
  intro x
  let _ := (ModuleCat.isZero_iff_subsingleton.mp (hi x))
  obtain ⟨s⟩ := exists_frame F x
  exact ⟨inferInstance,s,Filter.Eventually.of_forall fun y => (hi x).isIso (hi y) _⟩

end SharpPeriods.RelativeBetti.Perverse
