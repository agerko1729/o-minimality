module

public import PeriodSchemes.Region
public import PeriodCech.Charts

@[expose] public section

/-!
# The affine schemes of all intersections and their restrictions
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Schemes

open Set CategoryTheory AlgebraicGeometry
open scoped Classical

open CategoryTheory.Limits

variable {X Y : Space} {m : ℕ} (C : Cover X m) (f : Y ⟶ X)

def names (i : Cech.Index m) := Finset.univ.filter (fun v : Fin m => v.succ ∈ Cech.setAt i)

def relative (i : Cech.Index m) := 0 ∈ Cech.setAt i

@[simp] theorem mem_names (i : Cech.Index m) (a : Fin m) : a ∈ names i ↔ a.succ ∈ Cech.setAt i := by
  simp [names]

theorem names_nonempty (i : Cech.Index m) : (names i).Nonempty := by
  obtain ⟨a,ha⟩ := Cech.chart_exists i
  exact ⟨a,(mem_names _ _).mpr ha⟩

theorem names_le {i j : Cech.Index m} (h : Cech.setAt i ⊆ Cech.setAt j) : names i ⊆ names j :=
  fun _ ha => (mem_names _ _).mpr (h ((mem_names _ _).mp ha))

/-- The affine intersection diagram of a scheme and a closed subscheme.
It can also be used with a cover for which affineness of the
individual intersections has been verified separately. -/
abbrev Regions := ∀ i : Cech.Index m, Region f (C.sectionAt (names i)) (relative i)

def Cover.regions [LocallyOfFiniteType X.hom] [IsClosedImmersion f.left]
    [IsAffineHom (pullback.diagonal X.hom)] : Regions C f :=
  fun i => Region.create f (C.section_affine (names_nonempty i)) (relative i)

namespace Regions

variable {C f} (T : Regions C f) (i j l : Cech.Index m)

theorem exists_arrow (h : Cech.setAt i ⊆ Cech.setAt j) : ∃ u, u ≫ (T i).into = (T j).into :=
  (T i).universal _ _ ((T j).inside.trans (C.section_mono (names_le h))) (fun hr => (T j).factors (h hr))

def arrow (h : Cech.setAt i ⊆ Cech.setAt j) : affine (T j).ring ⟶ affine (T i).ring :=
  (T.exists_arrow i j h).choose

theorem arrow_fac (h : Cech.setAt i ⊆ Cech.setAt j) : T.arrow i j h ≫ (T i).into = (T j).into :=
  (T.exists_arrow i j h).choose_spec

theorem inject {S : Space} {u v : S ⟶ affine (T i).ring}
    (he : u ≫ (T i).into = v ≫ (T i).into) : u = v :=
  Over.OverMorphism.ext ((cancel_mono (T i).into.left).mp (congrArg (fun a : S ⟶ X => a.left) he))

theorem arrow_id : T.arrow i i le_rfl = 𝟙 _ := by
  apply T.inject
  rw [T.arrow_fac,Category.id_comp]

theorem arrow_comp (h : Cech.setAt i ⊆ Cech.setAt j) (hk : Cech.setAt j ⊆ Cech.setAt l) :
    T.arrow j l hk ≫ T.arrow i j h = T.arrow i l (le_trans h hk) := by
  apply T.inject
  rw [Category.assoc,T.arrow_fac,T.arrow_fac,T.arrow_fac]

end Regions
end SharpPeriods.Schemes
