module

public import Mathlib.Topology.Sheaves.Abelian
public import Mathlib.Topology.Sheaves.Sheafify
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

@[expose] public section

/-!
# Finite local systems described by independent germs of local sections
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Perverse

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite TopCat.Presheaf Set Filter
open scoped Classical Topology

abbrev Mod (K : Type) [Field K] := ModuleCat.{0} K
abbrev Sh (K : Type) [Field K] (T : TopCat.{0}) := TopCat.Sheaf (Mod K) T

abbrev fiber (K : Type) [Field K] {T : TopCat.{0}} (x : T) : Sh K T ⥤ Mod K :=
  TopCat.Sheaf.forget (Mod K) T ⋙ stalkFunctor (Mod K) x

variable {K : Type} [Field K] {T : TopCat.{0}} (F : Sh K T) (x : T)

abbrev stalk := (fiber K x).obj F
abbrev sect (U : Opens T) := F.presheaf.obj (op U)
abbrev germ {U : Opens T} (hx : x ∈ U) : sect F U ⟶ stalk F x := F.presheaf.germ U x hx

/-- Choose linear representatives of the stalk on a neighborhood. -/
structure Frame where
  U : Opens T
  mem : x ∈ U
  lift : stalk F x ⟶ sect F U
  center : lift ≫ germ F x mem = 𝟙 _

namespace Frame

variable {F x} (s : Frame F x) (y : T)

def atY : stalk F x ⟶ stalk F y :=
  if h : y ∈ s.U then s.lift ≫ germ F y h else 0

theorem at_in (h : y ∈ s.U) : atY s y = s.lift ≫ germ F y h := dite_eq_left h

def Good := ∀ᶠ y in 𝓝 x, IsIso (s.atY y)

end Frame

/-- A finite local system has at each point a finite basis of
stalk elements lifted to sections whose germs remain a basis. -/
def LocalSystem : ObjectProperty (Sh K T) := fun F =>
  ∀ x, FiniteDimensional K (stalk F x) ∧ ∃ s : Frame F x, s.Good

theorem exists_frame [FiniteDimensional K (stalk F x)] : Nonempty (Frame F x) := by
  let A := Module.finBasis K (stalk F x)
  choose W hx v hv using fun i => F.presheaf.exists_germ_eq (A i)
  let U : Opens T := ⟨⋂ i, (W i : Set T),isOpen_iInter_of_finite fun i => (W i).2⟩
  have h : x ∈ U := mem_iInter.mpr hx
  have le (i) : U ≤ W i := iInter_subset _ i
  let w (i) := F.presheaf.map (homOfLE (le i)).op (v i)
  let s := ModuleCat.ofHom (A.constr K w)
  refine ⟨⟨U,h,s,ModuleCat.hom_ext (A.ext fun i => ?_)⟩⟩
  change F.presheaf.germ U x h ((A.constr K w) (A i)) = A i
  rw [A.constr_basis]
  exact (F.presheaf.germ_res_apply (homOfLE (le i)) x h (v i)).trans (hv i)

theorem of_chart {M : Mod K} {U : Opens T} (hx : x ∈ U) (s : M ⟶ sect F U)
    (h : ∀ y (hy : y ∈ U), IsIso (s ≫ germ F y hy)) [FiniteDimensional K M] :
    FiniteDimensional K (stalk F x) ∧ ∃ t : Frame F x, t.Good := by
  let e := @asIso _ _ _ _ _ (h x hx)
  have ec : e.hom = s ≫ germ F x hx := rfl
  let t : Frame F x := ⟨U,hx,e.inv ≫ s,by rw [Category.assoc,← ec,Iso.inv_hom_id]⟩
  refine ⟨e.toLinearEquiv.finiteDimensional,t,?_⟩
  filter_upwards [U.2.mem_nhds hx] with y hy
  rw [t.at_in y hy]
  change IsIso ((e.inv ≫ s) ≫ germ F y hy)
  let _ := h y hy
  rw [Category.assoc]
  infer_instance

end SharpPeriods.RelativeBetti.Perverse
