module

public import PeriodRelativeBettiPerverse.Near
public import Mathlib.Topology.LocallyConstant.Algebra

@[expose] public section

/-!
# Local section models for a sheaf with a finite frame
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Perverse

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite TopCat.Presheaf Set Filter
open scoped Classical Topology

variable {K : Type} [Field K] {T : TopCat.{0}} (F : Sh K T) {U W : Opens T}

abbrev cut (h : W ≤ U) : sect F U ⟶ sect F W := F.presheaf.map (homOfLE h).op

theorem germ_cut (h : W ≤ U) {x : T} (hx : x ∈ W) (a : sect F U) :
    germ F x hx (cut F h a) = germ F x (h hx) a :=
  F.presheaf.germ_res_apply (homOfLE h) x hx a

namespace Frame

variable {F} {x : T} (s : Frame F x)

def Valid (W : Opens T) := W ≤ s.U ∧ ∀ y ∈ W, IsIso (s.atY y)

theorem smaller (h : s.Valid U) (hw : W ≤ U) : s.Valid W := ⟨hw.trans h.1,fun _ hy => h.2 _ (hw hy)⟩

theorem domain (h : s.Good) : ∃ W : Opens T, x ∈ W ∧ s.Valid W := by
  obtain ⟨W,hW,ho,hx⟩ := mem_nhds_iff.mp (inter_mem (s.U.2.mem_nhds s.mem) h)
  exact ⟨⟨W,ho⟩,hx,fun _ hy => (hW hy).1,fun _ hy => (hW hy).2⟩

variable (h : s.Valid W)

def change (y : W) : stalk F x ≅ stalk F y.val := @asIso _ _ _ _ _ (h.2 y.val y.2)
def coord (y : W) : sect F W ⟶ stalk F x := germ F y.val y.2 ≫ (s.change h y).inv

theorem coord_val (y : W) (a : sect F W) :
    germ F y.val (h.1 y.2) (s.lift (s.coord h y a)) = germ F y.val y.2 a := by
  have he : (s.change h y).hom = s.lift ≫ germ F y.val (h.1 y.2) := s.at_in _ _
  have hh := (s.change h y).inv_hom_id
  rw [he] at hh
  exact ConcreteCategory.congr_hom hh (germ F y.val y.2 a)

theorem coord_eq (y : W) (a : sect F W) (v : stalk F x) :
    s.coord h y a = v ↔ germ F y.val (h.1 y.2) (s.lift v) = germ F y.val y.2 a := by
  constructor
  · rintro rfl
    exact s.coord_val h y a
  intro e
  let _ := h.2 y y.2
  apply ((ConcreteCategory.isIso_iff_bijective (s.atY y)).mp inferInstance).1
  rw [s.at_in y (h.1 y.2)]
  exact (s.coord_val h y a).trans e.symm

theorem local_coord (a : sect F W) : IsLocallyConstant (fun y => s.coord h y a) := by
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun y => ?_
  have hh := same _ _ (s.coord_val h y a)
  filter_upwards [(continuous_subtype_val.tendsto y).eventually hh] with z hz
  exact (s.coord_eq h z a _).mpr (hz _ _)

def read : sect F W →ₗ[K] LocallyConstant W (stalk F x) where
  toFun a := ⟨fun y => s.coord h y a,s.local_coord h a⟩
  map_add' a b := LocallyConstant.ext fun y => map_add (s.coord h y).hom a b
  map_smul' c a := LocallyConstant.ext fun y => map_smul (s.coord h y).hom c a

theorem injective : Function.Injective (s.read h) := by
  intro a b e
  refine section_ext F W a b fun y hy => ?_
  let z : W := ⟨y,hy⟩
  have hz : s.coord h z a = s.coord h z b := congrArg (fun v : LocallyConstant W (stalk F x) => v z) e
  exact (s.coord_val h z a).symm.trans (hz ▸ s.coord_val h z b)

end Frame

end SharpPeriods.RelativeBetti.Perverse
