module

public import PeriodRelativeBettiPerverse.Sections

@[expose] public section

/-!
# Local frames identify sections with all locally constant functions
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Perverse

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite TopCat.Presheaf Set Filter
open scoped Classical Topology

namespace Frame

variable {K : Type} [Field K] {T : TopCat.{0}} {F : Sh K T} {x : T} (s : Frame F x)
    {U W : Opens T} (h : s.Valid W)

theorem surjective : Function.Surjective (s.read h) := by
  intro f
  let V (i : W) : Opens T := ⟨Subtype.val '' {a : W | f a = f i},
    W.2.isOpenMap_subtype_val _ (f.isLocallyConstant.isOpen_fiber _)⟩
  have vv (i : W) : i.val ∈ V i := ⟨i,rfl,rfl⟩
  have le (i : W) : V i ≤ W := by rintro _ ⟨y,_,rfl⟩;exact y.2
  let w (i : W) := cut F ((le i).trans h.1) (s.lift (f i))
  have hg (i : W) (y : T) (hy : y ∈ V i) :
      germ F y hy (w i) = germ F y (h.1 (le i hy)) (s.lift (f ⟨y,le i hy⟩)) := by
    have he : f ⟨y,le i hy⟩ = f i := by obtain ⟨z,hz,rfl⟩ := hy;exact hz
    rw [he]
    exact germ_cut F _ _ _
  have he : IsCompatible F.presheaf V w := by
    intro i j
    refine section_ext F _ _ _ fun y hy => ?_
    change germ F y hy (cut F inf_le_left (w i)) = germ F y hy (cut F inf_le_right (w j))
    exact ((germ_cut F inf_le_left hy (w i)).trans (hg i y hy.1)).trans
      ((germ_cut F inf_le_right hy (w j)).trans (hg j y hy.2)).symm
  have hc : W ≤ iSup V := fun y hy => Opens.mem_iSup.mpr ⟨⟨y,hy⟩,vv ⟨y,hy⟩⟩
  obtain ⟨a,ha,_⟩ := F.existsUnique_gluing' V W (fun i => homOfLE (le i)) hc w he
  refine ⟨a,LocallyConstant.ext fun y => (s.coord_eq h y a (f y)).mpr ?_⟩
  have e : cut F (le y) a = w y := ha y
  exact (hg y y.val (vv y)).symm.trans ((congrArg (germ F y.val (vv y)) e.symm).trans (germ_cut F _ _ _))

def sections : sect F W ≃ₗ[K] LocallyConstant W (stalk F x) :=
  LinearEquiv.ofBijective (s.read h) ⟨s.injective h,s.surjective h⟩

theorem restrict (hU : U ≤ W) (a : sect F W) (y : U) :
    s.sections (s.smaller h hU) (cut F hU a) y = s.sections h a ⟨y.val,hU y.2⟩ :=
  congrArg (s.change h ⟨y.val,hU y.2⟩).inv (germ_cut F hU y.2 a)

end Frame

end SharpPeriods.RelativeBetti.Perverse
