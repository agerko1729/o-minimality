module

public import PeriodPureDegeneration.Lifting

@[expose] public section

/-! # Homogeneous cycles for adjacent steps of a filtered complex -/

noncomputable section

open Set Function
open scoped Classical
namespace SharpPeriods.PureGraded
open AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleDiagram Deligne PureDegeneration
variable {C : System} {P : Grade C} (F : Filtration P) (k : ℕ) (p : ℤ)

/-- Degree-k cocycles represented by forms in the indicated step. -/
def cycles : Submodule ℂ C.Z where
  carrier := {v | P.part k v.val = v.val ∧ v.val ∈ F.sub p}
  zero_mem' := ⟨map_zero _,Submodule.zero_mem _⟩
  add_mem' h g := ⟨by simp only [Submodule.coe_add,map_add,h.1,g.1],Submodule.add_mem _ h.2 g.2⟩
  smul_mem' _ _ h := ⟨by simp only [Submodule.coe_smul,map_smul,h.1],Submodule.smul_mem _ _ h.2⟩

def cls : cycles F k p →ₗ[ℂ] F.on k p :=
  ((P.at' k).comp (C.cls.comp (cycles F k p).subtype)).codRestrict _
    (fun x => ⟨x.val,x.prop.2,rfl⟩)

theorem cls_eq (x : cycles F k p) : (cls F k p x).val.val = C.cls x.val := by
  change P.mark k (C.cls x.val) = _
  rw [Grade.cls,show P.z k x.val = x.val from Subtype.ext x.prop.1]

theorem onto : Surjective (cls F k p) := by
  rintro ⟨v,hv⟩
  obtain ⟨x,hx,he,eq⟩ := (F.mem k p v).mp hv
  let y : cycles F k p := ⟨x,hx,he⟩
  exact ⟨y,Subtype.ext (Subtype.ext ((cls_eq F k p y).trans eq))⟩

def next := (F.on k (p+1)).comap (F.on k p).subtype
local instance stepsAdd : AddCommGroup (F.on k p) := (F.on k p).addCommGroup
local instance stepsModule : Module ℂ (F.on k p) := (F.on k p).module

abbrev Piece := (F.on k p) ⧸ next F k p

def leading := (next F k p).mkQ.comp (cls F k p)
theorem all_leading : Surjective (leading F k p) := (next F k p).mkQ_surjective.comp (onto F k p)

end SharpPeriods.PureGraded
