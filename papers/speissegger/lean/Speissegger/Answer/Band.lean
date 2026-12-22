module

public import Speissegger.Answer.Interval

/-! # A band over an interval is homeomorphic to the plane -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Speissegger.Question
set_option autoImplicit false


namespace Interval

variable {I : Set ℝ} {a b : Option (ℝ → ℝ)}

def lower (a : Option (ℝ → ℝ)) (x : ℝ) := lo (a.map fun f => f x)
def upper (b : Option (ℝ → ℝ)) (x : ℝ) := hi (b.map fun f => f x)

lemma continuous_lower (ha : ∀ f, a = some f → ContinuousOn f I) : ContinuousOn (lower a) I := by
  cases a with
  | none => exact continuousOn_const
  | some f => exact continuous_encode.comp_continuousOn (ha f rfl)

lemma continuous_upper (hb : ∀ f, b = some f → ContinuousOn f I) : ContinuousOn (upper b) I := by
  cases b with
  | none => exact continuousOn_const
  | some f => exact continuous_encode.comp_continuousOn (hb f rfl)

def bandHomeo (ha : ∀ f, a = some f → ContinuousOn f I) (hb : ∀ f, b = some f → ContinuousOn f I)
    (hne : ∀ x ∈ I, (intervalAt a b x).Nonempty) : (I × ℝ) ≃ₜ strip I a b := by
  let l := lower a
  let u := upper b
  have hg (x) (hx : x ∈ I) : Good (l x) (u x) := good (hne x hx)
  have hh (x y) : y ∈ intervalAt a b x ↔ encode y ∈ Ioo (l x) (u x) := bounds _ _ _
  let F : I × ℝ → strip I a b := fun z =>
    ⟨(z.1.val,put (l z.1.val) (u z.1.val) z.2),z.1.property,
      (hh _ _).mpr ((hg _ z.1.property).put z.2)⟩
  let G : strip I a b → I × ℝ := fun z =>
    (⟨z.val.1,z.property.1⟩,get (l z.val.1) (u z.val.1) z.val.2)
  refine { toFun := F, invFun := G, left_inv := ?_, right_inv := ?_,
           continuous_toFun := ?_, continuous_invFun := ?_ }
  · intro z
    exact Prod.ext rfl ((hg _ z.1.property).get_put z.2)
  · intro z
    exact Subtype.ext (Prod.ext rfl ((hg _ z.property.1).put_get ((hh _ _).mp z.property.2)))
  · have hx : Continuous (fun z : I × ℝ => z.1.val) := continuous_subtype_val.comp continuous_fst
    have hl : Continuous (fun z : I × ℝ => l z.1.val) :=
      (continuous_lower ha).comp_continuous hx (fun z => z.1.property)
    have hu : Continuous (fun z : I × ℝ => u z.1.val) :=
      (continuous_upper hb).comp_continuous hx (fun z => z.1.property)
    exact (hx.prodMk (continuous_put hl hu continuous_snd (fun z => hg _ z.1.property))).subtype_mk _
  have hx : Continuous (fun z : strip I a b => z.val.1) := continuous_subtype_val.fst
  have hl : Continuous (fun z : strip I a b => l z.val.1) :=
    (continuous_lower ha).comp_continuous hx (fun z => z.property.1)
  have hu : Continuous (fun z : strip I a b => u z.val.1) :=
    (continuous_upper hb).comp_continuous hx (fun z => z.property.1)
  exact (hx.subtype_mk _).prodMk (continuous_get hl hu continuous_subtype_val.snd
    (fun z => hg _ z.property.1) (fun z => (hh _ _).mp z.property.2))

end Interval
end Speissegger.Question
