module

public import PeriodKoszul.Incidence
public import PeriodCartan.Diagram

@[expose] public section

/-!
# The ordered Čech incidence data for finite algebraic diagrams
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Koszul

open scoped BigOperators

open Finset Finset

variable (ι : Type*) [LinearOrder ι] [Fintype ι]

def index : Cartan.Index (Face ι) where
  levels := Fintype.card ι
  degree S := ⟨S.val.card - 1,by
    have h := S.val.card_le_univ
    have hn := card_pos.mpr (nonempty_iff_ne_empty.mpr S.prop)
    omega⟩
  below S T := S.val ⊆ T.val
  trans _ _ _ a b := a.trans b
  sign S T := incidence S.val T.val
  lower S T h := by
    obtain ⟨hl,he⟩ := incidence_lower h
    have hn := card_pos.mpr (nonempty_iff_ne_empty.mpr T.prop)
    exact ⟨hl,by dsimp only; omega⟩
  square := face_square

variable {ι} {V : Finset ι → Type*} [∀ S, AddCommGroup (V S)]

/-- Extend an unaugmented cochain by putting zero in the augmentation slot. -/
def extendFace (x : ∀ S : Face ι, V S.val) (T : Finset ι) : V T :=
  if h : T ≠ ∅ then x ⟨T,h⟩ else 0

omit [Fintype ι] in
theorem extendFace_apply (x : ∀ S : Face ι, V S.val) (S : Face ι) :
    extendFace x S.val = x S := dite_eq_left S.prop

variable (f : ∀ {S T : Finset ι}, S ⊆ T → V S →+ V T)
  (hf : ∀ {S T U : Finset ι} (a : S ⊆ T) (b : T ⊆ U) x, f b (f a x) = f (a.trans b) x)

def diagram : Cartan.Diagram (index ι) (fun S => V S.val) where
  map := fun h => f h
  comp := fun h g x => hf h g x

theorem diagram_apply (x : ∀ S : Face ι, V S.val) (S : Face ι) :
    (diagram f hf).boundary x S =
      ∑ i ∈ S.val, sign S.val i • f (erase_subset i S.val) (extendFace x (S.val.erase i)) := by
  let y (T : Finset ι) : V S.val := if h : T ⊆ S.val then f h (extendFace x T) else 0
  have hz : y ∅ = 0 := by simp [y,extendFace]
  have he (T : Face ι) : (diagram f hf).send S T (x T) = y T.val := by
    unfold Cartan.Diagram.send y
    rw [extendFace_apply]
    by_cases h : T.val ⊆ S.val
    · rw [dite_eq_left (show (index ι).below T S from h),dite_eq_left h]
      rfl
    · rw [dite_eq_right (show ¬(index ι).below T S from h),dite_eq_right h]
      rfl
  change ∑ T : Face ι, incidence S.val T.val • (diagram f hf).send S T (x T) = _
  simp only [he]
  rw [sum_faces (fun T => incidence S.val T • y T) (by rw [hz,smul_zero]),incidence_sum]
  simp only [y,dite_eq_left (erase_subset _ _)]

end SharpPeriods.Koszul
