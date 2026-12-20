module

public import PeriodBettiModel.Joint

@[expose] public section

/-!
# Local products transfer across models of the same family
-/

noncomputable section

namespace SharpPeriods.BettiModel

open Set Function CategoryTheory RelativeBetti Cycles.Transport unitInterval
open scoped Topology
set_option autoImplicit false

variable {S X Y Z : Type} [TopologicalSpace S] [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]


variable {F : Family S X} {G : Family S Y}
namespace Model
variable (e : Model F G)

def total (U : Set S) : C(F.bundle.total U,G.bundle.total U) where
  toFun z := ⟨(z.val.1,(e.fiber z.val.1 ⟨z.val.2,z.2.2⟩).val),z.2.1,(e.fiber _ _).property⟩
  continuous_toFun := ((continuous_fst.comp continuous_subtype_val).prodMk
    (e.joint (continuous_fst.comp continuous_subtype_val) (continuous_snd.comp continuous_subtype_val)
      (fun z : F.bundle.total U => z.2.2))).subtype_mk _

variable {U : Set S} (P : Product G.bundle U)

def product : Product F.bundle U where
  Model := P.Model
  relative := P.relative
  iso s h := (P.iso s h).trans (e.fiber s).symm
  preserves s h v := (P.preserves s h v).trans (e.symm.boundary _ _)
  projection := P.projection.comp (e.total U)
  inverse s h v := P.inverse s h (e.fiber s v)

theorem continuous (h : P.Joint) : (e.product P).Joint :=
  e.symm.joint (continuous_subtype_val.comp continuous_fst) h
    (fun z : U × P.Model => (P.iso z.1.val z.1.2 z.2).property)

include e in
theorem trivializes (h : G.Trivializes) : F.Trivializes := by
  intro s
  obtain ⟨U,P,p,q⟩ := h s
  exact ⟨U,e.product P,p,e.continuous P q⟩

end Model


end SharpPeriods.BettiModel
