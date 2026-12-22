module

public import Speissegger.Subanalytic.Language

@[expose] public section

/-! # Products and scalar multiples preserve algebraic compatibility -/

noncomputable section
open Speissegger.Subanalytic

namespace Speissegger.COne

set_option autoImplicit false

variable {A B E : Type}
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem respects_pair {f : A → B} {g : A → E} (hf : Respects f) (hg : Respects g) :
    Respects (fun x => (f x,g x)) := by
  intro X p K h hh
  exact K.maps_pair (hf K hh) (hg K hh)

theorem respects_smul {f : A → ℝ} {g : A → E} (hf : Respects f) (hg : Respects g) :
    Respects (fun x => f x • g x) := by
  intro X p K h hh L
  refine K.congr (K.mul (K.of_maps (hf K hh)) (hg K hh L)) (.of_forall fun x => ?_)
  exact (L.map_smul (f (h x)) (g (h x))).symm

theorem respects_fst : Respects (Prod.fst : A × B → A) :=
  Respects.linear (ContinuousLinearMap.fst ℝ A B)

theorem respects_snd : Respects (Prod.snd : A × B → B) :=
  Respects.linear (ContinuousLinearMap.snd ℝ A B)

end Speissegger.COne
