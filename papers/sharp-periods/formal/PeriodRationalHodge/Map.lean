module

public import PeriodRationalHodge.Naturality

@[expose] public section

/-!
# The induced transport on a quotient of two weight steps
-/

noncomputable section

open Set Filter Function Module
open scoped Classical Topology

namespace SharpPeriods.RationalHodge

open Hodge
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {n : ℕ} {L : Set V}
variable {U T : Submodule ℂ V} {U' T' : Submodule ℂ W} (f : V ≃ₗ[ℂ] W)

def Agrees (P : Set V) (Q : Set W) := ∀ v, f v ∈ Q ↔ v ∈ P

theorem image (h : Agrees f U U') : U.map f.toLinearMap = U' := by
  ext w
  obtain ⟨v,rfl⟩ := f.surjective w
  refine ⟨?_,fun e => ⟨v,(h v).mp e,rfl⟩⟩
  rintro ⟨u,hu,he⟩
  exact (h v).mpr (f.injective he ▸ hu)

variable (u : Agrees f U U') (t : Agrees f T T')
def restrict : T ≃ₗ[ℂ] T' := f.ofSubmodules T T' (image f t)

theorem restriction (x : T) : (restrict f t x).val = f x.val := rfl

include u in
theorem respects : Agrees (restrict f t) (low U T) (low U' T') := fun z => u z.val

def map : grade U T ≃ₗ[ℂ] grade U' T' :=
  Submodule.Quotient.equiv _ _ (restrict f t) (image _ (respects f u t))

theorem map_eq (x : T) : map f u t ((low U T).mkQ x) = (low U' T').mkQ (restrict f t x) := rfl

theorem maps {M : Set W} (h : Agrees f L M) : Agrees (map f u t) (graded U T L) (graded U' T' M) := by
  intro v
  constructor
  · rintro ⟨z,hz,he⟩
    obtain ⟨z,rfl⟩ := (restrict f t).surjective z
    exact ⟨z,(h z.val).mp hz,(map f u t).injective ((map_eq f u t z).trans he)⟩
  · rintro ⟨z,hz,rfl⟩
    exact ⟨restrict f t z,(h z.val).mpr hz,(map_eq f u t z).symm⟩

theorem agrees_fractions {M : Set W} (h : Agrees f L M) : Agrees f (fractions L) (fractions M) := by
  intro v
  unfold Agrees at h
  unfold fractions
  simp only [mem_ofPred_eq,← map_nsmul,h]

end SharpPeriods.RationalHodge
