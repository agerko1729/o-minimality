module

public import PeriodBaseChange.Compose
public import PeriodHartshorne.Reduction

@[expose] public section

/-!
# Evaluation of completed forms after changing the base
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBase

open Set Function
open scoped Classical

open DeRham

namespace Lift

variable {K L A B E : Type} [CommRing K] [CommRing L] [CommRing A] [Algebra K A]
  [CommRing B] [Algebra L B] [CommRing E] {τ : K →+* L}
  (f : Lift τ A B) {n : ℕ} (S : Sample L B E n)

def sample : Sample K A E n where
  point := S.point.comp f.map
  tangent := S.tangent ∘ f.map
  base a := by rw [comp_apply,f.base,S.base]
  add a b := by simp only [comp_apply,map_add,S.add]
  mul a b := by simp only [comp_apply,map_mul,S.mul]; rfl

theorem read_pull (x : Omega K A n) : S.read (f.pull n x) = (f.sample S).read x := by
  obtain ⟨y,rfl⟩ := symbol_surj K x
  simp only [project_sum,map_sum,Lift.pull_smul,Lift.pull_symbol,Sample.read_scale,Sample.read_symbol]
  rfl

variable {I : Ideal A} {J : Ideal B} (hf : I ≤ J.comap f.map) (h : S.Along J)

include hf h in
theorem sample_along : (f.sample S).Along I := fun a ha => h (f.map a) (hf ha)

theorem evaluate (x : Completed K I n) :
    S.evaluate h (f.forward hf n x) = (f.sample S).evaluate (f.sample_along S hf h) x := by
  rw [S.compute h le_rfl (f.lifts hf (Adic.lifts I 1 x)),read_pull]
  rfl

end Lift
end SharpPeriods.RelativeBase
