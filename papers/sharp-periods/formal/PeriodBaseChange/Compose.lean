module

public import PeriodBaseChange.Adic

@[expose] public section

/-!
# Functoriality on completed relative differential forms
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBase

open Set Function
open scoped Classical

open DeRham

namespace Lift

variable {K L M : Type} [CommRing K] [CommRing L] [CommRing M] {τ : K →+* L} {σ : L →+* M}
  {A B C : Type} [CommRing A] [Algebra K A] [CommRing B] [Algebra L B] [CommRing C] [Algebra M C]
  (f : Lift τ A B) (g : Lift σ B C) {n : ℕ}

theorem pull_comp (x : Omega K A n) :
    (g.compose f).pull n x = g.pull n (f.pull n x) := by
  obtain ⟨y,rfl⟩ := symbol_surj K x
  simp only [project_sum,map_sum,Lift.pull_smul,Lift.pull_symbol]
  rfl

theorem pull_congr {ρ : K →+* L} (f' : Lift ρ A B) (he : f.map = f'.map) (x : Omega K A n) :
    f.pull n x = f'.pull n x := by
  obtain ⟨y,rfl⟩ := symbol_surj K x
  simp only [project_sum,map_sum,Lift.pull_smul,Lift.pull_symbol,he]

variable {I : Ideal A} {J : Ideal B} {P : Ideal C}

theorem forward_comp (hf : I ≤ J.comap f.map) (hg : J ≤ P.comap g.map)
    (h : I ≤ P.comap (g.compose f).map) (x : Completed K I n) :
    (g.compose f).forward h n x = g.forward hg n (f.forward hf n x) := by
  refine Adic.ext (fun r => ?_)
  have hx := Adic.lifts I r x
  exact ⟨_,(g.compose f).lifts h hx,by rw [Lift.pull_comp]; exact g.lifts hg (f.lifts hf hx)⟩

theorem forward_congr {ρ : K →+* L} (f' : Lift ρ A B) (he : f.map = f'.map)
    (hf : I ≤ J.comap f.map) (hf' : I ≤ J.comap f'.map) (x : Completed K I n) :
    f.forward hf n x = f'.forward hf' n x := by
  refine Adic.ext (fun r => ?_)
  have hx := Adic.lifts I r x
  exact ⟨_,f.lifts hf hx,by rw [f.pull_congr f' he]; exact f'.lifts hf' hx⟩

variable {D : Type} [CommRing D] [Algebra K D] (a : A →ₐ[K] D) {Q : Ideal D}

theorem fixed_pull (x : Omega K A n) : (fixed a).pull n x = DeRham.pull a n x := by
  obtain ⟨y,rfl⟩ := symbol_surj K x
  simp only [project_sum,map_sum,Lift.pull_smul,Lift.pull_symbol,DeRham.pull_smul,DeRham.pull_symbol]
  rfl

theorem fixed_forward (ha : I ≤ Q.comap a) (x : Completed K I n) :
    (fixed a).forward ha n x = transfer a ha n x := by
  refine Adic.ext (fun r => ?_)
  have hx := Adic.lifts I r x
  exact ⟨_,(fixed a).lifts ha hx,by rw [fixed_pull]; exact pull_lift a ha hx⟩

end Lift
end SharpPeriods.RelativeBase
