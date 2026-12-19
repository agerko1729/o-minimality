module

public import PeriodBaseChange.Lift

@[expose] public section

/-!
# Pullback of relative differential forms across a change of base ring
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBase

open Set Function
open scoped Classical

open DeRham
namespace Lift

variable {K L : Type} [CommRing K] [CommRing L] {τ : K →+* L}
  {A B : Type} [CommRing A] [Algebra K A] [CommRing B] [Algebra L B]
  (f : Lift τ A B) (n : ℕ)

private theorem update_eq (v : Word A n) (i : Fin n) (a : A) :
    f.map ∘ update v i a = update (f.map ∘ v) i (f.map a) := by
  funext j
  by_cases h : j = i <;> simp [h]

private theorem cons_eq (v : Word A n) (a : A) :
    f.map ∘ Fin.cons a v = Fin.cons (f.map a) (f.map ∘ v) := by
  funext i
  cases i using Fin.cases <;> simp

/-- Relative differentials of the old constants still vanish
because their images belong to the new ring of constants. -/
theorem rule : letI := Module.compHom (Omega L B n) f.map
    Rule K (fun v : Word A n => symbol L (f.map ∘ v)) := by
  let _ := Module.compHom (Omega L B n) f.map
  refine ⟨fun v i j h he => symbol_equal L _ (congrArg f.map h) he,
    fun v i a h => ?_,fun v i a b => ?_,fun v i a b => ?_⟩
  · exact symbol_base L _ i (τ a) ((congrArg f.map h).trans (f.base a))
  · simp only [update_eq,map_add,symbol_sum]
  · simp only [update_eq,map_mul,symbol_mul]
    rfl

def pull : Omega K A n →+ Omega L B n :=
  letI := Module.compHom (Omega L B n) f.map
  (f.rule n).descend.toAddMonoidHom

theorem pull_symbol (v : Word A n) : f.pull n (symbol K v) = symbol L (f.map ∘ v) := by
  let _ := Module.compHom (Omega L B n) f.map
  exact (f.rule n).on_symbol v

theorem pull_smul (a : A) (x : Omega K A n) : f.pull n (a • x) = f.map a • f.pull n x := by
  let _ := Module.compHom (Omega L B n) f.map
  exact (f.rule n).descend.map_smul a x

theorem pull_d (x : Omega K A n) : f.pull (n+1) (d K A n x) = d L B n (f.pull n x) := by
  obtain ⟨y,rfl⟩ := symbol_surj K x
  simp only [project_sum,map_sum,pull_smul,pull_symbol,d_term,cons_eq]

end Lift
end SharpPeriods.RelativeBase
