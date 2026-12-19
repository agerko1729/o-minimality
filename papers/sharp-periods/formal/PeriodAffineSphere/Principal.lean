module

public import PeriodAffineSphere.Cover

@[expose] public section

/-!
# The unique unmarked intersection and the empty completion
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.AlgSphere

open Set DeRham
open scoped Classical

open Schemes

namespace Single

abbrev main := Cech.single (0 : Fin 1)

theorem level : (Cech.shape 1).level main = 0 := Cech.level_single 0

theorem unmarked : ¬ relative main := by simp [relative,main]

theorem principal (i : Cech.Index 1) (hi : ¬ relative i) : i = main := by
  apply Cech.setAt_injective
  rw [Cech.setAt_single]
  obtain ⟨c,hc⟩ := Cech.chart_exists i
  rw [Subsingleton.elim c 0] at hc
  ext v
  rw [Finset.mem_singleton]
  induction v using Fin.cases with
  | zero => exact iff_of_false hi (Fin.succ_ne_zero _).symm
  | succ j => rw [Subsingleton.elim j 0]; exact ⟨fun _ => rfl,fun _ => hc⟩

variable {R : Type} [CommRing R] (I : Ideal R)

theorem main_ideal : ideal I main = ⊥ := ite_eq_right unmarked

theorem top_zero {M : Type} [AddCommGroup M] [Module R M] (hI : I = ⊤)
    (x : AdicCompletion I M) : x = 0 := by
  apply Adic.ext
  intro r
  refine ⟨_,Adic.lifts I r x,?_⟩
  unfold Adic.Lifts
  rw [map_zero]
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  have he : Adic.power I M r = ⊤ := by simp [Adic.power,hI,← Ideal.one_eq_top]
  rw [he]
  exact Submodule.mem_top

end Single
end SharpPeriods.AlgSphere
