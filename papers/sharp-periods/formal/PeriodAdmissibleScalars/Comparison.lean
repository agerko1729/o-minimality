module

public import PeriodAdmissibleScalars.Expansion
public import PeriodAdmissibleOperator

@[expose] public section

/-!
# Descent of the relative filtration of a monodromy logarithm
-/

noncomputable section

namespace SharpPeriods.AdmissibleScalars

open Set Function AdmissibleWeights
open RelativeMonodromy (Relative)

variable {K V L Z : Type} [Field K] [Field L]
  [AddCommGroup V] [Module K V] [AddCommGroup Z] [Module L Z]
  {l : ℕ} {N : Module.End K V} {A : Module.End L Z}
  {W : Fin (l+1) → Submodule K V} {U : Fin (l+1) → Submodule L Z}


open AdmissibleOperator (monodromy)

namespace Respects

variable {f : V →+ Z} (h : Respects N A W U f)
include h

theorem difference (e : ℕ) : Respects (N^e-1) (A^e-1) W U f := by
  refine ⟨?_,h.weights⟩
  intro v
  change (A^e) (f v) - f v = f ((N^e) v-v)
  rw [map_sub,RelativeMonodromy.commute N A f h.operator]

theorem log [CharZero K] [CharZero L] (n e : ℕ) :
    Respects (monodromy n e N) (monodromy n e A) W U f :=
  ⟨AdmissibleOperator.maps f h.operator n e,h.weights⟩

end Respects

namespace Expansion

variable {f : V →+ Z} (h : Expansion N A W U f)
include h

theorem difference (e : ℕ) : Expansion (N^e-1) (A^e-1) W U f := by
  obtain ⟨g,hg,hf⟩ := h.retract
  exact ⟨h.forward.difference e,⟨g,hg.difference e,hf⟩,
    fun z X t => h.spans z X fun u hu => t u (hu.difference e)⟩

theorem nil (n : ℕ) : N^n=0 ↔ A^n=0 := by
  constructor
  · intro hn
    apply LinearMap.ext
    intro z
    change (A^n) z ∈ (⊥ : Submodule L Z)
    apply h.spans
    intro g hg
    rw [← RelativeMonodromy.commute A N g hg.operator,hn,LinearMap.zero_apply,map_zero]
    exact Submodule.zero_mem _
  intro hn
  obtain ⟨g,_,hf⟩ := h.retract
  apply LinearMap.ext
  intro v
  apply hf.injective
  rw [← RelativeMonodromy.commute N A f h.forward.operator,hn,LinearMap.zero_apply,
    LinearMap.zero_apply,map_zero]

variable [CharZero K] [CharZero L] {n e : ℕ} {c : Fin l → ℤ}
  (p : Chain N W c) (q : Chain A U c) (he : e≠0) (hn : (N^e-1)^n=0)
include p q he hn

theorem solution :
    (∃! M,Relative (monodromy n e N) W c M) ↔ (∃! M,Relative (monodromy n e A) U c M) := by
  rw [AdmissibleOperator.solution p he hn,
    AdmissibleOperator.solution q he (((h.difference e).nil n).mp hn)]
  exact (h.difference e).passes c n

theorem agrees {M : ℤ → Submodule K V} {J : ℤ → Submodule L Z}
    (m : Relative (monodromy n e N) W c M) (j : Relative (monodromy n e A) U c J) (k : ℤ) :
    J k = extend f (M k) ∧ ∀ v, f v ∈ J k ↔ v ∈ M k := by
  rw [((AdmissibleOperator.criterion p he hn _).mp m).2,
    ((AdmissibleOperator.criterion q he (((h.difference e).nil n).mp hn) _).mp j).2]
  exact (h.difference e).stage c (Fin.last l) k

end Expansion


end SharpPeriods.AdmissibleScalars
