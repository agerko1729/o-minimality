module

public import PeriodAdmissibleOperator.Symbol
public import PeriodRelativeMonodromy

@[expose] public section

/-!
# Perturbations with the same monodromy filtration
-/

noncomputable section

namespace SharpPeriods.AdmissibleOperator

open Set Function

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

open RelativeMonodromy (Relative Stable upper lower)

variable {l : ℕ} {W : Fin (l+1) → Submodule K V} {c : Fin l → ℤ}
  {H : ℤ → Submodule K V} {A B : Module.End K V} {q : K}

/-- The leading action on the double-graded quotients determines
their Lefschetz property. -/
theorem perturb (e : Relative A W c H) (hq : q ≠ 0) (s : Symbol H A B q) (b : Stable B W) :
    Relative B W c H := by
  have shift (i : Fin l) (r : ℕ) {x : V} (hx : x ∈ upper W H i (c i+r)) :
      (B^r) x - q^r • (A^r) x ∈ lower W H i (c i-r) := by
    have a := powers e.monotone e.move s r _ hx.2
    rw [show c i+(r:ℤ)-2*r-1=c i-r-1 by omega] at a
    exact (show H _ ≤ lower W H i _ from le_sup_right) a
  refine ⟨e.monotone,e.first,e.last,b,s.lowers e.monotone e.move,?_,?_⟩
  · intro i r x hx ha
    apply e.injective i r x hx
    have ht := (lower W H i _).sub_mem ha (shift i r hx)
    rw [sub_sub_cancel] at ht
    have u := (lower W H i _).smul_mem (q^r)⁻¹ ht
    rwa [inv_smul_smul₀ (pow_ne_zero _ hq)] at u
  intro i r x hx
  obtain ⟨y,hy,t⟩ := e.surjective i r _ ((upper W H i _).smul_mem (q^r)⁻¹ hx)
  refine ⟨y,hy,?_⟩
  have u := (lower W H i _).add_mem (shift i r hy) ((lower W H i _).smul_mem (q^r) t)
  rwa [smul_sub,smul_inv_smul₀ (pow_ne_zero _ hq),sub_add_sub_cancel] at u

theorem scale (hq : q ≠ 0) (e : Relative A W c H) : Relative (q • A) W c H := by
  apply perturb e hq
  · intro k x _;simp
  exact fun i _ hv => (W _).smul_mem _ (e.stable i hv)

theorem scaled (hq : q ≠ 0) : Relative (q • A) W c H ↔ Relative A W c H := by
  refine ⟨fun e => ?_,scale hq⟩
  have u := scale (inv_ne_zero hq) e
  rwa [inv_smul_smul₀ hq] at u

end SharpPeriods.AdmissibleOperator
