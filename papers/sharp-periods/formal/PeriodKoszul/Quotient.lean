module

public import PeriodKoszul.Restrictions
public import Mathlib.RingTheory.AdicCompletion.Functoriality

@[expose] public section

/-!
# Localization commutes with reduction modulo an arbitrary ideal
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Koszul

open scoped BigOperators

open Finset Submodule

variable {R : Type*} [CommRing R] (I : Ideal R) {M N : Type*} [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

variable (M) in
abbrev multiples := I • (⊤ : Submodule R M)

variable (M) in
abbrev Modulo := M ⧸ multiples I M

variable (M) in
abbrev reduce := (multiples I M).mkQ

theorem preserves (f : M →ₗ[R] N) :
    multiples I M ≤ (multiples I N).comap f := by
  refine Submodule.smul_le.mpr fun c hc w _ => ?_
  change f (c • w) ∈ multiples I N
  rw [map_smul]
  exact Submodule.smul_mem_smul hc (Submodule.mem_top)

theorem annihilates (c : R) (hc : c ∈ I) (w : Modulo I M) : c • w = 0 := by
  obtain ⟨v,rfl⟩ := (multiples I M).mkQ_surjective w
  rw [← map_smul,← LinearMap.mem_ker,ker_mkQ]
  exact Submodule.smul_mem_smul hc (Submodule.mem_top)

namespace Away

variable (M) (r : R)

theorem send_ker : (send r (reduce I M)).ker = multiples I (Loc r M) := by
  refine le_antisymm ?_ ?_
  · intro v hv
    obtain ⟨k,w,rfl⟩ := represent r v
    rw [LinearMap.mem_ker,send_fraction] at hv
    have hz : unit (Modulo I M) r (reduce I M w) = 0 := by rw [← clear _ k,hv,smul_zero]
    obtain ⟨t,ht⟩ := vanish _ hz
    rw [← map_smul,← LinearMap.mem_ker,ker_mkQ] at ht
    rw [← shift r k t w]
    exact preserves I (fraction M r (k+t)) ht
  · refine Submodule.smul_le.mpr fun c hc x _ => ?_
    obtain ⟨k,v,rfl⟩ := represent r x
    rw [LinearMap.mem_ker,map_smul,send_fraction,← map_smul,annihilates I c hc,map_zero]

def quotientMap : Modulo I (Loc r M) →ₗ[R] Loc r (Modulo I M) :=
  (multiples I (Loc r M)).liftQ (send r (reduce I M)) (send_ker I M r).ge

theorem quotient_apply (v : Loc r M) : quotientMap I M r (reduce I (Loc r M) v) =
    send r (reduce I M) v := rfl

def quotientEquiv : Modulo I (Loc r M) ≃ₗ[R] Loc r (Modulo I M) :=
  LinearEquiv.ofBijective (quotientMap I M r) ⟨by
    apply LinearMap.ker_eq_bot.mp
    refine bot_unique fun w hw => ?_
    obtain ⟨v,rfl⟩ := (multiples I (Loc r M)).mkQ_surjective w
    change v ∈ (send r (reduce I M)).ker at hw
    rw [send_ker] at hw
    rw [mem_bot,← LinearMap.mem_ker,ker_mkQ]
    exact hw,by
    intro y
    obtain ⟨v,hv⟩ := send_surj r (reduce I M) (multiples I M).mkQ_surjective y
    exact ⟨reduce I (Loc r M) v,hv⟩⟩

end Away

end SharpPeriods.Koszul
