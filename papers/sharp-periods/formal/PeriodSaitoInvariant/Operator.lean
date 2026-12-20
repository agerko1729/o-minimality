module

public import PeriodSaitoInvariant.Agreement
public import PeriodAdmissibleOperator.Theorem

@[expose] public section

/-!
# Action of the unit-eigenvalue projector on all original and relative weight steps
-/

noncomputable section

namespace SharpPeriods.SaitoInvariant

open Function Set Module
open Module.End (maxGenEigenspace)
open scoped Classical
set_option autoImplicit false
variable {K V L E : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [Field L] [AddCommGroup E] [Module L E] [FiniteDimensional L E] (A : End K V) (B : End L E)


open AdmissibleOperator (monodromy)
open KashiwaraWeights (steps Chain)
variable {n e : ℕ} [CharZero K]

theorem commute_log : Commute (part A) (monodromy n e A) := by
  apply LinearMap.ext
  intro x
  exact (AdmissibleOperator.maps (part A).toAddMonoidHom
    (fun y => (DFunLike.congr_fun (commutes A A (Commute.refl A)).eq y).symm) n e x).symm

theorem action {l : ℕ} {W : Fin (l+1) → Submodule K V} {c : Fin l → ℤ}
    {M : KashiwaraGlue.Flag K V} (v : Chain W c) (u : ∀ i,MapsTo A (W i) (W i))
    (m : RelativeMonodromy.Relative (monodromy n e A) W c M) : Action A (monodromy n e A) (steps W c) M := by
  have t := commute_log A (n:=n) (e:=e)
  have g (i : Fin (l+1)) := keep A (W i) (u i)
  refine ⟨t,fun k => ?_,?_⟩
  · obtain ⟨i,z⟩ := v.at_step k
    rw [z]
    exact g i
  exact RelativeMonodromy.functorial m m (part A).toAddMonoidHom (fun x => (DFunLike.congr_fun t.eq x).symm)
    g v.first v.last v.first v.strict.monotone


end SharpPeriods.SaitoInvariant
