module

public import PeriodKashiwaraNumbers.Conjugate

@[expose] public section

/-!
# Hodge-number symmetry for a relative monodromy filtration
-/

noncomputable section

namespace SharpPeriods.KashiwaraNumbers

open Set Function DeligneGeometry
open Deligne (Flags)
open scoped Classical
set_option autoImplicit false

variable {V : Type} [AddCommGroup V] [Module ℂ V]
open KashiwaraLimit (Shift Horizontal grade restrict flags)
open Module (finrank)
variable [FiniteDimensional ℂ V]

variable {X : Flags V} {M : ℤ → Submodule ℂ V} {N : Module.End ℂ V}
open AdmissibleWeights (Chain)
open RelativeMonodromy (Relative)
variable {l : ℕ} {W : Fin (l+1) → Submodule ℂ V} {c : Fin l → ℤ}
  (t : Chain N W c) (m : Relative N W c M)

include t m in
theorem balanced {L : Set V} (b : Hodge.Full L) (F : ℤ → Submodule ℂ V) (v : Antitone F)
    (q : ∀ i,RationalHodge.Rational L (W i))
    (h : Horizontal ((Deligne.Conjugation.lattice b).flags F v) N)
    (g : KashiwaraLimit.Graded ((Deligne.Conjugation.lattice b).flags F v) W M) (i : Fin l) :
    Balanced F (W i.castSucc) (W i.succ) (c i) :=
  balance b _ (q _) (q _) (original t m i h g)

structure Claims : Prop where
  grades : ∀ {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {l : ℕ} {W : Fin (l+1) → Submodule ℂ V}
    {c : Fin l → ℤ} {M : ℤ → Submodule ℂ V} {N : Module.End ℂ V} {X : Flags V},
    Chain N W c → Relative N W c M → Horizontal X N → KashiwaraLimit.Graded X W M →
    ∀ i : Fin l,Symmetric X (W i.castSucc) (W i.succ) (c i)
  real : ∀ {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {l : ℕ} {W : Fin (l+1) → Submodule ℂ V}
    {c : Fin l → ℤ} {M : ℤ → Submodule ℂ V} {N : Module.End ℂ V},
    Chain N W c → Relative N W c M → ∀ {L : Set V} (b : Hodge.Full L) (F : ℤ → Submodule ℂ V) (v : Antitone F),
    (∀ i,RationalHodge.Rational L (W i)) → Horizontal ((Deligne.Conjugation.lattice b).flags F v) N →
    KashiwaraLimit.Graded ((Deligne.Conjugation.lattice b).flags F v) W M →
    ∀ i : Fin l,Balanced F (W i.castSucc) (W i.succ) (c i)

theorem verified : Claims where
  grades t m h g i := original t m i h g
  real t m _ := balanced t m


end SharpPeriods.KashiwaraNumbers
