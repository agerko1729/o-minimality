module

public import PeriodKashiwaraWeights.Theorem
public import PeriodAdmissibleScalars.Theorem

@[expose] public section

/-!
# The canonical weights commute with the coefficient comparison
-/

noncomputable section

namespace SharpPeriods.SaitoNearby

open Set Function Module
open KashiwaraGlue (Flag openStar openShriek)
open AdmissibleScalars (Expansion Respects extend)
open KashiwaraWeights (steps Chain)
open RelativeMonodromy (Relative)
open scoped Classical
set_option autoImplicit false

variable {K V L E : Type} [Field K] [Field L] [AddCommGroup V] [Module K V] [AddCommGroup E] [Module L E]
  {l : ℕ} {c : Fin l → ℤ} {W : Fin (l+1) → Submodule K V} {U : Fin (l+1) → Submodule L E}
  {A : End K V} {B : End L E} {M : Flag K V} {P : Flag L E} {f : V →+ E}


variable (w : Chain W c) (u : Chain U c)
include w u
theorem sends (t : Respects A B W U f) (k : ℤ) : MapsTo f (steps W c k) (steps U c k) := by
  obtain ⟨j,r⟩ := w.bounded.first
  have b (i : ℤ) (h : i≤j) : MapsTo f (steps W c i) (steps U c i) := by
    rw [bot_unique ((w.bounded.mono h).trans_eq r)]
    exact fun x hx => (show x=0 from hx) ▸ (map_zero f).symm ▸ Submodule.zero_mem _
  induction k using Int.inductionOn' (b := j) with
  | zero => exact b j le_rfl
  | pred i h _ => exact b _ (by omega)
  | succ i _ ih =>
    by_cases a : ∃ n,c n=i+1
    · obtain ⟨n,rfl'⟩ := a
      rw [← rfl',w.exact_step,u.exact_step]
      exact t.weights _
    have h : ∀ n,c n≠i+1 := by simpa using a
    rw [KashiwaraWeights.empty W c _ h,KashiwaraWeights.empty U c _ h,add_sub_cancel_right]
    exact ih

variable (m : Relative A W c M) (p : Relative B U c P)
include m p
theorem sends_open (t : Respects A B W U f) (k : ℤ) :
    MapsTo f (openStar A (steps W c) M k) (openStar B (steps U c) P k) ∧
    MapsTo f (openShriek A (steps W c) M k) (openShriek B (steps U c) P k) := by
  have y := RelativeMonodromy.functorial m p f t.operator t.weights w.first w.last u.first w.strict.monotone
  constructor
  · intro x hx
    obtain ⟨_,⟨v,hv,rfl⟩,z,hz,rfl⟩ := Submodule.mem_sup.mp hx
    rw [map_add,← t.operator]
    exact Submodule.add_mem_sup ⟨f v,sends w u t _ hv,rfl⟩ ⟨y _ hz.1,sends w u t _ hz.2⟩
  rw [(w.forward m).shriek_formula,(u.forward p).shriek_formula]
  intro x hx
  obtain ⟨v,hv,z,hz,rfl⟩ := Submodule.mem_sup.mp hx
  rw [map_add]
  refine Submodule.add_mem_sup (sends w u t _ hv) ⟨y _ hz.1,?_⟩
  change B (f z)∈steps U c (k-2)
  rw [t.operator]
  exact sends w u t _ hz.2


end SharpPeriods.SaitoNearby
